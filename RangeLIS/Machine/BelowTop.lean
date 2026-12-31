import RangeLIS.Machine.BelowJobs
import RangeLIS.Machine.BelowGuard
import RangeLIS.Machine.HandPush
import RangeLIS.Machine.BelowWith

/-!
# The frame, with jobs that may cost anything

`startG`, `assignG`, `askG`: the three operations of `rangeLisS` (`service_eq`), in which the three stopped jobs have names (`gPush`, `gRenew`, `gAsk`). For these there are rules by hand
(`gPushRule`, …) from `BelowGuard.lean`; the loop over the phases of an assignment has the rule `pushSRule` (`HandPush.lean`), which keeps no old states; the rest is translated. The conditions `Safe` of a job are asked for only if its cost is at most its limit, and no cost of a job is among the conditions.

The equations between these programs and those of the theorem (`hPush_eq`, …, `service_eq`) are proved by comparing the jobs only (`BelowWith.lean`), so that the other kernels of `scripts/kernels.sh` get through.

New conditions: `Tight σ`, and that the limits themselves are small (`k + 1 ≤ lim`): `F.Q` for a query, `F.credit + F.U` for a phase, `K p (t d)` for the first epoch. These are numbers that the program computes.

Not said here: that the conditions `Safe` that are left hold on a machine (`safe_ok`, `BelowJoin.lean`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 20000

namespace RangeLIS.BelowHalf.Frame.Layers

open scoped Scale
open Steps Guard
open WaveLIS (Point)
open SqrtIndel (digitsS)
open Odds (drawS)
open Scale (sideS)

def gPush (k : ℕ) (e : Env) (s : GState) (z : Point) (up : Bool) : Steps (Option (GState × ℕ)) := meterS k (ePush e s z up)
def gRenew (k : ℕ) (e : Env) (M : Array (Option ℕ)) : Steps (Option GState) := stopS k (eRenew e M)
def gAsk (k : ℕ) (e : Env) (s : GState) (i j : ℤ) : Steps (Option ℤ) := stopS k (eAsk e s i j)

abbrev GFrame := Frame GState

/-- `pushF`. -/
def hPush (F : GFrame) (z : Phase) : Steps GFrame := do
  tick
  let M ← mirS F.mirror z
  match F.live with
  | none => return F.off M
  | some e =>
    let r ← gPush (F.credit + F.U) F.env e z.head z.fill
    match r with
    | none => return F.off M
    | some (e', u) =>
      if F.age + 1 < F.env.E then return ⟨F.env, F.U, F.Q, M, F.age + 1, F.credit + F.U - u, some e'⟩
      else
        let r' ← gRenew (F.credit + F.U - u) F.env M
        return ⟨F.env, F.U, F.Q, M, 0, 0, r'⟩

theorem hPush_with : hPush = pushWith gPush gRenew := by
  delta hPush pushWith
  generalize gPush = p
  generalize gRenew = r
  funext F z
  refine congrArg _ (funext fun _ => congrArg _ (funext fun M => ?_))
  cases F.live with
  | none => rfl
  | some e =>
    dsimp only
    refine congrArg _ (funext fun r => ?_)
    rcases r with _ | ⟨_, _⟩ <;> rfl

theorem hPush_eq : hPush = (pushF E : GFrame → Phase → Steps GFrame) := hPush_with.trans (pushF_with E).symm

/-- `askF`. -/
def hAsk (F : GFrame) (i j : ℕ) : Steps ℕ := do
  tick
  match F.live with
  | none => return 0
  | some e =>
    let r ← gAsk F.Q F.env e i j
    match r with
    | none => return 0
    | some v => return v.toNat

theorem hAsk_with : hAsk = askWith gAsk := by
  delta hAsk askWith
  generalize gAsk = q
  funext F i j
  refine congrArg _ (funext fun _ => ?_)
  cases F.live with
  | none => rfl
  | some e =>
    dsimp only
    refine congrArg _ (funext fun r => ?_)
    cases r <;> rfl

theorem hAsk_eq : hAsk = (askF E : GFrame → ℕ → ℕ → Steps ℕ) := hAsk_with.trans (askF_with E).symm

/-- `startF`. -/
def hStart (K e a c : ℕ) (bits : List Bool) (n : ℕ) (own : Array (Option ℕ)) : Steps GFrame := do
  tick
  let ws ← drawS a c n bits
  let L ← digitsS (n + 2)
  let R ← sideS L n
  let p ← powS L e
  let l ← cellsS own own.size []
  let M ← toArrayL l
  let t ← powS R eT
  let w ← powS R eW
  let d ← powS R eE
  let env : Env := ⟨n, R, 2 * own.size, ws, 256, w, t * t, d⟩
  let r ← gRenew (K * p * (t * d)) env M
  return ⟨env, K * p * t, K * p * t, M, 0, 0, r⟩
theorem hStart_eq : hStart = (startF E : ℕ → ℕ → ℕ → ℕ → List Bool → ℕ → Array (Option ℕ) → Steps GFrame) :=
  (show hStart = startWith gRenew from rfl).trans (startF_with E).symm

def J (K e a c : ℕ) : Index (List Bool) := ⟨GFrame, hStart K e a c, hPush, hAsk⟩

theorem J_eq (K e a c : ℕ) : J K e a c = index E K e a c := by
  unfold J
  rw [hStart_eq, hPush_eq, hAsk_eq]
  rfl

/-- **It is the program of the theorem.** -/
theorem service_eq (K e a c : ℕ) : service (J K e a c) = rangeLisS K e a c :=
  (congrArg service (J_eq K e a c)).trans (congrArg (fun O => service (index O K e a c)) (show E = epochS from rfl))

def startG (K e a c : ℕ) (bits : List Bool) (A : List ℤ) : Steps (File × GFrame) := (service (J K e a c)).start bits A
def assignG (K e a c : ℕ) (s : File × GFrame) (p : ℕ) (v : ℤ) : Steps (File × GFrame) := (service (J K e a c)).assign s p v
def askG (K e a c : ℕ) (s : File × GFrame) (l r : ℕ) : Steps ℕ := (service (J K e a c)).ask s l r

theorem startG_eq (K e a c : ℕ) (bits : List Bool) (A : List ℤ) : startG K e a c bits A = ((rangeLisS K e a c).start bits A : Steps (File × GFrame)) :=
  eq_of_heq (start_heq (service_eq K e a c) bits A)

theorem assignG_eq (K e a c : ℕ) (s : File × GFrame) (p : ℕ) (v : ℤ) : assignG K e a c s p v = ((rangeLisS K e a c).assign s p v : Steps (File × GFrame)) :=
  eq_of_heq (assign_heq (service_eq K e a c) (s := s) (s' := s) HEq.rfl p v)

theorem askG_eq (K e a c : ℕ) (s : File × GFrame) (l r : ℕ) : askG K e a c s l r = ((rangeLisS K e a c).ask s l r : Steps ℕ) :=
  ask_heq (service_eq K e a c) (s := s) (s' := s) HEq.rfl l r

end RangeLIS.BelowHalf.Frame.Layers

noncomputable section

namespace RangeLIS.Machine.Below

open V RangeLIS.BelowHalf RangeLIS.BelowHalf.Frame RangeLIS.BelowHalf.Frame.Layers
open C.RangeLIS.BelowHalf.Frame C.RangeLIS.BelowHalf.Frame.Layers

variable {σ : Setting} {n K k : ℕ} {ρ c₁ c₂ c₃ c₄ c₅ : V} {κ₁ κ₂ κ₃ κ₄ κ₅ : ℕ} {e : Env} {s : GState}

/-- The constant of the three jobs. -/
def jobQ : ℕ := 100000000

@[cert] theorem gPushRule {z : WaveLIS.Point} {up : Bool} (tight : Tight σ) (whole : σ.W = σ.L) (slow : σ.Slow 2) (room : σ.Room jobQ) (h₁ : Cert σ n K ρ k c₁ (Ty.nat σ) κ₁)
    (h₂ : Cert σ n K ρ e c₂ (Env.ty σ) κ₂) (h₃ : Cert σ n K ρ s c₃ (GState.ty σ) κ₃) (h₄ : Cert σ n K ρ z c₄ ((Ty.int σ).prod (Ty.int σ)) κ₄) (h₅ : Cert σ n K ρ up c₅ Ty.bool κ₅)
    (lim : k + 1 ≤ σ.lim) (hK : stopT jobQ ≤ K) (safe : (ePush e s z up).cost ≤ k → ePush.Safe σ e s z up (dom σ) (dom σ)) :
    Cert σ n K ρ (gPush k e s z up) (meterC jobQ pushP (both c₂ (both c₃ (both c₄ c₅))) c₁) (Ty.steps ((GState.ty σ).prod (Ty.nat σ)).opt)
      (κ₂ + (κ₃ + (κ₄ + κ₅ + 3) + 3) + 3 + κ₁ + 120) :=
  meter_cert (a := (e, (s, (z, up)))) tight whole slow room (h₂.pair (h₃.pair (h₄.pair h₅))) h₁ (push_job tight safe) lim le_rfl le_rfl (V.small_bdd push_small) hK

@[cert] theorem gRenewRule {N : Array (Option ℕ)} (tight : Tight σ) (whole : σ.W = σ.L) (slow : σ.Slow 2) (room : σ.Room jobQ) (h₁ : Cert σ n K ρ k c₁ (Ty.nat σ) κ₁)
    (h₂ : Cert σ n K ρ e c₂ (Env.ty σ) κ₂) (h₃ : Cert σ n K ρ N c₃ (Ty.array σ (Ty.nat σ).opt) κ₃)
    (lim : k + 1 ≤ σ.lim) (hK : stopT jobQ ≤ K) (safe : (eRenew e N).cost ≤ k → eRenew.Safe σ e N (dom σ) (dom σ)) :
    Cert σ n K ρ (gRenew k e N) (stopsC jobQ renewP (both c₂ c₃) c₁) (Ty.steps (GState.ty σ).opt) (κ₂ + κ₃ + 3 + κ₁ + 120) :=
  stop_cert (a := (e, N)) tight whole slow room (h₂.pair h₃) h₁ (renew_job tight safe) lim le_rfl le_rfl (V.small_bdd renew_small) hK

/-- A number that is kept for larger settings is a number. -/
theorem Cert.down {m : Steps (Option ℤ)} {c : V} {κ : ℕ} (h : Cert σ n K ρ m c (Ty.steps (Ty.above Ty.int σ).opt) κ) (ab : Above σ σ) : Cert σ n K ρ m c (Ty.steps (Ty.int σ).opt) κ := fun hn hc => by
  obtain ⟨_, ⟨w, rfl, hw⟩, ev⟩ := h hn hc
  refine ⟨_, ⟨w, rfl, ?_⟩, ev⟩
  revert hw
  cases m.val with
  | none => exact id
  | some x => rintro ⟨a, rfl, ha⟩; exact ⟨a, rfl, ha.1 σ ⟨ab, Or.inl rfl⟩⟩

@[cert] theorem gAskRule {i j : ℤ} (tight : Tight σ) (whole : σ.W = σ.L) (slow : σ.Slow 2) (room : σ.Room jobQ) (h₁ : Cert σ n K ρ k c₁ (Ty.nat σ) κ₁)
    (h₂ : Cert σ n K ρ e c₂ (Env.ty σ) κ₂) (h₃ : Cert σ n K ρ s c₃ (GState.ty σ) κ₃) (h₄ : Cert σ n K ρ i c₄ (Ty.int σ) κ₄) (h₅ : Cert σ n K ρ j c₅ (Ty.int σ) κ₅)
    (lim : k + 1 ≤ σ.lim) (hK : stopT jobQ ≤ K) (safe : (eAsk e s i j).cost ≤ k → eAsk.Safe σ e s i j (dom σ) (dom σ)) :
    Cert σ n K ρ (gAsk k e s i j) (stopsC jobQ askP (both c₂ (both c₃ (both c₄ c₅))) c₁) (Ty.steps (Ty.int σ).opt) (κ₂ + (κ₃ + (κ₄ + κ₅ + 3) + 3) + 3 + κ₁ + 120) :=
  Cert.down (stop_cert (a := (e, (s, (i, j)))) tight whole slow room (h₂.pair (h₃.pair (h₄.pair h₅))) h₁ (ask_job tight safe) lim le_rfl le_rfl (V.small_bdd ask_small) hK) (Above.refl whole slow)

end RangeLIS.Machine.Below

end

open RangeLIS.BelowHalf.Frame.Layers

keeps_functions hStart hPush hAsk startG assignG askG
auto hStart
auto hPush
auto hAsk
auto startG
auto assignG
auto askG

-- The loop is that of `HandPush.lean`: there is no translation of `Index.pushS`.
run_cmd if (← Lean.getEnv).contains `RangeLIS.Machine.C.RangeLIS.BelowHalf.Index.pushS.cert then throwError "Index.pushS was translated"
