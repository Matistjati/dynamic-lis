import RangeLIS.Machine.BelowRoomStep

/-!
# Any number of operations: `Final.Run` with one bound for the memory

`stateAt as`: the state after the assignments `as`; `ledgerAt as` its ledger. `Mem Λ`: the counted memory is at most `Λ` after every sequence of assignments and at every moment of the next operation (this is
`Remembers` of `FrameReach.lean`; `BelowRoomPlay.lean` gets it from the headline theorem). `Fit`: the conditions about sizes, for each state of a run: **they are not proved here**.

**`run_space`**: from a word for the state after `as`, any number of operations against any policy, on the heap machine: the events are those of the counted run (`toEv`: the same answers, `opT` steps), and never are more than
`stepS` pairs in use besides the program.
-/

set_option autoImplicit false
set_option maxRecDepth 20000

namespace RangeLIS.Machine.BelowRoom

open V Space Sim CubeRoom
open RangeLIS.BelowHalf (Phase File assignS buildS fileRun filePhases filePhases_append Policy Req Reply)
open RangeLIS.BelowHalf.Frame (Ledger goF goF_append startF Remembers rangeLisS During)
open RangeLIS.BelowHalf.Frame.Layers (GFrame hPush assignG askG E assignG_eq askG_eq hPush_eq during_phase)
open Final (Heap Within Op Event Run)
open Final.Word

/-! ### The states of a run -/

section
variable (K e a c : ℕ) (bits : List Bool) (A : List ℤ)

/-- The frame that preprocessing makes. -/
def frame₀ : Steps GFrame := startF E K e a c bits A.length (buildS A).val.own
noncomputable def ledgerAt (as : List (ℕ × ℤ)) : GFrame × Ledger := goF E (filePhases (buildS A).val as) (frame₀ K e a c bits A).val ⟨(frame₀ K e a c bits A).cost, 0⟩
noncomputable def stateAt (as : List (ℕ × ℤ)) : File × GFrame := (fileRun (buildS A).val as, (ledgerAt K e a c bits A as).1)

/-- **The counted memory is at most `Λ`**, always. -/
def Mem (Λ : ℕ) : Prop := ∀ as : List (ℕ × ℤ), (∀ x ∈ as, x.1 < A.length) →
  Remembers E K e a c bits A (stateAt K e a c bits A as) as (buildS A).val (frame₀ K e a c bits A) (ledgerAt K e a c bits A as) Λ

/-- **What is left to prove about sizes**, for the operations: every number of a run fits into a word. It is asked only for states that are stored in the machine. -/
structure Fit (σ : Setting) (B : ℕ) : Prop where
  input : ∀ z : ℤ, z.natAbs ≤ A.length + B → σ.fits z
  assign : ∀ as : List (ℕ × ℤ), (∀ x ∈ as, x.1 < A.length ∧ |x.2| ≤ B) → (∃ w, (Below.stateT σ).R 0 (stateAt K e a c bits A as) w) → ∀ (x : ℕ) (v : ℤ), x < A.length → |v| ≤ B →
    Below.AssignSafe σ K e a c (stateAt K e a c bits A as) x v ∧ (assignG K e a c (stateAt K e a c bits A as) x v).cost ≤ σ.lim
  ask : ∀ as : List (ℕ × ℤ), (∀ x ∈ as, x.1 < A.length ∧ |x.2| ≤ B) → (∃ w, (Below.stateT σ).R 0 (stateAt K e a c bits A as) w) → ∀ l r, l ≤ A.length → r < A.length →
    Below.AskSafe σ K e a c (stateAt K e a c bits A as) l r ∧ (askG K e a c (stateAt K e a c bits A as) l r).cost ≤ σ.lim
end

variable {M : Final.Machine} {σ : Setting} {K e a c : ℕ} {bits : List Bool} {A : List ℤ} {Λ D S₀ B : ℕ}

theorem st_end (zs : List Phase) (F : GFrame) (m : Ledger) : st zs F m zs.length = goF E zs F m := by unfold st; rw [List.take_length]

/-- One more assignment. -/
theorem state_next (as : List (ℕ × ℤ)) (x : ℕ) (v : ℤ) : let s := stateAt K e a c bits A as; let zs := (assignS s.1 x v).val.2
    stateAt K e a c bits A (as ++ [(x, v)]) = (assignG K e a c s x v).val ∧ (ledgerAt K e a c bits A (as ++ [(x, v)])).2 = (st zs s.2 (ledgerAt K e a c bits A as).2 zs.length).2 := by
  intro s zs
  have h1 : ledgerAt K e a c bits A (as ++ [(x, v)]) = goF E zs s.2 (ledgerAt K e a c bits A as).2 := by
    unfold ledgerAt
    have h : filePhases (buildS A).val (as ++ [(x, v)]) = filePhases (buildS A).val as ++ zs := by
      rw [filePhases_append]; simp only [filePhases, List.append_nil]; rfl
    exact (congrArg (goF E · _ _) h).trans (goF_append E _ _ _ _)
  have h2 : fileRun (buildS A).val (as ++ [(x, v)]) = (assignS s.1 x v).val.1 := by simp only [fileRun, List.foldl_append, List.foldl_cons, List.foldl_nil]; rfl
  refine ⟨?_, by rw [h1, st_end]⟩
  rw [(assignG_split K e a c s x v).2, fold_val _ _ (ledgerAt K e a c bits A as).2, st_end]
  exact Prod.ext h2 (congrArg Prod.fst h1)

/-- The parameters and the mirror keep their sizes. -/
theorem sizes_at (as : List (ℕ × ℤ)) : envS (stateAt K e a c bits A as).2 = envS (frame₀ K e a c bits A).val ∧ mirS (stateAt K e a c bits A as).2 = mirS (frame₀ K e a c bits A).val := by
  have h := envs_at (F := (frame₀ K e a c bits A).val) (m := ⟨(frame₀ K e a c bits A).cost, 0⟩) (zs := filePhases (buildS A).val as) le_rfl
  rw [st_end] at h
  exact h

theorem bounds_at (mem : Mem K e a c bits A Λ) (hD : envS (frame₀ K e a c bits A).val ≤ D) (hS : mirS (frame₀ K e a c bits A).val ≤ S₀) {as : List (ℕ × ℤ)} (h : ∀ x ∈ as, x.1 < A.length) :
    Bounds (stateAt K e a c bits A as) (ledgerAt K e a c bits A as).2 S₀ D Λ := by
  obtain ⟨h1, h2⟩ := sizes_at (K := K) (e := e) (a := a) (c := c) (bits := bits) (A := A) as
  have s := (mem as h).size
  unfold BelowHalf.Frame.arrays at s
  exact ⟨h1 ▸ hD, h2 ▸ hS, by omega, by omega⟩

/-! Inside an assignment. First for any state, in small steps: two of the other kernels (`scripts/kernels.sh`) do not finish a comparison of the terms with `st` and `hPush` and those with `goF E` and `pushF E`
as they stand. -/

theorem st_fst (zs : List Phase) (F : GFrame) (m : Ledger) (k : ℕ) : (st zs F m k).1 = (goF E (zs.take k) F m).1 := rfl
theorem st_snd (zs : List Phase) (F : GFrame) (m : Ledger) (k : ℕ) : (st zs F m k).2 = (goF E (zs.take k) F m).2 := rfl

theorem push_le {F : GFrame} {z : Phase} {l b : ℕ} (h : l + (BelowHalf.Frame.pushF E F z).cost ≤ b) : l + (hPush F z).cost ≤ b := by rw [hPush_eq]; exact h

theorem during_file {n : ℕ} {s : File × GFrame} {m : Ledger} (d : During E K e a c n s m Λ) {x : ℕ} (hx : x < n) (v : ℤ) : (assignS s.1 x v).cost ≤ Λ := by
  have := d.file x v hx
  omega

theorem during_turn {n : ℕ} {s : File × GFrame} {m : Ledger} (d : During E K e a c n s m Λ) {x : ℕ} (hx : x < n) (v : ℤ) {k : ℕ} (hk : k < (assignS s.1 x v).val.2.length) :
    (st (assignS s.1 x v).val.2 s.2 m k).2.now + costAt (assignS s.1 x v).val.2 s.2 m k ≤ Λ := by
  rw [costAt_eq]
  exact push_le (during_phase d (φ := s.1) (f := s.2) rfl rfl hx v (by rw [← take_next hk]; exact List.take_prefix _ _) (st_fst _ _ _ _) (st_snd _ _ _ _))

/-- Inside an assignment. -/
theorem during_at (mem : Mem K e a c bits A Λ) {as : List (ℕ × ℤ)} (h : ∀ x ∈ as, x.1 < A.length) {x : ℕ} (hx : x < A.length) (v : ℤ) : let s := stateAt K e a c bits A as; let zs := (assignS s.1 x v).val.2
    (assignS s.1 x v).cost ≤ Λ ∧ ∀ k < zs.length, (st zs s.2 (ledgerAt K e a c bits A as).2 k).2.now + costAt zs s.2 (ledgerAt K e a c bits A as).2 k ≤ Λ :=
  ⟨during_file (mem as h).during hx v, fun _ hk => during_turn (mem as h).during hx v hk⟩

theorem query_at (mem : Mem K e a c bits A Λ) {as : List (ℕ × ℤ)} (h : ∀ x ∈ as, x.1 < A.length) (l r : ℕ) : (askG K e a c (stateAt K e a c bits A as) l r).cost ≤ Λ := by
  have := (mem as h).during.ask l r
  rw [askG_eq]
  change _ + _ + ((rangeLisS K e a c).ask (stateAt K e a c bits A as) l r).cost ≤ Λ at this
  exact (Nat.le_add_left _ _).trans this

/-! ### Requests and operations -/

def reqOp : Req → Op
  | .assign p v => .assign p (some v)
  | .ask l r => .query l r
def opReq : Op → Option Req
  | .assign p (some v) => some (.assign p v)
  | .assign _ none => none
  | .query l r => some (.ask l r)
def replyZ : Reply → ℤ
  | .ack => 0
  | .len k => k

/-- The policy of the machine, as one of the counted theorem. -/
def polOf (policy : List ℤ → Op) : Policy := fun seen => opReq (policy (seen.map replyZ))

/-- An event of the counted run, on the machine. -/
noncomputable def toEv (σ : Setting) (v : BelowHalf.Event) : Event := ⟨reqOp v.req, replyZ v.reply, opT σ v.steps⟩

/-- What `BelowHalfLIS` asks of a policy. -/
def Fair (n B : ℕ) (policy : List ℤ → Op) : Prop := ∀ seen, (policy seen).Ok n B ∧ ∀ x, policy seen ≠ .assign x none

theorem run_one {τ : Type} (S : BelowHalf.Service τ) {π : Policy} {q : Req} {seen : List Reply} (h : π seen = some q) (s : ℕ) (st : S.State) :
    S.run π (s + 1) st seen = ⟨q, (S.serve st q).val.2, (S.serve st q).cost⟩ :: S.run π s (S.serve st q).val.1 ((S.serve st q).val.2 :: seen) := by
  simp only [BelowHalf.Service.run, h]

theorem run_cons {p d : Final.Word} {policy : List ℤ → Op} {S s : ℕ} {h : Heap} {seen : List ℤ} {q : Op} (e : policy seen = q) {z : ℤ} {t : ℕ} {es : List Event}
    (i : let (h₁, w) := q.tree.load h
      let (h₂, x) := Final.cons h₁ d w
      ∃ h' v d', Final.Runs M S t h₂ p x h' v ∧ h'.at v = some (d', num z) ∧ Run M p policy S s h' d' (z :: seen) es) : Run M p policy S (s + 1) h d seen (⟨q, z, t⟩ :: es) := by
  subst e
  obtain ⟨h', v, d', i1, i2, i3⟩ := i
  exact ⟨t, h', v, d', z, es, i1, i2, rfl, i3⟩

/-- **Any number of operations.** -/
theorem run_space (ag : Matches σ M) (whole : σ.W = σ.L) (slow : σ.Slow 2) (room : σ.Room (opQ K e a c)) (mem : Mem K e a c bits A Λ) (fit : Fit K e a c bits A σ B)
    (hD : envS (frame₀ K e a c bits A).val ≤ D) (hS : mirS (frame₀ K e a c bits A).val ≤ S₀) {policy : List ℤ → Op} (fair : Fair A.length B policy) {p : Final.Word} :
    ∀ (s : ℕ) (as : List (ℕ × ℤ)) (seen : List Reply) (h : Heap) (d : Final.Word), (∀ x ∈ as, x.1 < A.length ∧ |x.2| ≤ B) → Rep h p (progV K e a c) →
      (Sw σ (stateAt K e a c bits A as) (S₀ + gain σ (envS (frame₀ K e a c bits A).val) * (ledgerAt K e a c bits A as).2.now)).P h d →
      Run M p policy ((progV K e a c).pairs + stepS σ S₀ D Λ) s h d (seen.map replyZ) (((rangeLisS K e a c).run (polOf policy) s (stateAt K e a c bits A as) seen).map (toEv σ))
  | 0, _, _, _, _, _, _, _ => rfl
  | s + 1, as, seen, h, d, good, rp, hd => by
    have good' : ∀ x ∈ as, x.1 < A.length := fun x hx => (good x hx).1
    have b := bounds_at mem hD hS good'
    have st₀ : ∃ w, (Below.stateT σ).R 0 (stateAt K e a c bits A as) w := let ⟨w, h1, _⟩ := hd.1; ⟨w, h1⟩
    have hd' := hd
    rw [← (sizes_at (K := K) (e := e) (a := a) (c := c) (bits := bits) (A := A) as).1] at hd'
    obtain ⟨ok, ne⟩ := fair (seen.map replyZ)
    cases q : policy (seen.map replyZ) with
    | assign x ov =>
      cases ov with
      | none => exact absurd q (ne x)
      | some v =>
        rw [q] at ok
        obtain ⟨hx, hv⟩ : x < A.length ∧ |v| ≤ B := ok
        obtain ⟨safe, le⟩ := fit.assign as good st₀ x v hx hv
        have vb : v.natAbs ≤ B := by rw [Int.abs_eq_natAbs] at hv; exact_mod_cast hv
        obtain ⟨f1, f2⟩ := during_at mem good' hx v
        obtain ⟨n1, n2⟩ := state_next (K := K) (e := e) (a := a) (c := c) (bits := bits) (A := A) as x v
        obtain ⟨h', r, d', r1, r2, r3, r4⟩ := assign_step ag whole slow room (fit.input x (by rw [Int.natAbs_natCast]; omega)) (fit.input v (by omega)) safe le b f2 f1 rp hd'
        dsimp only at r4
        rw [← n1, ← n2, (sizes_at (K := K) (e := e) (a := a) (c := c) (bits := bits) (A := A) as).1] at r4
        have ih := run_space ag whole slow room mem fit hD hS fair s (as ++ [(x, v)]) (.ack :: seen) h' d' (fun y hy => by
          rcases List.mem_append.1 hy with hy | hy
          · exact good y hy
          · rw [List.mem_singleton.1 hy]; exact ⟨hx, hv⟩) (rp.mono r3) r4
        have e0 : polOf policy seen = some (.assign x v) := by unfold polOf; rw [q]; rfl
        have e1 : (rangeLisS K e a c).run (polOf policy) (s + 1) (stateAt K e a c bits A as) seen =
            ⟨.assign x v, .ack, (assignG K e a c (stateAt K e a c bits A as) x v).cost⟩ :: (rangeLisS K e a c).run (polOf policy) s (stateAt K e a c bits A (as ++ [(x, v)])) (.ack :: seen) := by
          rw [n1, assignG_eq]
          exact run_one (rangeLisS K e a c) e0 s _
        rw [e1]
        exact run_cons q ⟨h', r, d', r1, r2, ih⟩
    | query l r =>
      rw [q] at ok
      obtain ⟨hl, hr⟩ : l ≤ A.length ∧ r < A.length := ok
      obtain ⟨safe, le⟩ := fit.ask as good st₀ l r hl hr
      obtain ⟨h', v, d', r1, r2, r3, r4⟩ := ask_step ag whole slow room (fit.input l (by rw [Int.natAbs_natCast]; omega)) (fit.input r (by rw [Int.natAbs_natCast]; omega)) safe le b (query_at mem good' l r) rp hd'
      rw [(sizes_at (K := K) (e := e) (a := a) (c := c) (bits := bits) (A := A) as).1] at r4
      have ih := run_space ag whole slow room mem fit hD hS fair s as (.len (askG K e a c (stateAt K e a c bits A as) l r).val :: seen) h' d' good (rp.mono r3) r4
      have e0 : polOf policy seen = some (.ask l r) := by unfold polOf; rw [q]; rfl
      have e1 : (rangeLisS K e a c).run (polOf policy) (s + 1) (stateAt K e a c bits A as) seen =
          ⟨.ask l r, .len (askG K e a c (stateAt K e a c bits A as) l r).val, (askG K e a c (stateAt K e a c bits A as) l r).cost⟩ ::
            (rangeLisS K e a c).run (polOf policy) s (stateAt K e a c bits A as) (.len (askG K e a c (stateAt K e a c bits A as) l r).val :: seen) := by
        rw [askG_eq]
        exact run_one (rangeLisS K e a c) e0 s _
      rw [e1]
      exact run_cons q ⟨h', v, d', r1, r2, ih⟩

end RangeLIS.Machine.BelowRoom
