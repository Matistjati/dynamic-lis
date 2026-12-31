import RangeLIS.Machine.BelowRoomLoop
import RangeLIS.Machine.BelowFinal

/-!
# An assignment: its memory at every moment

`assignG_space`: the generated program `assignG.code` with the loop of `HandLoop.lean`. First the file (its time is a bound for its memory), then the loop over the phases, then the new state is put together.
-/

set_option autoImplicit false
set_option maxRecDepth 20000

unseal RangeLIS.Machine.C.RangeLIS.BelowHalf.Frame.Frame.ty RangeLIS.Machine.C.RangeLIS.BelowHalf.Frame.Frame.R

namespace RangeLIS.Machine.BelowRoom

open V Space Sim CubeRoom
open RangeLIS.BelowHalf (Phase File assignS)
open RangeLIS.BelowHalf.Frame (Ledger)
open RangeLIS.BelowHalf.Frame.Layers (GFrame hPush)
open Final (Heap)
open Final.Word

variable {M : Final.Machine} {σ : Setting} {h : Heap} {S S₀ M₁ Sy : ℕ} {F : File × GFrame} {m : Ledger}

/-- The environment of `assignG`. -/
def argV (K e a c : ℕ) (vF vG : V) (p : ℕ) (v : ℤ) : V := pair (int K) (pair (int e) (pair (int a) (pair (int c) (pair (pair vF vG) (pair (int p) (int v))))))

theorem and_left {A B : Pr} : ∀ (h : Heap) (w : Final.Word), (And A B).P h w → A.P h w := fun _ _ i => i.1
theorem and_right {A B : Pr} : ∀ (h : Heap) (w : Final.Word), (And A B).P h w → B.P h w := fun _ _ i => i.2

/-- What is known of its word: the whole tree, and the frame. -/
def argP (σ : Setting) (y : V) (Sy : ℕ) (F : GFrame) (S : ℕ) : Pr := And (.tree y Sy) (.pair .any (.pair .any (.pair .any (.pair .any (.pair (.pair .any (Fr σ F S)) .any)))))

/-- The first part: the file. -/
noncomputable def fileC : V := seq (both (seq (path [true, true, true, true, false]) fst) (both (path [true, true, true, true, true, false]) (path [true, true, true, true, true, true]))) C.RangeLIS.BelowHalf.assignS.code

noncomputable def fileK : ℕ := 19 + (21 + 21 + 3) + 3 + C.RangeLIS.BelowHalf.assignS.k + 2
noncomputable def fileT (σ : Setting) (c : ℕ) : ℕ := σ.W * (fileK + C.RangeLIS.BelowHalf.assignS.req * c)

theorem file_ev (slow : σ.Slow 2) {K e a c p : ℕ} {v : ℤ} {f : File} {vF vG : V} (hF : (C.RangeLIS.BelowHalf.File.ty σ).R 0 f vF) (hp : σ.fits p) (hv : σ.fits v) (safe : C.RangeLIS.BelowHalf.assignS.Safe σ f p v)
    (le : (assignS f p v).cost ≤ σ.lim) : ∃ w, ((C.RangeLIS.BelowHalf.File.ty σ).prod (Ty.list (phaseT σ))).R 0 (assignS f p v).val w ∧
      Ev σ fileC (argV K e a c vF vG p v) (pair w (int (assignS f p v).cost)) (fileT σ (assignS f p v).cost) := by
  have h0 : Cert σ (assignS f p v).cost C.RangeLIS.BelowHalf.assignS.req (argV K e a c vF vG p v) f (seq (path [true, true, true, true, false]) fst) (C.RangeLIS.BelowHalf.File.ty σ) 19 :=
    Cert.of_free fun _ => ⟨vF, Flat.flat hF, ((Ev.path [true, true, true, true, false] _ rfl).seq Ev.fst).mono (tm0 σ.one (by decide))⟩
  have crt := (C.RangeLIS.BelowHalf.assignS.cert (slow.mono (by norm_num)) f p v h0 (Below.input [true, true, true, true, true, false] rfl ⟨rfl, hp⟩)
    (Below.input [true, true, true, true, true, true] rfl ⟨rfl, hv⟩) le_rfl safe)
  exact Below.run_of crt le

/-- The second part: the loop. -/
noncomputable def loopC : V := seq (both (both (quote firstC) ident) (both (seq (path [true, true, true, true, true, false]) snd) (seq (path [false, false]) snd))) Loop.prog
/-- The new state. -/
def joinC : V := both (both (seq (path [true, false, false]) fst) (path [false, false])) (quote (int 0))

theorem assignG_code : C.RangeLIS.BelowHalf.Frame.Layers.assignG.code = seq (both fileC ident) (seq (both (seq (both loopC ident) (seq (both joinC (path [false, true])) Rule.addCost)) (path [false, true])) Rule.addCost) := by
  unfold C.RangeLIS.BelowHalf.Frame.Layers.assignG.code fileC loopC joinC firstC phaseC
  rfl

theorem assignG_split (K e a c : ℕ) (F : File × GFrame) (p : ℕ) (v : ℤ) : (BelowHalf.Frame.Layers.assignG K e a c F p v).cost = (assignS F.1 p v).cost + (Loop.foldS hPush F.2 (assignS F.1 p v).val.2).cost ∧
    (BelowHalf.Frame.Layers.assignG K e a c F p v).val = ((assignS F.1 p v).val.1, (Loop.foldS hPush F.2 (assignS F.1 p v).val.2).val) := by
  have h := pushS_eq (BelowHalf.Frame.Layers.J K e a c) (assignS F.1 p v).val.2 F.2
  change _ = Loop.foldS hPush F.2 _ at h
  rw [← h]
  simp only [BelowHalf.Frame.Layers.assignG, BelowHalf.service, Steps.cost_bind, Steps.val_bind, Steps.cost_pure, Steps.val_pure, Nat.add_zero]
  trivial

noncomputable def fileS (σ : Setting) (Sy c : ℕ) : ℕ := fileC.pairs + Sy + 3 * fileT σ c
noncomputable def closeS (σ : Setting) (Sy c : ℕ) : ℕ := firstC.pairs + (fileS σ Sy c + 0 + 1 + Sy + 1) + 1
/-- Pairs that an assignment needs besides those in use at the start. `c`: the steps of the file. -/
noncomputable def assignE (σ : Setting) (F : GFrame) (S₀ M₁ Sy c : ℕ) : ℕ := 3 * fileT σ c + loopS σ (closeS σ Sy c) (fileS σ Sy c) F S₀ M₁ + 1000

theorem assignG_space (ag : Matches σ M) (whole : σ.W = σ.L) (slow : σ.Slow 2) (room : σ.Room C.RangeLIS.BelowHalf.Frame.Layers.hPush.room) {K e a c p : ℕ} {v' : ℤ} {vF vG : V}
    (hF : (C.RangeLIS.BelowHalf.File.ty σ).R 0 F.1 vF) (hp : σ.fits p) (hv : σ.fits v') (safe : Below.AssignSafe σ K e a c F p v') (le : (BelowHalf.Frame.Layers.assignG K e a c F p v').cost ≤ σ.lim)
    (hS : mirS F.2 ≤ S₀) (start : m.now ≤ M₁) (small : let zs := (assignS F.1 p v').val.2; ∀ k < zs.length, (st zs F.2 m k).2.now + costAt zs F.2 m k ≤ M₁) : let zs := (assignS F.1 p v').val.2
    HS M C.RangeLIS.BelowHalf.Frame.Layers.assignG.code (argP σ (argV K e a c vF vG p v') Sy F.2 (cap σ S₀ zs F.2 m 0))
      (.pair (.pair .any (Fr σ (BelowHalf.Frame.Layers.assignG K e a c F p v').val.2 (cap σ S₀ zs F.2 m zs.length))) .any) (assignE σ F.2 S₀ M₁ Sy (assignS F.1 p v').cost) := by
  intro zs
  obtain ⟨s1, s2⟩ := safe
  have s3 := dom_at zs F.2 m (s2 _ rfl)
  obtain ⟨cost, val⟩ := assignG_split K e a c F p v'
  rw [cost] at le
  have le1 : (assignS F.1 p v').cost ≤ σ.lim := (Nat.le_add_right _ _).trans le
  have le2 : (Loop.foldS hPush F.2 zs).cost ≤ σ.lim := (Nat.le_add_left _ _).trans le
  obtain ⟨w, ⟨w1, w2, rfl, r1, r2⟩, ev⟩ := file_ev (K := K) (e := e) (a := a) (c := c) (vG := vG) slow hF hp hv s1 le1
  have loop := phases_space (zs := zs) (F := F.2) (m := m) (S₀ := S₀) (M₁ := M₁) (Sf := closeS σ Sy (assignS F.1 p v').cost) (Sz := fileS σ Sy (assignS F.1 p v').cost)
    (env := pair (pair (pair w1 w2) (int (assignS F.1 p v').cost)) (argV K e a c vF vG p v')) ag whole slow room (fun k hk => s3 k hk trivial) small start le2 hS
  rw [show (Loop.foldS hPush F.2 zs).val = (BelowHalf.Frame.Layers.assignG K e a c F p v').val.2 by rw [val]] at loop
  -- the environment after the first part
  let E2 : Pr := And (.tree (pair (pair (pair w1 w2) (int (assignS F.1 p v').cost)) (argV K e a c vF vG p v')) (fileS σ Sy (assignS F.1 p v').cost + 0 + 1 + Sy + 1))
    (.pair (.pair (.pair .any (And (For (Ty.list (phaseT σ)) zs) (.reach (fileS σ Sy (assignS F.1 p v').cost)))) .any)
      (.pair .any (.pair .any (.pair .any (.pair .any (.pair (.pair .any (Fr σ F.2 (cap σ S₀ zs F.2 m 0))) .any))))))
  have toE2 : ∀ h x, (Pr.pair (.pair (.tree (pair w1 w2) (fileS σ Sy (assignS F.1 p v').cost)) (.tree (int (assignS F.1 p v').cost) 0)) (argP σ (argV K e a c vF vG p v') Sy F.2 (cap σ S₀ zs F.2 m 0))).P h x → E2.P h x := by
    rintro h x ⟨a, u, v, rfl, h1, h2, h3⟩
    refine ⟨join (S := fileS σ Sy (assignS F.1 p v').cost + 0 + 1) (S' := Sy) ⟨a, u, v, rfl, h1, join (S := fileS σ Sy (assignS F.1 p v').cost) (S' := 0) h2, h3.1⟩, a, u, v, rfl, h1, ?_, h3.2⟩
    obtain ⟨b, u2, v2, rfl, k1, k2, k3⟩ := h2
    obtain ⟨b', u3, v3, rfl, k4, k5, k6⟩ := split k2
    exact ⟨b, _, v2, rfl, k1, ⟨b', u3, v3, rfl, k4, ⟨_, k5.2⟩, ⟨w2, r2, k6.1⟩, k6.2⟩, _, k3.2⟩
  have part1 : HS M fileC (argP σ (argV K e a c vF vG p v') Sy F.2 (cap σ S₀ zs F.2 m 0)) (.pair (.tree (pair w1 w2) (fileS σ Sy (assignS F.1 p v').cost)) (.tree (int (assignS F.1 p v').cost) 0)) (3 * fileT σ (assignS F.1 p v').cost) :=
    (HS.ev ag ev).weaken (fun _ _ i => i.1) (fun h w i => by
      obtain ⟨a, u, v, h1, h2, h3, h4⟩ := split i
      exact ⟨a, u, v, h1, h2, h3, h4.1, Rch.tree h4.1⟩) le_rfl
  have part2 : HS M loopC E2 (.pair (Fr σ (BelowHalf.Frame.Layers.assignG K e a c F p v').val.2 (cap σ S₀ zs F.2 m zs.length)) .any) (loopS σ (closeS σ Sy (assignS F.1 p v').cost) (fileS σ Sy (assignS F.1 p v').cost) F.2 S₀ M₁ + 200) := by
    have a1 := HS.path_true (M := M) (A := (.pair (.pair .any (And (For (Ty.list (phaseT σ)) zs) (.reach (fileS σ Sy (assignS F.1 p v').cost)))) .any)) (HS.path_true (A := .any) (HS.path_true (A := .any) (HS.path_true (A := .any)
      (HS.path_true (A := .any) (HS.path_fst (A := (.pair .any (Fr σ F.2 (cap σ S₀ zs F.2 m 0)))) (B := .any))))))
    have a2 := HS.path_false (M := M) (B := (.pair .any (.pair .any (.pair .any (.pair .any (.pair (.pair .any (Fr σ F.2 (cap σ S₀ zs F.2 m 0))) .any))))))
      (HS.path_fst (A := (.pair .any (And (For (Ty.list (phaseT σ)) zs) (.reach (fileS σ Sy (assignS F.1 p v').cost))))) (B := .any))
    have a3 := ((a1.seq HS.snd).both (a2.seq HS.snd)).weaken (A := E2) and_right (fun _ _ => id) le_rfl
    have a4 := (HS.quote (M := M) (v := firstC) (P := E2)).both (HS.ident.weaken (A := E2) and_left (fun _ _ => id) le_rfl)
    exact (((a4.both a3).weaken (fun _ _ => id) (fun _ _ => pair_mono (fun _ _ => join) (fun _ _ => id)) le_rfl).seq loop).le (by omega)
  have part3 : HS M joinC (.pair (.pair (Fr σ (BelowHalf.Frame.Layers.assignG K e a c F p v').val.2 (cap σ S₀ zs F.2 m zs.length)) .any) E2)
      (.pair (.pair .any (Fr σ (BelowHalf.Frame.Layers.assignG K e a c F p v').val.2 (cap σ S₀ zs F.2 m zs.length))) (.num 0)) 100 := by
    refine (HS.both (HS.both (HS.seq (HS.weaken (HS.path_true (HS.path_false HS.path_fst)) (fun _ _ => pair_mono (fun _ _ => id) and_right) (fun _ _ => id) le_rfl) HS.fst) (HS.path_false HS.path_fst)) HS.const).le (by omega)
  rw [assignG_code]
  refine (part1.bind ((part2.bind part3).weaken toE2 (fun _ _ => id) le_rfl)).le ?_
  unfold assignE
  omega

end RangeLIS.Machine.BelowRoom
