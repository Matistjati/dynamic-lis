import RangeLIS.PaperText.CTimeAsk
import RangeLIS.PaperText.CCountLocalSeams

/-! # Time, 6: the stored trees at an external event (§"Probes and external events")

"If neither `x₁` nor `x₂+1` lies in `(α,β]` … nothing has to be done" (`IsShort.keep`, `IsLay.keep`). Otherwise "repair its tree at the seams `x₁` and `x₂+1`"
(`extShort`), and for a layer "repair the first tree at the same seams; find the interval `[i₁,i₂]` of the pivots whose weight changes, with the first tree in
the state `↑`; repair the second tree at the seams `i₁` and `i₂+1`" (`findI`, `extLay` in the next file). -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText Steps

/-! ## Without a seam nothing has to be done -/

section
variable {ι : Type} [Inhabited ι] [DecidableEq ι] {A : Tab ι} {lam : ℕ} {v' : ι → ℕ → ℤ}

/-- "If a node has no seam between two of its rows, then all differences between its values stay the same, and with them its switches." -/
theorem IsTr.keep {T : Tr ι} (h : IsTr A lam T) (ok : A.Ok)
    (hc : ∀ x ∈ A.Rs, ∀ y ∈ A.Rs, A.κ x < A.κ y → ∀ j < A.N, A.jo y ≤ j → v' y j - v' x j = A.v y j - A.v x j) : IsTr (A.upd v') lam T := by
  have r := h.rows
  refine ⟨⟨r.sorted, r.set, r.J⟩, ?_, h.sw.depth⟩
  rcases Nat.eq_zero_or_pos T.R.size with h0 | h0
  · have g := h.sw.good
    rcases ht : T.t with _ | ⟨s, s', l, u⟩
    · simp [Switch.SwT.Good, h0]
    · rw [ht, h0] at g; exact absurd g.1 (by simp)
  · refine Switch.good_congr (r.data (τ := 0) (ev := fun i j => pure (A.v T.R[i]! j)) ok fun i _ j _ _ => ⟨rfl, le_rfl⟩) T.t 0 (T.R.size - 1) h.sw.good (by omega) ?_
    rintro i - hi ⟨j, j1, -, j3, j4⟩
    dsimp only at j3; rw [r.J _ (by omega)] at j3
    have := hc _ (r.mem (show i < T.R.size by omega)) _ (r.mem (show i + 1 < T.R.size by omega)) (r.sorted i (i+1) (by omega) (by omega)) j j1 j3
    exact j4 (by dsimp only [Tab.upd]; omega)

theorem IsDuo.keep {R1 : Finset ι} {D : Duo ι} (h : IsDuo A R1 lam D) (ok : A.Ok)
    (hc : ∀ x ∈ A.Rs, ∀ y ∈ A.Rs, A.κ x < A.κ y → ∀ j < A.N, A.jo y ≤ j → v' y j - v' x j = A.v y j - A.v x j) : IsDuo (A.upd v') R1 lam D :=
  ⟨h.big.keep (ok.on h.sub1) fun x hx y hy => hc x (h.sub1 hx) y (h.sub1 hy), h.small.keep (ok.on h.sub2) fun x hx y hy => hc x (h.sub2 hx) y (h.sub2 hy),
    h.sorted, h.union, h.disj⟩

end

variable {Q : ℕ} {C : View Q} {W : ℕ × ℕ} {D q τ lam : ℕ} {f : ℕ → ℕ} {x1 x2 : ℕ}

/-- The copy with another profile. -/
def View.prof (C : View Q) (f : ℕ → ℕ) : View Q := { C with f := f }

theorem IsView.prof (h : IsView C) (hf : IsProf C.Y f) : IsView (C.prof f) := ⟨h.hS, h.hSM, h.hY, h.P0, h.P, h.K0, h.K, hf⟩

/-- The profile changes by one on `[x₁,x₂]`, up or down. -/
def Bump (Y : ℕ) (f f' : ℕ → ℕ) (x1 x2 : ℕ) : Prop :=
  (∀ x ≤ Y, f' x = f x + if x1 ≤ x ∧ x ≤ x2 then 1 else 0) ∨ (∀ x ≤ Y, f x = f' x + if x1 ≤ x ∧ x ≤ x2 then 1 else 0)

/-- A seam has `x₁` or `x₂+1` between its rows. -/
theorem Bump.seam {Y : ℕ} {f' : ℕ → ℕ} (h : Bump Y f f' x1 x2) {x y : ℕ} (hxy : x < y) (hy : y ≤ Y) (hne : (f' y : ℤ) - f' x ≠ f y - f x) :
    ∃ c ∈ [x1, x2 + 1], x < c ∧ c ≤ y := by
  have : (x < x1 ∧ x1 ≤ y) ∨ (x < x2 + 1 ∧ x2 + 1 ≤ y) := by
    rcases h with h | h
    · exact ext_seams h hxy hy hne
    · exact ext_seams h hxy hy hne.symm
  rcases this with h | h
  · exact ⟨x1, by simp, h⟩
  · exact ⟨x2 + 1, by simp, h⟩

/-! ## A short window -/

/-- "short window: repair its tree at the seams `x₁` and `x₂+1`"; `rf` reads the new profile. -/
def extShort (rf : ℕ → Steps ℤ) (rt : ℕ → ℕ → Steps ℤ) (β x1 x2 : ℕ) (S : Duo ℕ) : Steps (Duo ℕ) := repairD id (β + 1) (evS rf rt) S [x1, x2 + 1]

theorem extShort_spec (hC : IsView C) (hf : IsProf C.Y f) (hb : Bump C.Y C.f f x1 x2) (hW : W.2 ≤ C.Y) {K0 : Finset ℕ} {S : Duo ℕ} (h : IsShort C K0 W lam S)
    {rf : ℕ → Steps ℤ} {rt : ℕ → ℕ → Steps ℤ} (hrf : RdF (C.prof f) rf τ) (hrt : RdT C W rt τ) (hl : 1 ≤ lam) (h1 : #(winRows C.K W) ≤ 2 ^ lam)
    (h2 : W.2 + 1 ≤ 2 ^ lam) :
    IsShort (C.prof f) K0 W lam (extShort rf rt W.2 x1 x2 S).val ∧ (extShort rf rt W.2 x1 x2 S).cost ≤ 204 * (lam ^ 2 * (lam + 2 * τ)) := by
  obtain ⟨a1, a2⟩ := repairD_spec (A := shortTab C W) (v' := (shortTab (C.prof f) W).v) (cuts := [x1, x2 + 1]) h (shortTab_ok hC hW) (shortTab_ok (hC.prof hf) hW)
    (evS_ok (C := C.prof f) hrf hrt hW) hl h1 h2 fun x hx y hy hxy j hj hf' hne => by
      change x < y at hxy
      have := mem_winRows.1 (show y ∈ winRows C.K W from hy)
      change ∃ c ∈ [x1, x2 + 1], x < c ∧ c ≤ y
      refine hb.seam hxy (by omega) fun e => hne ?_
      change ((f y : ℤ) + T C.M C.P y j) - (f x + T C.M C.P x j) = ((C.f y : ℤ) + T C.M C.P y j) - (C.f x + T C.M C.P x j); linarith
  refine ⟨a1, a2.trans ?_⟩
  have p : 1 * 1 ≤ lam ^ 2 * (lam + 2 * τ) := Nat.mul_le_mul (Nat.pow_pos hl) (by omega)
  simp only [List.length_cons, List.length_nil]; omega

/-- "If neither `x₁` nor `x₂+1` lies in `(α,β]` … all values in its trees change by the same amount, and nothing has to be done." -/
theorem Bump.same {Y : ℕ} {f' : ℕ → ℕ} (h : Bump Y f f' x1 x2) (hn : ¬ Hit x1 x2 W) (hW : W.2 ≤ Y) {x y : ℕ} (hx : W.1 ≤ x) (hxy : x < y) (hy : y < W.2) :
    (f' y : ℤ) - f' x = f y - f x := by
  by_contra hne
  obtain ⟨c, hc, h1, h2⟩ := h.seam hxy (by omega) hne
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  refine hn ?_
  rcases hc with rfl | rfl
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

theorem IsShort.keep (hC : IsView C) (hb : Bump C.Y C.f f x1 x2) (hn : ¬ Hit x1 x2 W) (hW : W.2 ≤ C.Y) {K0 : Finset ℕ} {S : Duo ℕ}
    (h : IsShort C K0 W lam S) : IsShort (C.prof f) K0 W lam S :=
  IsDuo.keep (A := shortTab C W) (v' := (shortTab (C.prof f) W).v) h (shortTab_ok hC hW) fun x hx y hy hxy j _ _ => by
    change x < y at hxy
    have : (f y : ℤ) - f x = C.f y - C.f x := hb.same hn hW (mem_winRows.1 hx).1 hxy (mem_winRows.1 hy).2.1
    change ((f y : ℤ) + T C.M C.P y j) - (f x + T C.M C.P x j) = ((C.f y : ℤ) + T C.M C.P y j) - (C.f x + T C.M C.P x j); linarith

/-! ## The first tree of a layer -/

theorem extFirst_spec (hC : IsView C) (hf : IsProf C.Y f) (hb : Bump C.Y C.f f x1 x2) (hW : W.2 ≤ C.Y) {R : Array (ℕ × ℕ)} (hL : Listed (layer C.P0 W D q) R)
    {R1 : Finset ℕ} {F : Duo ℕ} (h : IsDuo (firstTab C W R) R1 lam F) {rf : ℕ → Steps ℤ} {ra : ℕ → ℕ → Steps ℤ} (hrf : RdF (C.prof f) rf τ) (hra : RdA C W R ra τ)
    (hl : 1 ≤ lam) (h1 : #(winRows C.K W) ≤ 2 ^ lam) (h2 : R.size ≤ 2 ^ lam) :
    IsDuo (firstTab (C.prof f) W R) R1 lam (repairD id R.size (evF rf ra) F [x1, x2 + 1]).val ∧
      (repairD id R.size (evF rf ra) F [x1, x2 + 1]).cost ≤ 204 * (lam ^ 2 * (lam + 2 * τ)) := by
  obtain ⟨a1, a2⟩ := repairD_spec (A := firstTab C W R) (v' := (firstTab (C.prof f) W R).v) (cuts := [x1, x2 + 1]) h (firstTab_ok hC hW hL)
    (firstTab_ok (hC.prof hf) hW hL) (evF_ok (C := C.prof f) hrf hra hL hW) hl h1 h2 fun x hx y hy hxy j hj hf' hne => by
      change x < y at hxy
      have := mem_winRows.1 (show y ∈ winRows C.K W from hy)
      change ∃ c ∈ [x1, x2 + 1], x < c ∧ c ≤ y
      refine hb.seam hxy (by omega) fun e => hne ?_
      change fstVal C.P f R[j]! y - fstVal C.P f R[j]! x = fstVal C.P C.f R[j]! y - fstVal C.P C.f R[j]! x
      unfold fstVal; linarith
  refine ⟨a1, a2.trans ?_⟩
  have p : 1 * 1 ≤ lam ^ 2 * (lam + 2 * τ) := Nat.mul_le_mul (Nat.pow_pos hl) (by omega)
  simp only [List.length_cons, List.length_nil]; omega

theorem ext_first_keep (hC : IsView C) (hb : Bump C.Y C.f f x1 x2) (hn : ¬ Hit x1 x2 W) (hW : W.2 ≤ C.Y) {R : Array (ℕ × ℕ)} (hL : Listed (layer C.P0 W D q) R)
    {R1 : Finset ℕ} {F : Duo ℕ} (h : IsDuo (firstTab C W R) R1 lam F) : IsDuo (firstTab (C.prof f) W R) R1 lam F :=
  IsDuo.keep (A := firstTab C W R) (v' := (firstTab (C.prof f) W R).v) h (firstTab_ok hC hW hL) fun x hx y hy hxy j _ _ => by
    change x < y at hxy
    have : (f y : ℤ) - f x = C.f y - C.f x := hb.same hn hW (mem_winRows.1 hx).1 hxy (mem_winRows.1 hy).2.1
    change fstVal C.P f R[j]! y - fstVal C.P f R[j]! x = fstVal C.P C.f R[j]! y - fstVal C.P C.f R[j]! x
    unfold fstVal; linarith

end RangeLIS.PaperText.Cube
