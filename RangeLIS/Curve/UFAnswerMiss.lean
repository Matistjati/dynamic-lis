import RangeLIS.Curve.UFAnswerView

/-!
# A miss in the view, and the sum of the allowances

**Paper:** `lem:regions`.

`Shown.miss`: at most the part `1 / bits ^ 3` of the layers of a cell misses a pair (`Standing.cover`).  `Shown.excess`: what a sum of allowances above `κ` leaves.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Quest

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat)
open RangeLIS.PaperText.Below (bits)
open RangeLIS.Curve.Ind (Meaning Scene Kinds LogKit TermKit HighTerm FlatTerm term_range)

variable {σ τ : Type} {B K D now κ m c π t : ℕ} {N : Ind.Num} {W : Ind.Truth} {I : Ind.Place} {M : Meaning} {Y : Ind.Depth} {L : LogKit} {T : TermKit} {Name : ℤ → Prop} {f : Mat} {Λ : ℤ}

/-- Two lists side by side: the second one misses at least as often. -/
theorem count_side {α β : Type} (p : α → Prop) (q : β → Prop) [DecidablePred p] [DecidablePred q] : ∀ (A : List α) (E : List β), A.length = E.length → (∀ (γ : ℕ) (a : α) (b : β), A[γ]? = some a → E[γ]? = some b → p a → q b) → A.countP (fun a => decide (p a)) ≤ E.countP fun b => decide (q b)
  | [], _, _, _ => by simp
  | a :: A, [], h, _ => by simp at h
  | a :: A, b :: E, h, k => by
    have ih := count_side p q A E (by simpa using h) fun γ x y h1 h2 => k (γ + 1) x y (by simpa using h1) (by simpa using h2)
    have := k 0 a b rfl rfl
    simp only [List.countP_cons, decide_eq_true_eq]
    split_ifs <;> first | omega | (exfalso; tauto)

namespace Shown

variable {U : One.View σ τ} {cell : Gen × Term → One.CellS σ τ} {lw : Gen × Term → One.LowS τ}

/-- What a sum of allowances above `κ` leaves. -/
theorem excess {α : Type} (g h : α → ℕ) (n : α → ℕ) {κ q c : ℕ} : ∀ L : List α, (∀ x ∈ L, n x ≤ q ∧ g x ≤ κ + c * h x) → (L.map fun x => n x * (g x - κ)).sum ≤ q * c * (L.map h).sum
  | [], _ => by simp
  | x :: L, k => by
    obtain ⟨a, b⟩ := k x List.mem_cons_self
    have ih  := excess g h n L fun y hy => k y (List.mem_cons_of_mem _ hy)
    have : n x * (g x - κ) ≤ q * (c * h x) := Nat.mul_le_mul a (by omega)
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, Nat.mul_add, Nat.mul_assoc q c (h x)]; omega

/-- A layer misses a pair in the state if it misses it in the view. -/
theorem miss (H : Shown W I M Y T Name f Λ π t κ c m U cell lw) (hS : Scene B N K W I M Y L T D now K) (ht : I.D₀ ≤ t ∧ t ≤ D) {x : Gen × Term} (hx : x ∈ his M.G T (I.loc W t)) {leg : ℕ → High.Legs}
    (hl : ∀ (γ : ℕ) (l : StandLayer) (Z : One.LayerS σ τ), (T.stand x.2)[γ]? = some l → (cell x).layers[γ]? = some Z → (∀ y p, (full x.2.dom.r₁ x.2.dom.r₂ l.p₀ l.p₁).Feas y p → (leg Z.name).A y p = Y.A x.2 l t y p) ∧ ∀ p j, (full l.p₀ l.p₁ x.2.dom.c₁ x.2.dom.c₂).Feas p j → (leg Z.name).C p j = Y.C x.2 l t p j)
    {y j : ℤ} (hj : x.2.dom.Has y j) [DecidablePred fun Z : One.LayerS σ τ => ¬∃ p, One.Meets (leg Z.name) Z.p₀ Z.p₁ (I.score W t) y j p] :
    ((cell x).layers.countP fun Z => decide ¬∃ p, One.Meets (leg Z.name) Z.p₀ Z.p₁ (I.score W t) y j p) ≤ W.Q / bits W.n ^ 3 := by
  classical
  obtain ⟨hh, ⟨s1, s2⟩, -, -, -⟩ := H.at_high hS ht hx
  obtain ⟨m1, m2⟩ := mem_his.1 hx
  obtain ⟨H₀, st⟩ := hh.stand
  have cov := st.cover t y j s1 s2 hj
  have e := card_get (fun l : StandLayer => ¬ ∃ p, (l.p₀ ≤ p ∧ p ≤ l.p₁) ∧ (y ≤ Y.ht x.2 l p ∧ Y.ht x.2 l p ≤ j) ∧ Y.A x.2 l t y p + Y.C x.2 l t p j = I.score W t y j) (T.stand x.2)
  rw [e, hh.few.1.1] at cov
  rw [Nat.le_div_iff_mul_le (by have := st.sample; omega), mul_comm]
  refine (Nat.mul_le_mul_left _ (count_side _ _ _ _ (H.cells x m1 m2).2.1 fun γ Z l h1 h2 no => ?_)).trans cov
  rintro ⟨p, p1, -, p2⟩
  obtain ⟨Z', z1, z2⟩ := (H.cells x m1 m2).2.2 γ l h2
  obtain rfl := Option.some.inj (h1.symm.trans z1)
  obtain ⟨a1, a2⟩ := hl γ l Z h2 h1
  refine no ⟨p, ⟨by rw [z2.axes.1]; exact p1.1, by rw [z2.axes.2]; exact p1.2⟩, ?_⟩
  rw [a1 y p (feas_full.2 ⟨hj.1, p1⟩), a2 p j (feas_full.2 ⟨p1, hj.2⟩)]; exact p2

end Shown

end RangeLIS.Curve.Quest
