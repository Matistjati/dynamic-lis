import RangeLIS.Curve.KSizeHighDefs
import RangeLIS.Curve.PCellPass

/-!
# The size of the stored numbers, high cells 3: what an adoption adds to the profiles

**Paper:** `sec:formal`, "The size of the numbers".

"Persistent range additions": one adoption adds for each name and each cut a list of runs.  If the weights of such a list have the sum at most `U`, an adoption with `r` names moves the bound for the entries of the stripes from `O` to `O + r U` (`moves_in`).
The changes at the last cut are in the places in use (`final_in`).
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Size.High

open Steps
open RangeLIS.Curve.Ind RangeLIS.Curve.Ind.Tall
open RangeLIS.BelowHalf.Store (Table)

variable {A : Maker} {F : Flank A} {B H O U : ℤ}

/-- The sum of the weights of a list of runs. -/
def wsum (L : List Piece) : ℤ := (L.map fun r => |r.2.2|).sum

theorem wsum_nonneg (L : List Piece) : 0 ≤ wsum L := List.sum_nonneg fun x hx => by
  obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx; exact abs_nonneg _

theorem wsum_le {w : ℤ} : ∀ {L : List Piece}, (∀ r ∈ L, |r.2.2| ≤ w) → wsum L ≤ L.length * w
  | [], _ => by simp [wsum]
  | x :: L, h => by
    have a := h x List.mem_cons_self
    have b := wsum_le fun r hr => h r (List.mem_cons_of_mem _ hr)
    simp only [wsum, List.map_cons, List.sum_cons, List.length_cons] at b ⊢
    push_cast; nlinarith

theorem addAll_in : ∀ (L : List Piece) {O : ℤ} {W : Stripe}, StripeIn H O W → StripeIn H (O + wsum L) (W.addAllT 1 L).val
  | [], O, W, h => by simpa [wsum, Stripe.addAllT] using h
  | r :: L, O, W, h => by
    have := addAll_in L (h.add r.1 r.2.1 (1 * r.2.2))
    simp only [Stripe.addAllT, val_bind]
    refine this.mono (le_of_eq ?_)
    simp [wsum]; ring

theorem adds_in {P : Array Stripe} (hP : ∀ X ∈ P.toList, StripeIn H O X) : ∀ (V : List (List Piece)) (k : ℕ), (∀ L ∈ V, wsum L ≤ U) → ∀ X ∈ (addsT P k V).val, StripeIn H (O + U) X
  | [], _, _, X, hX => absurd hX List.not_mem_nil
  | L :: V, k, hV, X, hX => by
    rcases e : P[k]? with _ | Y
    · simp only [addsT, val_bind, e, val_pure] at hX; exact absurd hX List.not_mem_nil
    · simp only [addsT, val_bind, e, val_pure] at hX
      rcases List.mem_cons.1 hX with rfl | hX
      · have : Y ∈ P.toList := by rw [← Array.getElem?_toList] at e; exact List.mem_of_getElem? e
        exact (addAll_in L (hP Y this)).mono (by have := hV L List.mem_cons_self; omega)
      · exact adds_in hP V (k + 1) (fun L h => hV L (List.mem_cons_of_mem _ h)) X hX

theorem profIn.mono {O' : ℤ} {T : Table (Array Stripe)} (h : profIn B H O T) (hO : O ≤ O') : profIn B H O' T := h.imp fun _ k X hX => (k X hX).mono hO

/-- **All names of a leg**, from the date `π` to `D`. -/
theorem moves_in {b π D : ℕ} (hU : 0 ≤ U) : ∀ (I : List ℤ) {O : ℤ} (T : Table (Array Stripe)), (∀ i ∈ I, ∀ L ∈ (F.passT b π D i).val, wsum L ≤ U) → profIn B H O T →
    profIn B H (O + I.length * U) (F.movesT b π D I T).val.1 ∧ (F.movesT b π D I T).val.2 = I.map fun i => (i, (F.passT b π D i).val)
  | [], O, T, _, h => ⟨by simpa [Flank.movesT] using h, rfl⟩
  | i :: I, O, T, hI, h => by
    have h0 : ∀ X ∈ ((T.get i).val.getD #[]).toList, StripeIn H O X := by
      rcases e : (T.get i).val with _ | P
      · intro X hX; simp at hX
      · exact h.get e
    have a := adds_in h0 (F.passT b π D i).val 0 (hI i List.mem_cons_self)
    obtain ⟨b1, b2⟩ := moves_in hU I ((T.put i (addsT ((T.get i).val.getD #[]) 0 (F.passT b π D i).val).val.toArray).val) (fun j hj => hI j (List.mem_cons_of_mem _ hj))
      ((h.mono (show O ≤ O + U by omega)).put i (x := (addsT ((T.get i).val.getD #[]) 0 (F.passT b π D i).val).val.toArray) (by simpa using a))
    simp only [Flank.movesT, val_bind, val_pure, val_toArrayL, List.length_cons, List.map_cons]
    refine ⟨b1.mono (le_of_eq (by push_cast; ring)), by rw [b2]⟩

/-! ### The changes at the last cut -/

theorem end_mem : ∀ (V : List (List Piece)) (P : List Piece), (endT P V).val = P ∨ (endT P V).val ∈ V
  | [], _ => .inl rfl
  | Q :: V, P => by
    simp only [endT, val_bind]
    rcases end_mem V Q with h | h
    · exact .inr (by rw [h]; exact List.mem_cons_self)
    · exact .inr (List.mem_cons_of_mem _ h)

theorem used_in {c₀ c₁ : ℤ} (hc : c₀ ≤ c₁) (P : List Piece) : (∀ q ∈ (usedT c₀ c₁ P).val, (c₀ ≤ q.1 ∧ q.1 ≤ c₁) ∧ (c₀ ≤ q.2.1 ∧ q.2.1 ≤ c₁) ∧ ∃ p ∈ P, q.2.2 = p.2.2) ∧ (usedT c₀ c₁ P).val.length ≤ P.length := by
  have e : (usedT c₀ c₁ P).val = (P.filter fun p : Piece => decide (p.2.2 ≠ 0 ∧ p.1 ≤ c₁ ∧ c₀ ≤ p.2.1)).map fun p : Piece => (max p.1 c₀, min p.2.1 c₁, p.2.2) := by
    simp only [usedT, val_bind, val_mapL, val_filterL]
  rw [e]
  refine ⟨fun q hq => ?_, by rw [List.length_map]; exact List.length_filter_le _ _⟩
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
  obtain ⟨p1, p2⟩ := List.mem_filter.1 hp
  have := of_decide_eq_true p2
  exact ⟨by dsimp only; omega, by dsimp only; omega, p, p1, rfl⟩

/-- **The changes of the last version.** -/
theorem final_in {f : ℤ → Piece → Shift} (hc : F.c₀ ≤ F.c₁) {w : ℤ} {ℓ : ℕ} : ∀ X : List (ℤ × List (List Piece)), (∀ x ∈ X, ∀ L ∈ x.2, L.length ≤ ℓ ∧ ∀ r ∈ L, |r.2.2| ≤ w) →
    (∀ v ∈ (F.finalT f X).val, ∃ x ∈ X, ∃ q : Piece, v = f x.1 q ∧ (F.c₀ ≤ q.1 ∧ q.1 ≤ F.c₁) ∧ (F.c₀ ≤ q.2.1 ∧ q.2.1 ≤ F.c₁) ∧ |q.2.2| ≤ w) ∧ (F.finalT f X).val.length ≤ X.length * ℓ
  | [], _ => ⟨fun v h => absurd h List.not_mem_nil, by simp [Flank.finalT]⟩
  | x :: X, h => by
    obtain ⟨a1, a2⟩ := final_in (f := f) hc X fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hx := h x List.mem_cons_self
    obtain ⟨u1, u2⟩ := used_in hc (endT [] x.2).val
    have last : (endT [] x.2).val.length ≤ ℓ ∧ ∀ r ∈ (endT [] x.2).val, |r.2.2| ≤ w := by
      rcases end_mem x.2 [] with e | e
      · rw [e]; exact ⟨Nat.zero_le _, fun r hr => absurd hr List.not_mem_nil⟩
      · exact hx _ e
    simp only [Flank.finalT, val_bind, val_mapL, val_appendL]
    refine ⟨fun v hv => ?_, by rw [List.length_append, List.length_map, List.length_cons, Nat.add_mul, Nat.one_mul]; omega⟩
    rcases List.mem_append.1 hv with hv | hv
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hv
      obtain ⟨q1, q2, p, q3, q4⟩ := u1 q hq
      exact ⟨x, List.mem_cons_self, q, rfl, q1, q2, by rw [q4]; exact last.2 p q3⟩
    · obtain ⟨y, hy, r⟩ := a1 v hv
      exact ⟨y, List.mem_cons_of_mem _ hy, r⟩

end RangeLIS.Curve.Size.High
