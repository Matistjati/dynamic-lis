import RangeLIS.Curve.RWitness
import RangeLIS.Curve.RTurned

/-!
# R4, renewing the witness: one depth

**Paper:** `lem:renew`.

"Bisect the rows. Test the left side for constancy by screening the rectangle between the two old witnesses at the row endpoints. … On the changed intervals bisect only while the endpoint projections differ. R3 on the transpose gives both ends of each new minimum interval at the requested rows in one ordered batch per depth, including repeated endpoints. Monotonicity and the
distinct-value bound give `≲ 1 + k` continuing and initial intervals per depth."

An interval of rows is split only if its box is flagged (at most `φ'` in all), or if both ends have a new witness and the two are different (at most as often as there are distinct new witnesses, `4 K`).  `u`: the old witness, `v`: the new one.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat Rising Top Wins Sits SitEnds Up clamp)

variable {u v : ℤ → ℤ}

/-- **What the pieces of `a … b` say**: on a piece the new witness is its value; a row in no piece keeps its witness. -/
def Covers (u v : ℤ → ℤ) (I : ℤ × ℤ) (L : List Piece) : Prop :=
  (∀ r ∈ L, ∀ i, r.1 ≤ i → i ≤ r.2.1 → v i = r.2.2) ∧ ∀ i, I.1 ≤ i → i ≤ I.2 → (∃ r ∈ L, r.1 ≤ i ∧ i ≤ r.2.1) ∨ v i = u i

/-- The ends of the interval and the witnesses there. -/
structure WitIs (u v : ℤ → ℤ) (I : ℤ × ℤ) (h : Wits) : Prop where
  ea : h.a = I.1
  eb : h.b = I.2
  o₁ : h.o₁ = u I.1
  o₂ : h.o₂ = u I.2
  n₁ : h.n₁ = v I.1
  n₂ : h.n₂ = v I.2

/-- Both ends of all intervals. -/
def endsOf : List (ℤ × ℤ) → List ℤ
  | [] => []
  | I :: L => I.1 :: I.2 :: endsOf L

theorem endsT_spec : ∀ L : List (ℤ × ℤ), (endsT L).val = endsOf L ∧ (endsT L).cost = L.length + 1
  | [] => ⟨rfl, rfl⟩
  | I :: L => by
    obtain ⟨a, b⟩ := endsT_spec L
    simp only [endsT, val_bind, val_pure, cost_bind, cost_tick, cost_pure, a, b, endsOf, List.length_cons, true_and]; omega

theorem endsOf_length : ∀ L : List (ℤ × ℤ), (endsOf L).length = 2 * L.length
  | [] => rfl
  | I :: L => by simp only [endsOf, List.length_cons, endsOf_length L]; omega

theorem mem_ends {x : ℤ} : ∀ {L : List (ℤ × ℤ)}, x ∈ endsOf L → ∃ I ∈ L, x = I.1 ∨ x = I.2
  | [], h => by simp [endsOf] at h
  | I :: L, h => by
    simp only [endsOf, List.mem_cons] at h
    rcases h with h | h | h
    · exact ⟨I, List.mem_cons_self, Or.inl h⟩
    · exact ⟨I, List.mem_cons_self, Or.inr h⟩
    · obtain ⟨J, h1, h2⟩ := mem_ends h
      exact ⟨J, List.mem_cons_of_mem _ h1, h2⟩

theorem ends_sorted : ∀ {L : List (ℤ × ℤ)}, L.Pairwise (fun I J => I.2 < J.1) → (∀ I ∈ L, I.1 ≤ I.2) → (endsOf L).Pairwise (· ≤ ·)
  | [], _, _ => List.Pairwise.nil
  | I :: L, h, h' => by
    rw [List.pairwise_cons] at h
    have h0 := h' I List.mem_cons_self
    have low : ∀ x ∈ endsOf L, I.2 ≤ x := fun x hx => by
      obtain ⟨J, h1, h2⟩ := mem_ends hx
      have := h.1 J h1
      have := h' J (List.mem_cons_of_mem _ h1)
      rcases h2 with rfl | rfl <;> omega
    refine List.pairwise_cons.2 ⟨fun x hx => ?_, List.pairwise_cons.2 ⟨low, ends_sorted h.2 fun J hJ => h' J (List.mem_cons_of_mem _ hJ)⟩⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h0
    · exact h0.trans (low x hx)

theorem witsT_spec {x y : ℤ → ℤ} : ∀ (L : List (ℤ × ℤ)) (V W : List (ℤ × ℤ)), List.Forall₂ (fun p a => a.2 = x p) (endsOf L) V → List.Forall₂ (fun p a => a.2 = y p - 1) (endsOf L) W →
    List.Forall₂ (WitIs u fun p => clamp (u p) (x p) (y p)) L (witsT L ((endsOf L).map u) V W).val ∧ (witsT L ((endsOf L).map u) V W).cost = L.length + 1
  | [], _, _, _, _ => by simp [witsT, endsOf]
  | I :: L, _ :: _ :: V, _ :: _ :: W, .cons h1 (.cons h2 h3), .cons h4 (.cons h5 h6) => by
    obtain ⟨a, b⟩ := witsT_spec L V W h3 h6
    simp only [endsOf, List.map_cons, witsT, val_bind, val_pure, cost_bind, cost_tick, cost_pure, b, List.length_cons]
    exact ⟨.cons ⟨rfl, rfl, rfl, rfl, by simp only [clampI, clamp, h1, h4], by simp only [clampI, clamp, h2, h5]⟩ a, by omega⟩

/-! ### The decision -/

/-- What an interval becomes. -/
def witTurn (h : Wits) (t : Option ℤ) : Turn (ℤ × ℤ) (List Piece) Unit :=
  if t = some 0 then .done [] else if h.n₁ = h.n₂ then .done [(h.a, h.b, h.n₁)] else .split (h.a, (h.a + h.b) / 2) ((h.a + h.b) / 2 + 1, h.b) ()

/-- Both ends have a new witness, and the two are different. -/
def Cross (u v : ℤ → ℤ) (I : ℤ × ℤ) : Prop := v I.1 ≠ u I.1 ∧ v I.2 ≠ u I.2 ∧ v I.1 ≠ v I.2

open Classical in
theorem witTurnT_spec {C : Wits → Option ℤ → Prop} : ∀ (L : List (ℤ × ℤ)) (H : List Wits) (T : List (Option ℤ)), List.Forall₂ (WitIs u v) L H → List.Forall₂ C H T →
    (∀ I ∈ L, ∀ h c, WitIs u v I h → C h (some c) → c ≠ 0 → v I.1 ≠ u I.1 ∧ v I.2 ≠ u I.2) → let r := witTurnT H T
      List.Forall₂ (fun I r => ∃ h t, WitIs u v I h ∧ C h t ∧ r = witTurn h t) L r.val ∧ r.cost = L.length + 1 ∧ own r.val ≤ L.length ∧
        r.val.countP Turn.isSplit ≤ T.countP Option.isNone + L.countP fun I => decide (Cross u v I)
  | [], [], [], _, _, _ => by simp [witTurnT, own]
  | I :: L, h :: H, t :: T, .cons h1 h2, .cons h3 h4, key => by
    obtain ⟨a1, a2, a3, a4⟩ := witTurnT_spec L H T h2 h4 fun J hJ => key J (List.mem_cons_of_mem _ hJ)
    have e : witTurnT (h :: H) (t :: T) = (do tick; let R ← witTurnT H T; return witTurn h t :: R) := by
      simp only [witTurnT, witTurn]; congr 1; funext _; congr 1; funext R; split_ifs <;> rfl
    rw [e]
    simp only [val_bind, cost_bind, cost_tick, val_pure, cost_pure, List.length_cons]
    refine ⟨.cons ⟨h, t, h1, h3, rfl⟩ a1, by omega, ?_, ?_⟩
    · simp only [own, List.map_cons, List.sum_cons] at a3 ⊢
      unfold witTurn
      split_ifs
      · simp only [List.length_nil]; omega
      · simp only [List.length_cons, List.length_nil]; omega
      · simp only; omega
    · simp only [List.countP_cons]
      by_cases c1 : t = some 0
      · have e : witTurn h t = .done [] := ite_eq_left c1
        rw [e]; simp only [Turn.isSplit, Bool.false_eq_true, ↓reduceIte]; omega
      by_cases c2 : h.n₁ = h.n₂
      · have e : witTurn h t = .done [(h.a, h.b, h.n₁)] := by unfold witTurn; rw [ite_eq_right c1, ite_eq_left c2]
        rw [e]; simp only [Turn.isSplit, Bool.false_eq_true, ↓reduceIte]; omega
      have e : witTurn h t = .split (h.a, (h.a + h.b) / 2) ((h.a + h.b) / 2 + 1, h.b) () := by unfold witTurn; rw [ite_eq_right c1, ite_eq_right c2]
      rw [e]
      cases t with
      | none => simp only [Turn.isSplit, Option.isNone_none, ↓reduceIte]; omega
      | some c =>
        have m := key I List.mem_cons_self h c h1 h3 fun h => c1 (by rw [h])
        have : Cross u v I := ⟨m.1, m.2, by rw [← h1.n₁, ← h1.n₂]; exact c2⟩
        simp only [Turn.isSplit, this, decide_true, ↓reduceIte]; omega

open Classical in
/-- Ordered intervals with different new witnesses at the ends take up different values. -/
theorem cross_card {lo hi : ℤ} (hv : ∀ p q, lo ≤ p → p ≤ q → q ≤ hi → v p ≤ v q) {L : List (ℤ × ℤ)} (ho : L.Pairwise fun I J => I.2 < J.1) (hin : ∀ I ∈ L, lo ≤ I.1 ∧ I.1 ≤ I.2 ∧ I.2 ≤ hi) :
    L.countP (fun I => decide (Cross u v I)) ≤ (((Finset.Icc lo hi).filter fun p => v p ≠ u p).image v).card := by
  have lt : ((L.filter fun I => decide (Cross u v I)).map fun I => v I.1).Pairwise (· < ·) := by
    refine List.pairwise_map.2 ((ho.sublist List.filter_sublist).imp_of_mem fun {I J} hI hJ h => ?_)
    obtain ⟨i1, i2⟩ := List.mem_filter.1 hI
    obtain ⟨j1, -⟩ := List.mem_filter.1 hJ
    have c := (of_decide_eq_true i2).2.2
    have a1 := hin I i1
    have a2 := hin J j1
    have a3 := hv I.1 I.2 a1.1 a1.2.1 a1.2.2
    have a4 := hv I.2 J.1 (by omega) h.le (by omega)
    omega
  have nd : ((L.filter fun I => decide (Cross u v I)).map fun I => v I.1).Nodup := lt.imp fun h => h.ne
  rw [List.countP_eq_length_filter, ← List.length_map (f := fun I : ℤ × ℤ => v I.1), ← List.toFinset_card_of_nodup nd]
  refine Finset.card_le_card fun z hz => ?_
  obtain ⟨I, h1, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hz)
  obtain ⟨i1, i2⟩ := List.mem_filter.1 h1
  have a1 := hin I i1
  exact Finset.mem_image.2 ⟨I.1, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨a1.1, by omega⟩, (of_decide_eq_true i2).1⟩, rfl⟩

end RangeLIS.Curve
