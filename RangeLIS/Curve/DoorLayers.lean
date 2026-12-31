import RangeLIS.Curve.DoorDefs
import RangeLIS.Curve.ERightCell
import RangeLIS.Curve.SBis
import RangeLIS.Curve.TLegReads
import RangeLIS.Curve.TMild

/-!
# E1: one large high cell at one pair

**Paper:** `lem:query`, `lem:assignments`.

* `seats_spec`: the numbers of the layers.
* `marks_spec`: the program lists the eligible pivots in height order.
* `first_points`, `second_points`: the ordered lists on the two legs, for `≲ 1 + b + P_C`.
* `layered`: "Every sum is feasible by physical concatenation and a layer attaining the pair is present by B3."
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind

open Steps
open RangeLIS.BelowHalf.Meet (Mat)
open RangeLIS.PaperText.Below (bits)
open DynLIS.CubeOuter (lg)

variable {N : Num} {K : ℕ} {W : Truth} {I : Place} {M : Meaning} {Y : Depth} {T : TermKit} {D t : ℕ} {g : Gen} {C : Term} {γ : ℕ} {l : StandLayer} {x j : ℤ}

theorem seats_spec : ∀ (E : List StandLayer) (γ : ℕ), (seatsT γ E).val = List.range' γ E.length ∧ (seatsT γ E).cost = E.length + 1
  | [], _ => ⟨rfl, rfl⟩
  | _ :: E, γ => by
    obtain ⟨a, b⟩ := seats_spec E (γ + 1)
    simp only [seatsT, val_bind, val_pure, cost_bind, cost_tick, cost_pure, a, b, List.length_cons, List.range'_succ]
    exact ⟨trivial, by omega⟩

theorem seats_zero (E : List StandLayer) : (seatsT 0 E).val = List.range E.length := by rw [(seats_spec E 0).1, List.range_eq_range']

theorem whole_spec {α : Type} : ∀ (L : List α) (γ : ℕ), (wholeT L γ).val = L[γ]? ∧ (wholeT L γ).cost ≤ L.length + 1
  | [], γ => by simp [wholeT]
  | x :: L, 0 => by simp [wholeT]; omega
  | x :: L, γ + 1 => by
    obtain ⟨a, b⟩ := whole_spec L γ
    simp only [wholeT, val_bind, cost_bind, cost_tick, List.getElem?_cons_succ, List.length_cons]
    exact ⟨a, by omega⟩

theorem standAt_spec (T : TermKit) (C : Term) (γ : ℕ) : (standAtT T C γ).val = (T.stand C)[γ]? ∧ (standAtT T C γ).cost ≤ (T.stand C).length + 1 := whole_spec _ γ

/-! ### The eligible pivots -/

/-- The heights of the pivots increase. -/
theorem HighTerm.rises (H : HighTerm N K W I M Y T D g C) (hl : (T.stand C)[γ]? = some l) {p q : ℤ} (h1 : l.p₀ ≤ p) (h2 : p ≤ q) (h3 : q ≤ l.p₁) : Y.ht C l p ≤ Y.ht C l q := by
  obtain ⟨mk, -, -, ge⟩ := H.geo
  obtain ⟨-, m2, m3, -⟩ := ge γ l hl
  obtain ⟨k, rfl⟩ := Int.le.dest h2
  clear h2
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast at h3 ⊢
    refine (ih (by omega)).trans ?_
    have := m3 (p + k) (by omega) (by omega)
    rw [(m2 (p + k) (by omega) (by omega)).2.2.1, ← add_assoc, (m2 (p + k + 1) (by omega) (by omega)).2.2.1]
    exact this.le

/-- One look at a pivot. -/
theorem HighTerm.look (H : HighTerm N K W I M Y T D g C) (hl : (T.stand C)[γ]? = some l) {q : ℤ} (h1 : l.p₀ ≤ q) (h2 : q ≤ l.p₁) : (T.mark C γ q).val.2 = Y.ht C l q ∧ (T.mark C γ q).cost ≤ K := by
  obtain ⟨mk, -, -, ge⟩ := H.geo
  obtain ⟨a, b, c, -⟩ := (ge γ l hl).2.1 q h1 h2
  exact ⟨by rw [a, c], b⟩

/-- **The eligible pivots**, in order. -/
theorem marks_spec (H : HighTerm N K W I M Y T D g C) (hl : (T.stand C)[γ]? = some l) (x j : ℤ) : let r := marksT T C γ x j
    r.val.Pairwise (· < ·) ∧ (∀ p, p ∈ r.val ↔ (l.p₀ ≤ p ∧ p ≤ l.p₁) ∧ x ≤ Y.ht C l p ∧ Y.ht C l p ≤ j) ∧ r.val.length ≤ (l.p₁ + 1 - l.p₀).toNat ∧ r.cost ≤ (2 * lg W.n + 8) * (K + 1) + r.val.length := by
  obtain ⟨n1, n2⟩ := standAt_spec T C γ
  obtain ⟨H0, st⟩ := H.stand
  obtain ⟨⟨a0, -, a2⟩, -, -, a5⟩ := st.axes l (List.mem_of_getElem? hl)
  have len : (T.stand C).length ≤ K := H.few.1.1 ▸ H.few.1.2
  obtain ⟨m, hm⟩ : ∃ m, m = (l.p₁ + 1 - l.p₀).toNat := ⟨_, rfl⟩
  have m2 : m - 0 < 2 ^ (l.d + 1) := by
    have e : ((2 ^ l.d : ℕ) : ℤ) = 2 ^ l.d := by push_cast; rfl
    rw [← e] at a2
    have := Nat.two_pow_pos l.d
    rw [pow_succ]; omega
  have at' : ∀ i : ℕ, i < m → l.p₀ ≤ l.p₀ + i ∧ l.p₀ + i ≤ l.p₁ := fun i hi => by omega
  have f1 : ∀ i, i < m → (fromT T C γ l.p₀ x i).val = decide (x ≤ Y.ht C l (l.p₀ + i)) ∧ (fromT T C γ l.p₀ x i).cost ≤ K := fun i hi => by
    obtain ⟨b1, b2⟩ := H.look hl (at' i hi).1 (at' i hi).2
    simp only [fromT, val_bind, val_pure, cost_bind, cost_pure, b1, true_and]; omega
  have f2 : ∀ i, i < m → (aboveT T C γ l.p₀ j i).val = decide (j < Y.ht C l (l.p₀ + i)) ∧ (aboveT T C γ l.p₀ j i).cost ≤ K := fun i hi => by
    obtain ⟨b1, b2⟩ := H.look hl (at' i hi).1 (at' i hi).2
    simp only [aboveT, val_bind, val_pure, cost_bind, cost_pure, b1, true_and]; omega
  have up : ∀ i i' : ℕ, i ≤ i' → i' < m → Y.ht C l (l.p₀ + i) ≤ Y.ht C l (l.p₀ + i') := fun i i' h h' => H.rises hl (by omega) (by omega) (at' i' h').2
  obtain ⟨⟨-, u1⟩, u2, u3⟩ := bisT_spec (p := fromT T C γ l.p₀ x) (c := K) (m + 1) (l.d + 1) 0 m (by omega) m2 (Nat.zero_le _)
    (fun i i' _ h h' k => by rw [(f1 i (by omega)).1, decide_eq_true_eq] at k; rw [(f1 i' h').1, decide_eq_true_eq]; exact k.trans (up i i' h h')) fun i _ h => (f1 i h).2
  obtain ⟨⟨-, v1⟩, v2, v3⟩ := bisT_spec (p := aboveT T C γ l.p₀ j) (c := K) (m + 1) (l.d + 1) 0 m (by omega) m2 (Nat.zero_le _)
    (fun i i' _ h h' k => by rw [(f2 i (by omega)).1, decide_eq_true_eq] at k; rw [(f2 i' h').1, decide_eq_true_eq]; exact lt_of_lt_of_le k (up i i' h h')) fun i _ h => (f2 i h).2
  generalize ha : (bisT (fromT T C γ l.p₀ x) (m + 1) 0 m) = α at *
  generalize hb : (bisT (aboveT T C γ l.p₀ j) (m + 1) 0 m) = β at *
  obtain ⟨c1, c2, c3, c4⟩ := countT_spec (β.val - α.val) (l.p₀ + α.val)
  have ev : (marksT T C γ x j).val = (countT (β.val - α.val) (l.p₀ + α.val)).val := by
    simp only [marksT, val_bind, n1, hl, ← hm, ha, hb]
  have ec : (marksT T C γ x j).cost = (standAtT T C γ).cost + (α.cost + (β.cost + (countT (β.val - α.val) (l.p₀ + α.val)).cost)) := by
    simp only [marksT, val_bind, cost_bind, n1, hl, ← hm, ha, hb]
  simp only [ev, ec]
  refine ⟨c1, fun p => ?_, by omega, ?_⟩
  · rw [c2]
    constructor
    · rintro ⟨h1, h2⟩
      have hi : (p - l.p₀).toNat < m := by omega
      have ep : l.p₀ + ((p - l.p₀).toNat : ℤ) = p := by omega
      have k1 := (u2 (p - l.p₀).toNat (Nat.zero_le _) hi).2 (by omega)
      have k2 := mt (v2 (p - l.p₀).toNat (Nat.zero_le _) hi).1 (by omega)
      rw [(f1 _ hi).1, decide_eq_true_eq, ep] at k1
      rw [(f2 _ hi).1, decide_eq_true_eq, ep] at k2
      exact ⟨by omega, k1, not_lt.1 k2⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      have hi : (p - l.p₀).toNat < m := by omega
      have ep : l.p₀ + ((p - l.p₀).toNat : ℤ) = p := by omega
      have k1 := (u2 (p - l.p₀).toNat (Nat.zero_le _) hi).1 (by rw [(f1 _ hi).1, decide_eq_true_eq, ep]; exact h3)
      have k2 := mt (v2 (p - l.p₀).toNat (Nat.zero_le _) hi).2 (by rw [(f2 _ hi).1, decide_eq_true_eq, ep]; exact not_lt.2 h4)
      omega
  · have w : (l.d + 1 + 1) * (K + 1) ≤ (lg W.n + 3) * (K + 1) := Nat.mul_le_mul_right _ (by omega)
    have : (2 * lg W.n + 8) * (K + 1) = 2 * ((lg W.n + 3) * (K + 1)) + 2 * (K + 1) := by ring
    omega

/-! ### The two legs -/

/-- **The first legs** at ordered pairs of starts and pivots. -/
theorem first_points (H : HighTerm N K W I M Y T D g C) (hl : (T.stand C)[γ]? = some l) (ht : I.Serving W M.G g D t) {ok : ℤ → ℤ → Prop} (hk : ∀ x p, ok x p → (C.dom.r₁ ≤ x ∧ x ≤ C.dom.r₂) ∧ l.p₀ ≤ p ∧ p ≤ l.p₁) :
    Rates.Points (firstLegT T t C γ) (Y.A C l t) ok (3 * (K + 1)) (K * M.PC C) := fun L h1 h2 => by
  obtain ⟨n1, n2⟩ := standAt_spec T C γ
  obtain ⟨H0, st⟩ := H.stand
  have len : (T.stand C).length ≤ K := H.few.1.1 ▸ H.few.1.2
  obtain ⟨e0, lA, -⟩ := st.legs l (List.mem_of_getElem? hl)
  obtain ⟨a, b⟩ := lA.now_ t (e0 ▸ ht.1) ht.2 L (fun y hy => feas_full.2 (hk _ _ (h2 y hy))) h1
  simp only [firstLegT, val_bind, cost_bind, n1, hl]
  refine ⟨a, ?_⟩
  have : K * (L.length + 1 + (M.PC C + 1)) = K * (1 + L.length) + K + K * M.PC C := by ring
  have : 3 * (K + 1) * (1 + L.length) = 3 * (K * (1 + L.length)) + 3 * (1 + L.length) := by ring
  have : K ≤ K * (1 + L.length) := Nat.le_mul_of_pos_right _ (by omega)
  omega

/-- **The second legs** at ordered pairs of pivots and ends. -/
theorem second_points (H : HighTerm N K W I M Y T D g C) (hl : (T.stand C)[γ]? = some l) (ht : I.Serving W M.G g D t) {ok : ℤ → ℤ → Prop} (hk : ∀ p j, ok p j → (l.p₀ ≤ p ∧ p ≤ l.p₁) ∧ C.dom.c₁ ≤ j ∧ j ≤ C.dom.c₂) :
    Rates.Points (secondLegT T t C γ) (Y.C C l t) ok (3 * (K + 1)) (K * M.PC C) := fun L h1 h2 => by
  obtain ⟨n1, n2⟩ := standAt_spec T C γ
  obtain ⟨H0, st⟩ := H.stand
  have len : (T.stand C).length ≤ K := H.few.1.1 ▸ H.few.1.2
  obtain ⟨e0, -, lC⟩ := st.legs l (List.mem_of_getElem? hl)
  obtain ⟨a, b⟩ := lC.now_ t (e0 ▸ ht.1) ht.2 L (fun y hy => feas_full.2 (hk _ _ (h2 y hy))) h1
  simp only [secondLegT, val_bind, cost_bind, n1, hl]
  refine ⟨a, ?_⟩
  have : K * (L.length + 1 + (M.PC C + 1)) = K * (1 + L.length) + K + K * M.PC C := by ring
  have : 3 * (K + 1) * (1 + L.length) = 3 * (K * (1 + L.length)) + 3 * (1 + L.length) := by ring
  have : K ≤ K * (1 + L.length) := Nat.le_mul_of_pos_right _ (by omega)
  omega

/-! ### All layers -/

/-- The legs of the layer number `γ`. -/
def legA (Y : Depth) (T : TermKit) (C : Term) (t γ : ℕ) : Mat := (((T.stand C)[γ]?).map fun l => Y.A C l t).getD fun _ _ => 0
def legC (Y : Depth) (T : TermKit) (C : Term) (t γ : ℕ) : Mat := (((T.stand C)[γ]?).map fun l => Y.C C l t).getD fun _ _ => 0

theorem layer_of (h : γ ∈ List.range (T.stand C).length) : ∃ l, (T.stand C)[γ]? = some l := ⟨_, List.getElem?_eq_getElem (List.mem_range.1 h)⟩

/-- **The layers of a high cell at a pair**: no eligible pivot gives more than the raw score, and one gives it. -/
theorem layered (H : HighTerm N K W I M Y T D g C) (ht : I.Serving W M.G g D t) (hx : C.dom.Has x j) :
    Rates.Layered (List.range (T.stand C).length) (fun γ => (marksT T C γ x j).val) (legA Y T C t) (legC Y T C t) x j (I.score W t x j) := by
  obtain ⟨H0, st⟩ := H.stand
  refine ⟨fun γ hγ => ?_, fun γ hγ p hp => ?_, ?_⟩
  · obtain ⟨l, hl⟩ := layer_of hγ; exact (marks_spec H hl x j).1
  · obtain ⟨l, hl⟩ := layer_of hγ
    obtain ⟨⟨a, b⟩, -⟩ := ((marks_spec H hl x j).2.1 p).1 hp
    simp only [legA, legC, hl, Option.map_some, Option.getD_some]
    exact (st.offer l (List.mem_of_getElem? hl) t x j p ht.1 ht.2 hx a b).1
  · have cv := st.cover t x j ht.1 ht.2 hx
    by_contra no
    have all : ∀ i : Fin (T.stand C).length, ¬ ∃ p, (((T.stand C).get i).p₀ ≤ p ∧ p ≤ ((T.stand C).get i).p₁) ∧ (x ≤ Y.ht C ((T.stand C).get i) p ∧ Y.ht C ((T.stand C).get i) p ≤ j) ∧
        Y.A C ((T.stand C).get i) t x p + Y.C C ((T.stand C).get i) t p j = I.score W t x j := fun i ⟨p, h1, h2, h3⟩ => no (by
      have hl : (T.stand C)[(i : ℕ)]? = some ((T.stand C).get i) := List.getElem?_eq_getElem i.2
      refine ⟨i, List.mem_range.2 i.2, p, ((marks_spec H hl x j).2.1 p).2 ⟨h1, h2⟩, ?_⟩
      simp only [legA, legC, hl, Option.map_some, Option.getD_some]
      exact h3)
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv all), Nat.card_eq_fintype_card, Fintype.card_fin] at cv
    have h1 := st.some.1
    have h2 := st.sample
    have : 100 * (T.stand C).length ≤ bits W.n ^ 3 * (T.stand C).length := Nat.mul_le_mul_right _ h2
    omega

end RangeLIS.Curve.Ind
