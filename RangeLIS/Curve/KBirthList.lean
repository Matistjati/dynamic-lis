import RangeLIS.Curve.PCellStatements
import RangeLIS.Curve.PLayer
import RangeLIS.Curve.THLay

/-!
# D4, the birth of a high cell: the lists (values and costs)

**Paper:** `lem:high-step`.

| program of `PCellBirth.lean` | lemma |
|---|---|
| `rolesT`, "all roles" of the starting trees | `rolesT_spec`: `≲ h (1 + #roles)` |
| `routeT`, "first its bottom suffix and then, at each level, the whole later siblings" | `routeT_spec`: `#route + h (b + 4)` |
| `towerT`, "the height is at most `⌈log_F(1+#sources)⌉`" | `towerT_spec` |
| `sliceT`, the points of a role | `sliceT_spec`: the number of the points and two bisections |
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Tall

open Steps
open WaveLIS (Point Sorted)
open RangeLIS.Curve.Net (Role)
open RangeLIS.Curve.Pass (Nest roleOf startOf top west Field)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (first)
open DynLIS.CubeBlock.K5 (first_does)

/-! ### Roles and routes -/

theorem upT_spec (r : ℕ → Role) (k₀ : ℕ) : ∀ (k : ℕ) (R : List Role), (upT r k₀ k R).val = (List.range' k₀ k).map r ++ R ∧ (upT r k₀ k R).cost = k + 1
  | 0, R => ⟨rfl, rfl⟩
  | k + 1, R => by
    obtain ⟨h1, h2⟩ := upT_spec r k₀ k (r (k₀ + k) :: R)
    simp only [upT, val_bind, cost_bind, cost_tick, h1, h2]
    exact ⟨by rw [List.range'_1_concat, List.map_append, List.append_assoc]; rfl, by omega⟩

theorem eachUpT_spec {f : ℕ → List Role → Steps (List Role)} {g : ℕ → List Role} {c : ℕ → ℕ} : ∀ (k : ℕ) (R : List Role), (∀ j < k, ∀ R, (f j R).val = g j ++ R ∧ (f j R).cost ≤ c j) →
    (eachUpT f k R).val = (List.range k).flatMap g ++ R ∧ (eachUpT f k R).cost ≤ ∑ j ∈ Finset.range k, c j + k + 1
  | 0, R, _ => ⟨rfl, le_rfl⟩
  | k + 1, R, h => by
    obtain ⟨a1, a2⟩ := h k (Nat.lt_succ_self _) R
    obtain ⟨h1, h2⟩ := eachUpT_spec k (f k R).val fun j hj => h j (by omega)
    simp only [eachUpT, val_bind, cost_bind, cost_tick, h1]
    refine ⟨by rw [a1, List.range_succ, List.flatMap_append, List.append_assoc]; simp, ?_⟩
    rw [Finset.sum_range_succ]; omega

/-- **All roles**, in the order of `Nest.roles`. -/
theorem rolesT_spec : ∀ {h : ℕ} (N : Nest h) (R : List Role), (rolesT N R).val = N.roles ++ R ∧ (rolesT N R).cost ≤ (5 * h + 7) * N.roles.length + 5 * h + 1
  | h, .zero, R => ⟨rfl, by simp only [rolesT, cost_bind, cost_tick, cost_pure]; omega⟩
  | h + 1, .row w g cut a n₁ id kid, R => by
    obtain ⟨h1, h2⟩ := eachUpT_spec (f := fun k L => rolesT (kid k) L) (g := fun k => (kid k).roles) (c := fun k => (5 * h + 7) * (kid k).roles.length + (5 * h + 1)) (g + 1) R fun j _ L => ⟨(rolesT_spec (kid j) L).1, (rolesT_spec (kid j) L).2⟩
    obtain ⟨h3, h4⟩ := upT_spec (roleOf cut a n₁ id) 0 g (eachUpT (fun k L => rolesT (kid k) L) (g + 1) R).val
    refine ⟨?_, ?_⟩
    · have e : (rolesT (Nest.row w g cut a n₁ id kid) R).val = (upT (roleOf cut a n₁ id) 0 g (eachUpT (fun k L => rolesT (kid k) L) (g + 1) R).val).val := rfl
      rw [e, h3, h1, Nest.roles, ← List.range_eq_range', List.append_assoc]
    · simp only [rolesT, cost_bind, cost_tick, h4]
      rw [Nest.roles_length_row]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, smul_eq_mul] at h2
      generalize ∑ k ∈ Finset.range (g + 1), (kid k).roles.length = s at *
      nlinarith [Nat.zero_le (h * s), Nat.zero_le (h * g)]

theorem below_of_tight {F h : ℕ} {N : Nest h} (hN : N.Tight F) : N.Below F := by
  cases N with
  | zero => trivial
  | row w g cut a n₁ id kid => exact hN.2.2

/-- **The route of a name.** -/
theorem routeT_spec {W : Field} {F b : ℕ} (hF : F ≤ 2 ^ b) : ∀ {h : ℕ} (N : Nest h) {w y lo hi : ℤ}, N.Ok W w y lo hi → N.Below F → N.width < 2 ^ b → ∀ i, lo ≤ i → i ≤ hi → ∀ R : List Role,
    (routeT b i N R).val = N.route i ++ R ∧ (routeT b i N R).cost ≤ (N.route i).length + h * (b + 4) + 1
  | h, .zero, _, _, _, _, _, _, _, i, _, _, R => ⟨rfl, by simp only [routeT, cost_bind, cost_tick, cost_pure]; omega⟩
  | h + 1, .row w' g cut a n₁ id kid, w, y, lo, hi, ok, hB, hw, i, i1, i2, R => by
    obtain ⟨⟨-, -, e1, e2, -, -⟩, c, K⟩ := ok
    subst e1 e2
    obtain ⟨⟨l1, l2, l3⟩, l4⟩ := Pass.leastT_spec (cut := fun k => -a k) (c := -i) (g := g) (fun k hk => neg_le_neg (c k hk).2) b 0 g (Nat.zero_le g) le_rfl (by rw [Nat.sub_zero]; exact hw) (fun k hk => absurd hk (Nat.not_lt_zero _)) (Or.inl rfl)
    generalize hv : (Pass.leastT (fun k => -a k) (-i) b 0 g).val = v at l1 l2 l3
    have av : a v ≤ i := by
      rcases l3 with rfl | l3
      · exact i1
      · exact neg_le_neg_iff.1 l3
    have less : ∀ k < v, i < a k := fun k hk => neg_lt_neg_iff.1 (l2 k hk)
    have st : startOf g a i = v := Pass.startOf_eq l1 av less
    have tp : i ≤ top n₁ a v := by
      cases v with
      | zero => exact i2
      | succ v => have := less v (Nat.lt_succ_self _); show i ≤ a v - 1; omega
    obtain ⟨u1, u2⟩ := upT_spec (roleOf cut a n₁ id) v (g - v) R
    obtain ⟨r1, r2⟩ := routeT_spec hF (kid v) (K v l1) (below_of_tight (hB v l1)) (Nest.Tight.width_pow (hB v l1) hF) i av tp ((List.range' v (g - v)).map (roleOf cut a n₁ id) ++ R)
    rw [← u1] at r1 r2
    refine ⟨?_, ?_⟩
    · simp only [routeT, val_bind, hv, r1]
      rw [Nest.route, st, u1, List.append_assoc]
    · simp only [routeT, cost_bind, cost_tick, hv, u2]
      rw [Nest.route, st, List.length_append, List.length_map, List.length_range']
      have : (h + 1) * (b + 4) = h * (b + 4) + (b + 4) := by ring
      omega

/-! ### The height -/

theorem towerT_spec {F r : ℕ} : ∀ (f t : ℕ), r ≤ F ^ (t + f) → let v := (towerT F r f t (F ^ t)).val
    r ≤ F ^ v ∧ (v = t ∨ (t < v ∧ F ^ (v - 1) < r)) ∧ (towerT F r f t (F ^ t)).cost ≤ f + 1
  | 0, t, h => ⟨h, Or.inl rfl, le_rfl⟩
  | f + 1, t, h => by
    by_cases c : r ≤ F ^ t
    · have e : towerT F r (f + 1) t (F ^ t) = (do tick; return t) := by simp only [towerT, ite_eq_left c]
      rw [e]; exact ⟨c, Or.inl rfl, by simp⟩
    · have e : towerT F r (f + 1) t (F ^ t) = (do tick; towerT F r f (t + 1) (F ^ (t + 1))) := by simp only [towerT, ite_eq_right c, pow_succ, Nat.mul_comm]
      obtain ⟨a1, a2, a3⟩ := towerT_spec (F := F) (r := r) f (t + 1) (by rw [show t + 1 + f = t + (f + 1) by omega]; exact h)
      rw [e]
      simp only [val_bind, cost_bind, cost_tick]
      refine ⟨a1, Or.inr ?_, by omega⟩
      rcases a2 with a2 | a2
      · rw [a2, Nat.add_sub_cancel]; exact ⟨Nat.lt_succ_self _, not_le.1 c⟩
      · exact ⟨by omega, a2.2⟩

/-- With fewer than `F ^ e` names the height is at most `e`. -/
theorem tower_le {F r e v : ℕ} (hF : 2 ≤ F) (h : v = 0 ∨ (0 < v ∧ F ^ (v - 1) < r)) (hr : r ≤ F ^ e) : v ≤ e := by
  rcases h with h | ⟨h1, h2⟩
  · omega
  · have := (Nat.pow_lt_pow_iff_right (by omega : 1 < F)).1 (h2.trans_le hr)
    omega

/-! ### Points -/

theorem segT_spec (Z : List Point) : ∀ (k i : ℕ), i + k ≤ Z.length → (segT Z.toArray k i).val = (Z.drop i).take k ∧ (segT Z.toArray k i).cost = k + 1
  | 0, i, _ => ⟨by simp [segT], rfl⟩
  | k + 1, i, h => by
    obtain ⟨h1, h2⟩ := segT_spec Z k (i + 1) (by omega)
    simp only [segT, val_bind, val_pure, cost_bind, cost_tick, cost_pure, h1, h2]
    refine ⟨?_, by omega⟩
    rw [List.drop_eq_getElem_cons (by omega : i < Z.length), List.take_succ_cons]
    simp [Array.getD_eq_getD_getElem?, List.getElem?_eq_getElem (by omega : i < Z.length)]

/-- **The points of a role.** -/
theorem sliceT_spec {Z : List Point} (hZ : Z.Pairwise fun c c' => c.1 < c'.1) {n : ℕ} (hn : Z.length ≤ n) {x y : ℤ} (h : x ≤ y) :
    (sliceT Z.toArray x y).val = Z.filter (fun c => decide (x < c.1 ∧ c.1 ≤ y)) ∧ (sliceT Z.toArray x y).cost ≤ (Z.filter fun c => decide (x < c.1 ∧ c.1 ≤ y)).length + (2 * lg n + 3) := by
  let s : ℤ → ℤ := fun k => (Z.toArray.getD k.toNat (0, 0)).1
  have sz : Z.toArray.size = Z.length := List.size_toArray
  have size : ((Z.toArray.size : ℤ) - 1) - 0 ≤ (n : ℤ) := by omega
  have low : (0 : ℤ) ≤ (Z.toArray.size : ℤ) - 1 + 1 := by omega
  have get : ∀ (k : ℕ) (hk : k < Z.length), s k = (Z[k]).1 := fun k hk => by
    show (Z.toArray.getD (k : ℤ).toNat (0, 0)).1 = _
    simp [Array.getD_eq_getD_getElem?, List.getElem?_eq_getElem hk]
  have mono : ∀ i j : ℤ, 0 ≤ i → i ≤ j → j ≤ (Z.toArray.size : ℤ) - 1 → s i ≤ s j := fun i j h1 h2 h3 => by
    lift i to ℕ using h1
    lift j to ℕ using by omega
    rw [get i (by omega), get j (by omega)]
    rcases (Int.ofNat_le.1 h2).eq_or_lt with rfl | h2
    · exact le_rfl
    · exact (List.pairwise_iff_getElem.1 hZ i j (by omega) (by omega) h2).le
  have up := fun z : ℤ => first_does (p := fun k => (return decide (z < s k) : Steps Bool)) (κ := 0) (N := n) (G := fun k => z < s k) size low (fun i _ _ => ⟨by simp, le_rfl⟩) fun i j a b c d => d.trans_le (mono i j a b c)
  obtain ⟨⟨u1, u2, u3⟩, u4⟩ := up x
  obtain ⟨⟨v1, v2, v3⟩, v4⟩ := up y
  generalize hi : first 0 ((Z.toArray.size : ℤ) - 1) (fun k => (return decide (x < s k) : Steps Bool)) = I at *
  generalize hj : first 0 ((Z.toArray.size : ℤ) - 1) (fun k => (return decide (y < s k) : Steps Bool)) = J at *
  obtain ⟨i, ei⟩ : ∃ i : ℕ, I.val = i := ⟨_, (Int.toNat_of_nonneg u1).symm⟩
  obtain ⟨j, ej⟩ : ∃ j : ℕ, J.val = j := ⟨_, (Int.toNat_of_nonneg v1).symm⟩
  rw [ei] at u1 u2 u3
  rw [ej] at v1 v2 v3
  have ij : i ≤ j := by
    by_contra q
    have := (v3 j (by omega) (by omega)).1 le_rfl
    have := (u3 j (by omega) (by omega)).2 (h.trans_lt this)
    omega
  have eq : sliceT Z.toArray x y = (do let i ← I; let j ← J; segT Z.toArray (j - i).toNat i.toNat) := by rw [← hi, ← hj]; rfl
  obtain ⟨s1, s2⟩ := segT_spec Z (j - i) i (by omega)
  have tn : ((j : ℤ) - (i : ℤ)).toNat = j - i := by omega
  have val : (sliceT Z.toArray x y).val = (Z.drop i).take (j - i) := by
    rw [eq]; simp only [val_bind, ei, ej, Int.toNat_natCast, tn, s1]
  have len : ((Z.drop i).take (j - i)).length = j - i := by rw [List.length_take, List.length_drop]; omega
  have flt : (Z.drop i).take (j - i) = Z.filter (fun c => decide (x < c.1 ∧ c.1 ≤ y)) := by
    have e : Z = Z.take i ++ ((Z.drop i).take (j - i) ++ Z.drop j) := by
      rw [show Z.drop j = (Z.drop i).drop (j - i) by rw [List.drop_drop]; congr 1; omega, List.take_append_drop, List.take_append_drop]
    have n1 : (Z.take i).filter (fun c => decide (x < c.1 ∧ c.1 ≤ y)) = [] := List.filter_eq_nil_iff.2 fun c hc => by
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
      rw [List.length_take] at hk
      rw [List.getElem_take, decide_eq_true_eq, ← get k (by omega)]
      intro q
      have := (u3 k (by omega) (by omega)).2 q.1
      omega
    have n2 : (Z.drop j).filter (fun c => decide (x < c.1 ∧ c.1 ≤ y)) = [] := List.filter_eq_nil_iff.2 fun c hc => by
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
      rw [List.length_drop] at hk
      rw [List.getElem_drop, decide_eq_true_eq, ← get (j + k) (by omega)]
      intro q
      have := (v3 (j + k : ℕ) (by omega) (by omega)).1 (by omega)
      omega
    have n3 : ((Z.drop i).take (j - i)).filter (fun c => decide (x < c.1 ∧ c.1 ≤ y)) = (Z.drop i).take (j - i) := List.filter_eq_self.2 fun c hc => by
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
      rw [len] at hk
      rw [List.getElem_take, List.getElem_drop, decide_eq_true_eq, ← get (i + k) (by omega)]
      refine ⟨(u3 (i + k : ℕ) (by omega) (by omega)).1 (by omega), ?_⟩
      by_contra q
      have := (v3 (i + k : ℕ) (by omega) (by omega)).2 (not_le.1 q)
      omega
    conv_rhs => rw [e]
    rw [List.filter_append, List.filter_append, n1, n2, n3, List.nil_append, List.append_nil]
  refine ⟨val.trans flt, ?_⟩
  rw [← flt, len, eq]
  simp only [cost_bind, ei, ej, Int.toNat_natCast, tn, s2]
  omega

end RangeLIS.Curve.Ind.Tall
