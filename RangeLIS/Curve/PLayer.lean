import RangeLIS.Curve.PPlant

/-!
# The starting trees and the layer — `layerGood`

**Paper:** `lem:sources`.

**Work.**  A node with `j ≥ 2` children costs `≲ κ j`, and there are at most `2 r - 1` nodes for `r` sources; the height does not occur.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Pass

open RangeLIS.PaperText.Below
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (Cheap)
open Steps

variable {W : Field} {F : ℕ} {o : ℤ}

/-! ### The induction -/

theorem marked_zero {h : ℕ} {lo hi : ℤ} : Marked o lo hi (Nest.zero : Nest h) := ⟨List.nodup_nil, fun x hx => absurd hx List.not_mem_nil⟩

/-- What the program gives for the sources `lo … hi` in the slots `w … y`. -/
structure Planted (W : Field) (F κ : ℕ) (o w y lo hi : ℤ) {h : ℕ} (r : Steps (Nest h)) : Prop where
  ok : r.val.Ok W w y lo hi
  tight : r.val.Tight F
  marks : Marked o lo hi r.val
  work : lo ≤ hi → (r.cost : ℤ) ≤ 13 * (κ + 1) * (2 * (hi - lo + 1) - 1)
  free : hi < lo → r.cost = 1

theorem Planted.cost_le {κ h : ℕ} {w y lo hi : ℤ} {r : Steps (Nest h)} (H : Planted W F κ o w y lo hi r) (hl : lo ≤ hi + 1) : (r.cost : ℤ) ≤ 26 * (κ + 1) * (hi - lo + 1) + 1 := by
  rcases lt_or_ge hi lo with q | q
  · rw [H.free q, show hi - lo + 1 = 0 by omega]; simp
  · have := H.work q
    nlinarith

variable {slot : ℤ → Steps ℤ} {κ : ℕ}

theorem plant_one {w y lo : ℤ} (hF : 2 ≤ F) (ho : o ≤ lo) (hs : (slot lo).val = (W.p lo).1 ∧ (slot lo).cost ≤ κ) (hw : w ≤ (W.p lo).1 ∧ (W.p lo).1 ≤ y) (m : ℕ) : Planted W F κ o w y lo lo (plantT slot F o (m + 1) w y lo lo) := by
  have e : plantT slot F o (m + 1) w y lo lo = (do
      tick
      let s ← slot lo
      if s = y then return .zero else return .row w 1 (fun k => if k = 0 then s else y) (fun _ => lo) lo (fun _ => (2 * (lo - o)).toNat) fun _ => .zero) := by
    rw [plantT]; simp only [ite_eq_right (lt_irrefl lo), ite_true]
  have id : (((2 * (lo - o)).toNat : ℕ) : ℤ) = 2 * (lo - o) := Int.toNat_of_nonneg (by omega)
  by_cases c : (W.p lo).1 = y
  · have ev : (plantT slot F o (m + 1) w y lo lo).val = .zero := by rw [e]; simp only [val_bind, hs.1, ite_eq_left c, val_pure]
    have ec : (plantT slot F o (m + 1) w y lo lo).cost = 1 + (slot lo).cost := by rw [e]; simp only [cost_bind, val_bind, hs.1, ite_eq_left c, cost_pure, cost_tick]; omega
    refine ⟨?_, ?_, ?_, fun _ => ?_, fun q => absurd q (lt_irrefl _)⟩
    · rw [ev]; exact ⟨hw.1.trans hw.2, le_rfl, fun _ => c⟩
    · rw [ev]; trivial
    · rw [ev]; exact marked_zero
    · rw [ec]; push_cast; have := hs.2; zify at this; linarith
  · have ev : (plantT slot F o (m + 1) w y lo lo).val = .row w 1 (fun k => if k = 0 then (W.p lo).1 else y) (fun _ => lo) lo (fun _ => (2 * (lo - o)).toNat) fun _ => .zero := by rw [e]; simp only [val_bind, hs.1, ite_eq_right c, val_pure]
    have ec : (plantT slot F o (m + 1) w y lo lo).cost = 1 + (slot lo).cost := by rw [e]; simp only [cost_bind, val_bind, hs.1, ite_eq_right c, cost_pure, cost_tick]; omega
    refine ⟨?_, ?_, ?_, fun _ => ?_, fun q => absurd q (lt_irrefl _)⟩
    · rw [ev]
      refine ⟨⟨rfl, rfl, rfl, rfl, le_rfl, (lt_add_one lo).le⟩, fun k hk => ?_, fun k hk => ?_⟩
      · obtain rfl : k = 0 := by omega
        exact ⟨lt_of_le_of_ne hw.2 c, le_rfl⟩
      · rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
        · exact ⟨hw.1, le_rfl, fun _ => rfl⟩
        · exact ⟨hw.2, (sub_one_lt lo).le, fun q => absurd q (sub_one_lt lo).ne'⟩
    · rw [ev]; exact ⟨hF, Or.inl ⟨rfl, le_rfl, fun _ _ => trivial⟩, fun _ _ => trivial⟩
    · rw [ev]
      have er : (Nest.row w 1 (fun k => if k = 0 then (W.p lo).1 else y) (fun _ => lo) lo (fun _ => (2 * (lo - o)).toNat) fun _ => (.zero : Nest m)).roles = [roleOf (fun k => if k = 0 then (W.p lo).1 else y) (fun _ => lo) lo (fun _ => (2 * (lo - o)).toNat) 0] := rfl
      refine ⟨by rw [er]; exact List.nodup_singleton _, fun x hx => ?_⟩
      rw [er, List.mem_singleton] at hx
      subst hx
      exact ⟨id.ge, id.le⟩
    · rw [ec]; push_cast; have := hs.2; zify at this; linarith

/-- The names of the chunks. -/
def chunkA (lo hi : ℤ) (c k : ℕ) : ℤ := max lo (hi - c * (k + 1) + 1)

theorem chunk_node {w y lo hi : ℤ} {c j : ℕ} {cut : ℕ → ℤ} (hW : W.Good lo hi) (hs : ∀ i, lo ≤ i → i ≤ hi → w ≤ (W.p i).1 ∧ (W.p i).1 ≤ y) (hc : 1 ≤ c) (hj : 2 ≤ j) (h1 : (c : ℤ) * ((j - 1 : ℕ) : ℤ) < hi - lo + 1) (h2 : hi - lo + 1 ≤ (c : ℤ) * j)
    (hk : ∀ k < j - 1, cut k = (W.p (chunkA lo hi c k)).1) (hy : cut (j - 1) = y) : Node W w y lo hi (j - 1) cut (chunkA lo hi c) ∧ ∀ k ≤ j - 1, top hi (chunkA lo hi c) k - chunkA lo hi c k + 1 ≤ c := by
  obtain ⟨g, rfl⟩ : ∃ g, j = g + 1 := ⟨j - 1, by omega⟩
  rw [Nat.add_sub_cancel] at *
  have inner : ∀ k < g, chunkA lo hi c k = hi - c * (k + 1) + 1 ∧ lo < chunkA lo hi c k := fun k hk => by
    have : (c : ℤ) * (k + 1) ≤ c * g := by
      have : (k : ℤ) + 1 ≤ g := by exact_mod_cast hk
      exact mul_le_mul_of_nonneg_left this (by positivity)
    unfold chunkA; omega
  have last : chunkA lo hi c g = lo := by unfold chunkA; push_cast at h2; omega
  have step : ∀ k : ℕ, (c : ℤ) * ((k + 1 : ℕ) + 1) = c * (k + 1) + c := fun k => by push_cast; ring
  refine ⟨⟨hW, hs, fun k hk => ?_, ?_, last, hk, hy⟩, fun k hk => ?_⟩
  · obtain ⟨e1, e2⟩ := inner k hk
    rcases Nat.lt_or_ge (k + 1) g with q | q
    · rw [e1, (inner _ q).1, step]; omega
    · obtain rfl : g = k + 1 := by omega
      rw [last]; exact e2
  · have := (inner 0 (by omega)).1; rw [this]; push_cast; omega
  · cases k with
    | zero => show hi - _ + 1 ≤ _; unfold chunkA; push_cast; omega
    | succ k => show chunkA lo hi c k - 1 - _ + 1 ≤ _; rw [(inner k (by omega)).1]; unfold chunkA; rw [step]; omega

theorem plant_spec (hF : 2 ≤ F) : ∀ (t : ℕ) {w y lo hi : ℤ}, o ≤ lo → W.Good lo hi → w ≤ y → (∀ i, lo ≤ i → i ≤ hi → w ≤ (W.p i).1 ∧ (W.p i).1 ≤ y) → (∀ i, lo ≤ i → i ≤ hi → (slot i).val = (W.p i).1 ∧ (slot i).cost ≤ κ) → hi - lo + 1 ≤ F ^ t →
    Planted W F κ o w y lo hi (plantT slot F o (t + 1) w y lo hi) := by
  intro t
  induction t with
  | zero =>
    intro w y lo hi ho hW hw hs hq hr
    rw [pow_zero] at hr
    rcases lt_or_ge hi lo with q | q
    · have e : plantT slot F o (0 + 1) w y lo hi = (do tick; return .zero) := by rw [plantT]; simp only [ite_eq_left q]
      rw [e]; exact ⟨⟨hw, q.le, fun h => by omega⟩, trivial, marked_zero, fun h => by omega, fun _ => rfl⟩
    · obtain rfl : lo = hi := by omega
      exact plant_one hF ho (hq lo le_rfl le_rfl) (hs lo le_rfl le_rfl) 0
  | succ t ih =>
    intro w y lo hi ho hW hw hs hq hr
    rcases lt_trichotomy hi lo with q | q | q
    · have e : plantT slot F o (t + 1 + 1) w y lo hi = (do tick; return .zero) := by rw [plantT]; simp only [ite_eq_left q]
      rw [e]; exact ⟨⟨hw, q.le, fun h => by omega⟩, trivial, marked_zero, fun h => by omega, fun _ => rfl⟩
    · obtain rfl := q
      exact plant_one hF ho (hq _ le_rfl le_rfl) (hs _ le_rfl le_rfl) (t + 1)
    · obtain ⟨r, hr'⟩ : ∃ r : ℕ, r = (hi - lo + 1).toNat := ⟨_, rfl⟩
      obtain ⟨c, hc⟩ : ∃ c : ℕ, c = (r + F - 1) / F := ⟨_, rfl⟩
      obtain ⟨j, hj⟩ : ∃ j : ℕ, j = (r + c - 1) / c := ⟨_, rfl⟩
      have rr : (r : ℤ) = hi - lo + 1 := by rw [hr']; exact Int.toNat_of_nonneg (by omega)
      obtain ⟨⟨c1, c2⟩, ⟨j1, j2⟩, b1, b2⟩ := chunk hF (by omega) (by zify; rw [rr]; exact hr) hc hj
      zify at b1 b2 c2
      rw [rr] at b1 b2
      have b1' : (c : ℤ) * ((j - 1 : ℕ) : ℤ) < hi - lo + 1 := by
        have e : ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 := by omega
        first | exact b1 | (rw [e]; exact b1)
      set S := traverseL (fun k => if k + 1 = j then (return y : Steps ℤ) else slot (chunkA lo hi c k)) (List.range j) with hS
      obtain ⟨t1, -, t2⟩ := tableT_spec y (fun k => (if k + 1 = j then (return y : Steps ℤ) else slot (chunkA lo hi c k)).val) j
      have Sv : S.val = (List.range j).map fun k => (if k + 1 = j then (return y : Steps ℤ) else slot (chunkA lo hi c k)).val := val_traverseL _ _
      rw [← Sv] at t1 t2
      set cut := (tableT y S.val).val with hcut
      have lo_le : ∀ k, lo ≤ chunkA lo hi c k := fun k => le_max_left _ _
      have le_hi : ∀ k, chunkA lo hi c k ≤ hi := fun k => by
        have h1 : (0 : ℤ) ≤ c * k := by positivity
        have h2 : (c : ℤ) * (k + 1) = c * k + c := by ring
        exact max_le q.le (by omega)
      obtain ⟨N, small⟩ := chunk_node (cut := cut) hW hs c1 j1 b1' b2 (fun k hk => by
        rw [t1 k (by omega), ite_eq_right (by omega : ¬ k + 1 = j)]; exact (hq _ (lo_le k) (le_hi k)).1) (by rw [t1 (j - 1) (by omega), ite_eq_left (by omega : j - 1 + 1 = j)]; rfl)
      set kidS : ℕ → Steps (Nest (t + 1)) := fun k => plantT slot F o (t + 1) (west w cut k) (cut k) (chunkA lo hi c k) (top hi (chunkA lo hi c) k) with hkid
      obtain ⟨t3, -, t4⟩ := tableT_spec (Nest.zero : Nest (t + 1)) (fun k => (kidS k).val) j
      set K := traverseL kidS (List.range j) with hK
      have Kv : K.val = (List.range j).map fun k => (kidS k).val := val_traverseL _ _
      rw [← Kv] at t3 t4
      set kid := (tableT .zero K.val).val with hkid'
      have kids : ∀ k ≤ j - 1, Planted W F κ o (west w cut k) (cut k) (chunkA lo hi c k) (top hi (chunkA lo hi c) k) (kidS k) := fun k hk => by
        have b := N.range hk
        have b' := N.some hk
        exact ih (ho.trans b.1) (hW.sub b.1 b'.2) (N.west_le hk) (N.kids hk) (fun i h1 h2 => hq i (b.1.trans h1) (h2.trans b'.2)) ((small k hk).trans c2)
      have ev : (plantT slot F o (t + 1 + 1) w y lo hi).val = .row w (j - 1) cut (chunkA lo hi c) hi (fun k => (2 * (chunkA lo hi c k - o) - 1).toNat) kid := by
        rw [plantT]; simp only [ite_eq_right (not_lt.2 q.le), ite_eq_right q.ne, ← hr', ← hc, ← hj]; rfl
      have ec : (plantT slot F o (t + 1 + 1) w y lo hi).cost = 1 + (S.cost + ((tableT y S.val).cost + (K.cost + (tableT (Nest.zero : Nest (t + 1)) K.val).cost))) := by
        rw [plantT]; simp only [ite_eq_right (not_lt.2 q.le), ite_eq_right q.ne, ← hr', ← hc, ← hj]; rfl
      obtain ⟨n1, n2, n3⟩ := N.spec (F := F) (o := o) (kid := kid) ho (by omega) fun k hk => by
        rw [t3 k (by omega)]; exact ⟨(kids k hk).ok, (kids k hk).tight, (kids k hk).marks⟩
      rw [← ev] at n1 n2 n3
      refine ⟨n1, n2, n3, fun _ => ?_, fun h => by omega⟩
      have s1 : S.cost ≤ (κ + 1) * j + 1 := by
        have := cost_traverseL_le (fun k => if k + 1 = j then (return y : Steps ℤ) else slot (chunkA lo hi c k)) (List.range j) κ fun k hk => by
          by_cases h : k + 1 = j
          · rw [ite_eq_left h]; exact Nat.zero_le _
          · rw [ite_eq_right h]; exact (hq _ (lo_le k) (le_hi k)).2
        rwa [List.length_range] at this
      have s2 : (K.cost : ℤ) ≤ 13 * (κ + 1) * (2 * (hi - lo + 1) - j) + j + 1 := by
        obtain ⟨g, rfl⟩ : ∃ g, j = g + 1 := ⟨j - 1, by omega⟩
        rw [hK, cost_traverseL, sum_range_list]
        push_cast
        have e : ∀ k ∈ Finset.range (g + 1), ((kidS k).cost : ℤ) + 1 ≤ 13 * (κ + 1) * (2 * (top hi (chunkA lo hi c) k - chunkA lo hi c k + 1) - 1) + 1 := fun k hk => by
          have hk := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
          have := (kids k hk).work (N.some hk).1
          omega
        have s := Finset.sum_le_sum e
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, Nest.telescope] at s
        have := N.last
        rw [Nat.add_sub_cancel] at this
        rw [this] at s
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at s
        rw [List.length_range]
        push_cast at s ⊢
        linarith
      rw [ec, t2, t4]
      push_cast
      zify at s1
      have j3 : (2 : ℤ) ≤ j := by exact_mod_cast j1
      nlinarith [mul_nonneg (by positivity : (0 : ℤ) ≤ κ) (by omega : (0 : ℤ) ≤ (j : ℤ) - 2)]

/-- **P5, the trees of a layer.** -/
def layerGood : {P // LayerGood P} := by
  obtain ⟨P, hP⟩ : Cheap fun _ _ => 40 := by cheap
  refine ⟨P, fun W slot κ F t g w cut a n₁ hF hW h0 h0' hq hw hc hs hr => ?_⟩
  have hn : ∀ k < g, a (k + 1) ≤ a k := fun k hk => (hc k hk).2
  have up : ∀ k < g, cut k ≤ cut (k + 1) := fun k hk => (hc k hk).1.le
  set kidS : ℕ → Steps (Nest (t + 1)) := fun k => plantT slot F (a g) (t + 1) (west w cut k) (cut k) (a k) (top n₁ a k) with hkid
  obtain ⟨t3, -, t4⟩ := tableT_spec (Nest.zero : Nest (t + 1)) (fun k => (kidS k).val) (g + 1)
  set K := traverseL kidS (List.range (g + 1)) with hK
  have Kv : K.val = (List.range (g + 1)).map fun k => (kidS k).val := val_traverseL _ _
  rw [← Kv] at t3 t4
  set kid := (tableT .zero K.val).val with hkid'
  have lk : ∀ k ≤ g, a g ≤ a k := fun k hk => down_all (a := a) hn hk le_rfl
  have tk : ∀ k ≤ g, top n₁ a k ≤ n₁ := fun k hk => top_le hn h0' hk
  have kids : ∀ k ≤ g, Planted W F κ (a g) (west w cut k) (cut k) (a k) (top n₁ a k) (kidS k) := fun k hk => by
    refine plant_spec hF t (lk k hk) (hW.sub (lk k hk) (tk k hk)) ?_ (hs k hk) (fun i h1 h2 => hq i ((lk k hk).trans h1) (h2.trans (tk k hk))) (hr k hk)
    cases k with
    | zero => exact hw
    | succ k => exact up k (by omega)
  have ev : (layerT slot F (t + 1) w g cut a n₁).val = .row w g cut a n₁ (fun k => (2 * (n₁ - a g + 1)).toNat + k) kid := rfl
  have ec : (layerT slot F (t + 1) w g cut a n₁).cost = K.cost + (tableT (Nest.zero : Nest (t + 1)) K.val).cost := rfl
  have base : (((2 * (n₁ - a g + 1)).toNat : ℕ) : ℤ) = 2 * (n₁ - a g + 1) := Int.toNat_of_nonneg (by omega)
  simp only [ev, ec]
  refine ⟨⟨⟨⟨rfl, rfl, rfl, rfl, h0, h0'⟩, hc, fun k hk => by rw [t3 k (by omega)]; exact (kids k hk).ok⟩, fun k hk => by rw [t3 k (by omega)]; exact (kids k hk).tight, rfl⟩, ⟨?_, fun x hx => ?_⟩, ?_⟩
  · refine marks_row (o := a g) hn (fun k hk => by rw [t3 k (by omega)]; exact (kids k hk).marks) (fun k _ k' _ e => by omega) (fun k _ k' hk' _ e => ?_)
    have := tk k' hk'
    push_cast at e
    rw [base] at e
    omega
  · rcases Nest.mem_roles_row.1 hx with ⟨k, h1, rfl⟩ | ⟨k, h1, hx⟩
    · show (((2 * (n₁ - a g + 1)).toNat + k : ℕ) : ℤ) < _
      push_cast; rw [base]; omega
    · rw [t3 k (by omega)] at hx
      have := ((kids k h1).marks.2 x hx).2
      have := tk k h1
      omega
  · have s2 : (K.cost : ℤ) ≤ 26 * (κ + 1) * (n₁ - a g + 1) + 2 * (g + 1) + 1 := by
      rw [hK, cost_traverseL, sum_range_list]
      push_cast
      have e : ∀ k ∈ Finset.range (g + 1), ((kidS k).cost : ℤ) + 1 ≤ 26 * (κ + 1) * (top n₁ a k - a k + 1) + 2 := fun k hk => by
        have hk := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        have := (kids k hk).cost_le (by
          cases k with
          | zero => exact h0'
          | succ k => have := hn k (by omega); show _ ≤ a k - 1 + 1; omega)
        omega
      have s := Finset.sum_le_sum e
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Nest.telescope] at s
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at s
      rw [List.length_range]
      push_cast at s ⊢
      linarith
    rw [t4]
    push_cast
    have p : (40 : ℤ) ≤ P.unit 0 0 := by exact_mod_cast hP 0 0
    have r0 : (0 : ℤ) ≤ n₁ - a g := by omega
    refine le_trans ?_ (mul_le_mul_of_nonneg_right p (mul_nonneg (by positivity) (by omega)))
    nlinarith [mul_nonneg (by positivity : (0 : ℤ) ≤ κ) r0, mul_nonneg (by positivity : (0 : ℤ) ≤ κ) (by positivity : (0 : ℤ) ≤ g)]

end RangeLIS.Curve.Pass
