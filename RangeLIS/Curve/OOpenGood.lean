import RangeLIS.Curve.OEntry

/-!
# O3, (20), and the comparison of a complete period (`OpenGood`, `PeriodGood`)

**Paper:** `lem:opening`.

"Start with the reverse row. … For the forward row use the direct `q_u` so obtained and O1."  Every group is paid with its own listings and once with `V`; no number of names, labels or groups of the enclosing cell occurs.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Low

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat)
open RangeLIS.Curve.High (mx)
open RangeLIS.PaperText.Below
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (Cheap)

/-- Only the entries matter. -/
theorem exact_congr {t : BoxTest} {S : Shape} {D D' : Mat} {κ κ' : ℕ} (h : Exact t S D κ) (e : ∀ i j, S.Feas i j → D i j = D' i j) (hκ : κ ≤ κ') : Exact t S D' κ' := fun b hb => by
  obtain ⟨h1, h2⟩ := h b hb
  refine ⟨fun c => (h1 c).trans ⟨fun g p j q => ?_, fun g p j q => ?_⟩, h2.trans hκ⟩
  · rw [← e p j (hb.2 p j q)]; exact g p j q
  · rw [e p j (hb.2 p j q)]; exact g p j q

/-- The price of (20). -/
theorem open_price {G f c x e A B E F C C' I w w' s s' V g g' t K : ℕ} (hA : A ≤ G * (t + 1) * (w' + (g' + 1) * (V + 1))) (hE : E = x + 1) (hx : x ≤ 2 * V) (hF : F ≤ G * (t + 1) * (w + (g + 1) * (V + 1))) (hC : C ≤ f * (s + 1)) (hs : s ≤ 2 * V) (hC' : C' ≤ f * (s' + 1)) (hs' : s' ≤ 2 * V) (hB : B ≤ 5 * (s + 1))
    (hI : I ≤ c * (e + 1)) (he : e ≤ s + 1) (hK : 2 * G + 2 + 4 * f + 10 + 2 * c ≤ K) : A + (E + (F + (C + (C' + (B + (I + 0)))))) ≤ K * (t + 1) * (w' + w + (1 + g + g') * (V + 1)) := by
  set Z := w' + w + (1 + g + g') * (V + 1) with eZ
  have z0 : (1 + g + g') * (V + 1) = (V + 1) + g * (V + 1) + g' * (V + 1) := by ring
  have z1 : (g' + 1) * (V + 1) = (V + 1) + g' * (V + 1) := by ring
  have z2 : (g + 1) * (V + 1) = (V + 1) + g * (V + 1) := by ring
  have a1 : A ≤ G * (t + 1) * Z := hA.trans (Nat.mul_le_mul_left _ (by omega))
  have a2 : F ≤ G * (t + 1) * Z := hF.trans (Nat.mul_le_mul_left _ (by omega))
  have v : V + 1 ≤ (t + 1) * Z := (show V + 1 ≤ Z by omega).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos t))
  have a3 : E ≤ 2 * ((t + 1) * Z) := by omega
  have a4 : C ≤ 2 * f * ((t + 1) * Z) := hC.trans (by
    calc _ ≤ f * (2 * ((t + 1) * Z)) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring)
  have a4' : C' ≤ 2 * f * ((t + 1) * Z) := hC'.trans (by
    calc _ ≤ f * (2 * ((t + 1) * Z)) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring)
  have a5 : B ≤ 10 * ((t + 1) * Z) := by omega
  have a6 : I ≤ 2 * c * ((t + 1) * Z) := hI.trans (by
    calc _ ≤ c * (2 * ((t + 1) * Z)) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring)
  calc _ ≤ G * (t + 1) * Z + 2 * ((t + 1) * Z) + G * (t + 1) * Z + 2 * f * ((t + 1) * Z) + 2 * f * ((t + 1) * Z) + 10 * ((t + 1) * Z) + 2 * c * ((t + 1) * Z) := by omega
    _ = (2 * G + 2 + 4 * f + 10 + 2 * c) * ((t + 1) * Z) := by ring
    _ ≤ K * ((t + 1) * Z) := Nat.mul_le_mul_right _ hK
    _ = _ := by ring

/-- **O3, (20).** -/
noncomputable def openGood : {P // OpenGood P} := by
  apply Classical.indefiniteDescription
  obtain ⟨P, hP⟩ : Cheap fun n κ => 2 * groupsGood.1.unit n κ + 2 + 4 * famGood.1.unit n 0 + 10 + 2 * rectGood.1.unit (3 * n + 1) 0 + groupsGood.1.unit n 0 := by cheap
  refine ⟨P, fun σ n κ t V Z g' cut' back front I I' cand cand' r r' hZ hT hn hVn hV hB hF => ?_⟩
  have h0 := hP n 0
  have h1 := hP n κ
  beta_reduce at h0 h1
  obtain ⟨o1, o2⟩ := hZ.order
  have uq := Z.q false
  -- the turned row
  have bg := (backOk Z g' cut' hZ hT).good (D := (Z.back g' cut').count (cut' 0) (cut' g')) le_rfl
  have lb : back.length = g' := hB.length
  obtain ⟨b1, b2, b3, b4⟩ := groupsGood.2 σ n κ t V 0 0 0 (Z.μ - Z.a) (2 * V) (fun _ => False) back I' cand' (fun k => (Z.back g' cut').row.M k false) (fun k => (Z.back g' cut').row.F k false) r' ⟨0, [], []⟩ le_rfl (by omega) (by omega) (by omega)
    hB.good (back_start _ _ _ fun _ _ _ h => h) (fun k hk => ⟨back_shaped k _ _ _, by
      have a1 := (back_bounds hZ hT hV (k := k) (by omega) (i := 0) (x := Z.μ - Z.a) le_rfl).2
      have a2 := (back_bounds hZ hT hV (k := k) (by omega) (i := 0) (x := 0) (by omega)).1
      omega⟩) ⟨∅, by simp, fun _ _ _ h => h.elim⟩
    (fun k hk i j i1 i2 j1 j2 => by
      obtain rfl : i = 0 := by omega
      exact bg.next k (by rw [← lb]; exact hk) false 0 j ⟨⟨le_rfl, Int.zero_lt_one⟩, j1, Int.lt_add_one_iff.2 j2⟩)
    (fun k hk i x y _ _ x1 x2 y1 y2 => by
      have a1 := (back_bounds hZ hT hV (k := k) (by omega) (i := i) (x := x) x2).2
      have a2 := (back_bounds hZ hT hV (k := k) (by omega) (i := i) (x := y) y2).1
      omega)
  set A := groupsT 0 0 0 (Z.μ - Z.a) back ⟨0, [], []⟩ with eA
  rw [lb] at b1
  -- the inputs
  obtain ⟨e1, e2⟩ := turned_entry_spec (divider_ok (Z.pts false) (Z.cut 0) (Z.cut Z.g) Z.μ) o1 o2 b1 fun x x1 x2 => backProfile Z g' cut' hZ hT false x x1 x2
  set E := entryT Z.μ A.val.2 with eE
  -- the forward row
  have fg := Low.good hZ le_rfl
  have lf : front.length = Z.g := hF.length
  obtain ⟨f1, f2, f3, f4⟩ := groupsGood.2 σ n κ t V Z.a Z.μ Z.a Z.b (2 * V) (fun i => Z.q false i ≠ Z.q false (i - 1)) front I cand (fun k => Z.row.M k false) (fun k => Z.row.F k false) r E.val o1.le (by omega) (by omega) hn
    hF.good ⟨e1.rises, e1.drops, e1.names, fun i x i1 i2 x1 x2 => (Low.empty_prefix false x1).trans (e1.val i x i1 i2 x1 x2)⟩
    (fun k hk => ⟨⟨fun x x1 _ => Low.steps false k Z.a x1, fun i i1 i2 h x _ _ => (Low.names hZ false (by omega) ⟨i1, i2⟩).1 (not_not.1 h) x, fun i i1 i2 h => ((Low.names hZ false (by omega) ⟨i1, i2⟩).2 h).2⟩, by
      have a1 := (Low.bounds hZ false hV (k := k) (by omega) Z.a (x := Z.b) ⟨by omega, le_rfl⟩).2
      have a2 : 0 ≤ Z.row.F k false Z.a Z.a := by
        refine le_trans ?_ (le_fam (P := Z.pts false) (x₀ := Z.cut 0) (x₁ := Z.cut Z.g) (y := Z.cut k) (a := Z.a) (μ := Z.μ) (i := Z.a) le_rfl (le_refl Z.a))
        rw [tr_same]; unfold art; omega
      omega⟩)
    ⟨_, Low.drops hZ false hV, fun i i1 i2 h => Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨i1, i2⟩, h⟩⟩
    (fun k hk i j i1 i2 j1 j2 => fg.next k (lt_of_lt_of_eq hk lf) false i j (feas_full.2 ⟨⟨i1, i2⟩, j1, j2⟩))
    (fun k hk i x y _ _ x1 x2 y1 y2 => by
      have a1 := (Low.bounds hZ false hV (k := k) (by omega) i (x := x) ⟨x1, x2⟩).2
      have a2 := (Low.bounds hZ false hV (k := k) (by omega) i (x := y) ⟨y1, y2⟩).1
      omega)
  set Fr := groupsT Z.a Z.μ Z.a Z.b front E.val with eF
  rw [lf] at f1
  -- the last family and the crossing
  obtain ⟨g1, g2⟩ := famGood.2 n Z.a Z.μ Z.a Z.b _ _ Fr.val.2 o1.le (by omega) (by omega) hn f1
  obtain ⟨t1, t2⟩ := famGood.2 n 0 0 0 (Z.μ - Z.a) _ _ A.val.2 le_rfl (by omega) (by omega) (by omega) b1
  obtain ⟨c1, c2, c3, c4⟩ := cross_spec o1.le o2 f1
  set X := crossT Z.a Z.μ Z.b Fr.val.2 with eX
  obtain ⟨i1, i2, i3⟩ := rectGood.2 n Z.a Z.μ Z.μ Z.b X.val o1.le (by omega) o2 (by omega) c1
  have cT : ∀ i j, (full Z.a Z.μ Z.μ Z.b).Feas i j → rectSum X.val i j = Z.T false i j := fun i j f => by
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := feas_full.1 f
    rw [c3 i j a1 a2 a3 a4]
    exact Low.exact hZ false ⟨a1, a2⟩ a3
  have pu : rectGood.1.unit (n + X.val.length) 0 ≤ rectGood.1.unit (3 * n + 1) 0 := unit_grow _ (by omega)
  intro O
  have ec : O.cost = A.cost + (E.cost + (Fr.cost + ((famT Z.a Z.μ Z.a Z.b Fr.val.2).cost + ((famT 0 0 0 (Z.μ - Z.a) A.val.2).cost + (X.cost + ((rectsT Z.a Z.μ Z.μ Z.b X.val).cost + 0)))))) := rfl
  refine ⟨fun k hk => ?_, fun k hk => ?_, Entry.Reads.mono g1 (by omega), Entry.Reads.mono t1 (by omega), c1, by show X.val.length ≤ _; omega, fun i j f => ⟨cT i j f, ((i2 i j f).1).trans (cT i j f), (i2 i j f).2.trans (by omega)⟩, exact_congr i3 cT (by omega), ?_⟩
  · obtain ⟨K, k1, k2⟩ := b3 k hk
    exact ⟨K, k1, Entry.Reads.mono k2.store (by omega), fun i a1 a2 k hk => ⟨(k2.vers i a1 a2 k hk).1.trans (by omega), (k2.vers i a1 a2 k hk).2⟩⟩
  · obtain ⟨K, k1, k2⟩ := f3 k hk
    exact ⟨K, k1, Entry.Reads.mono k2.store (by omega), fun i a1 a2 k hk => ⟨(k2.vers i a1 a2 k hk).1.trans (by omega), (k2.vers i a1 a2 k hk).2⟩⟩
  · rw [ec]
    have x1 : A.val.2.rises.length ≤ 2 * V := le_trans (Nat.le_add_right _ _) b2
    rw [← lb, ← lf]
    exact open_price b4 e2 x1 f4 g2 f2 t2 b2 c4 (i1.trans (Nat.mul_le_mul_right _ pu)) c2 (by omega)

/-- **A complete period.** -/
noncomputable def periodGood : {P // PeriodGood P} := by
  apply Classical.indefiniteDescription
  obtain ⟨P, hP⟩ : Cheap fun n _ => 8 + 8 * rectGood.1.unit (5 * n + 2) 0 := by cheap
  refine ⟨P, fun n V Z X X' hZ hn hV h1 h2 h3 h4 => ?_⟩
  have h0 := hP n 0
  beta_reduce at h0
  obtain ⟨o1, o2⟩ := hZ.order
  set N := X.map (fun r : Rect => ((r.1, -r.2) : Rect)) with eN
  have ev : periodT Z.a Z.μ Z.b X X' = (do let N' ← mapL (fun r : Rect => ((r.1, -r.2) : Rect)) X; let D ← appendL X' N'; rectsT Z.a Z.μ Z.μ Z.b D) := rfl
  obtain ⟨r1, r2, r3⟩ := rectGood.2 n Z.a Z.μ Z.μ Z.b (X' ++ N) o1.le (by omega) o2 (by omega) fun x hx => by
    rcases List.mem_append.1 hx with hx | hx
    · exact h3 x (List.mem_append_right _ hx)
    · obtain ⟨y, y1, rfl⟩ := List.mem_map.1 hx
      exact h3 y (List.mem_append_left _ y1)
  have ln : (X' ++ N).length = X'.length + X.length := by rw [List.length_append, eN, List.length_map]
  have pu : rectGood.1.unit (n + (X' ++ N).length) 0 ≤ rectGood.1.unit (5 * n + 2) 0 := unit_grow _ (by omega)
  have neg : ∀ i j, rectSum N i j = -rectSum X i j := fun i j => by
    rw [eN]
    clear * -
    induction X with
    | nil => rfl
    | cons x X ih => rw [List.map_cons, rectSum_cons, rectSum_cons, ih]; split_ifs <;> ring
  have v : (periodT Z.a Z.μ Z.b X X').val = (rectsT Z.a Z.μ Z.μ Z.b (X' ++ N)).val := by rw [ev]; simp only [val_bind, val_mapL, val_appendL, eN]
  have c : (periodT Z.a Z.μ Z.b X X').cost = X.length + 1 + (X'.length + 1 + (rectsT Z.a Z.μ Z.μ Z.b (X' ++ N)).cost) := by rw [ev]; simp only [cost_bind, val_mapL, val_appendL, cost_mapL, cost_appendL, eN]
  constructor
  · rw [v]
    refine exact_congr r3 (fun i j f => ?_) (by omega)
    obtain ⟨a1, a2⟩ := h4 i j f
    rw [rectSum_append, neg, a1, a2]; ring
  · rw [c]
    have k1 : (rectsT Z.a Z.μ Z.μ Z.b (X' ++ N)).cost ≤ rectGood.1.unit (5 * n + 2) 0 * (8 * (V + 1)) := r1.trans (Nat.mul_le_mul pu (by omega))
    calc _ ≤ 8 * (V + 1) + rectGood.1.unit (5 * n + 2) 0 * (8 * (V + 1)) := by omega
      _ = (8 + 8 * rectGood.1.unit (5 * n + 2) 0) * (V + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ h0

end RangeLIS.Curve.Low
