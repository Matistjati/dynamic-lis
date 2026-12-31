import RangeLIS.Curve.BHighSpec
import RangeLIS.Curve.BTold

/-!
# B4, a high cell: what is stored of a layer, and one event

**Paper:** `lem:small`, `lem:small-lists`.

* `LayIs`: a layer from its birth on: the pivots, the first and the last eligible ones, the solver of T3, the sizes.
* `VerIs`: a version belongs to the points `Y`: the index of the legs, and the four trees of T2.
* `StepIs`: a version is the event that leads from `Y` to `Y'`: the lists `VA`, `VC` are the masks of the two legs, one interval for each pivot, and the R1 indices are exact.
* **`lay_event`**: one event of one layer.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Little

open Steps WaveLIS
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (Cheap)
open RangeLIS.BelowHalf (Term band)
open RangeLIS.BelowHalf.Piece (Turns Keep winOf winOf_holds Rim mark mark_mem maskA maskB top' edit_low top_holds score_band grew_of told_of rects rectOne rectTwo rects_spec)
open RangeLIS.BelowHalf.Meet (Mat Rising)
open RangeLIS.BelowHalf.Dual (sign)

variable {σs σl : Type} {K : Kit σs σl} {V : Keep σs σl} {PL PS PE PR : Price} {q : Site} {t : Term} {l : Lay} {Y Y' : List Point} {z : Point} {up : Bool} {k a κ : ℕ}

/-- **A layer from its birth on**; `Z₀`: the points of the triangle at the birth, `m`: the number of them on the span; `k`: the scale of the leg index. -/
structure LayIs (q : Site) (t : Term) (Z₀ : List Point) (k : ℕ) (l : Lay) (κ : ℕ) : Prop where
  rim : Rim q.spot t l.ps
  some : 0 < l.ps.size
  few : l.ps.size ≤ q.n
  strict : l.ps.toList.Pairwise fun p r => r.1 < p.1 ∧ p.2 < r.2
  points : ∀ p ∈ l.ps.toList, p ∈ Z₀ ∧ t.Sees p.2
  /-- (23): `r ≤ M m / Λ` -/
  thin : l.ps.size * DynLIS.lis ((band Z₀ t.l t.w).map Prod.snd) ≤ q.M * (band Z₀ t.l t.w).length
  wide : (l.ps.size + 1) * (1 + 2 ^ k) * q.S ≤ 4 * (q.M + 1) * (band Z₀ t.l t.w).length
  first : ∀ s p, 0 ≤ p → p ≤ l.last → (ends (boxOf t) false s ≤ l.ht p ↔ l.end_ false s ≤ p) ∧ (l.ht p ≤ ends (boxOf t) true s ↔ p ≤ l.end_ true s)
  bounds : ∀ s, 0 ≤ l.end_ false s ∧ l.end_ true s ≤ l.last
  fix : (l.fix.p₀ = 0 ∧ l.fix.p₁ = l.last) ∧ l.fix.Good l.ht t.l t.h t.v t.w (l.one q t Z₀) (l.two q t Z₀) κ q.n

/-- **The version belongs to the points `Y`**, after `a` events or fewer. -/
structure VerIs (K : Kit σs σl) (V : Keep σs σl) (q : Site) (t : Term) (k : ℕ) (l : Lay) (Y : List Point) (a : ℕ) (v : LayVer σl) : Prop where
  legs : ∃ b ≤ a, V.legs q.spot v.st (winOf t k) (band Y t.l t.w) l.ps.toList b
  trees : ∀ a s, v.tree a s = (edgeOf K q t l v.st a s).val

/-- **The version is the event `(up, z)`** that leads from `Y` to `Y'`. -/
structure StepIs (q : Site) (t : Term) (l : Lay) (Y Y' : List Point) (up : Bool) (z : Point) (v : LayVer σl) (κ : ℕ) : Prop where
  one : Told l.ps.size v.VA fun p x => maskA q.spot t l.ps (top' up Y Y') z x p
  two : Told l.ps.size v.VC fun p j => maskB q.spot t l.ps (top' up Y Y') z p j
  signs : ∀ w ∈ v.VA ++ v.VC, w.2.1 ≤ w.2.2.1 ∧ w.2.2.2 = sign up
  sums : (∀ x p, (full t.l t.h 0 l.last).Feas x p → l.one q t Y' x p = l.one q t Y x p + nameLine v.VA p x) ∧ ∀ p j, (full 0 l.last t.v t.w).Feas p j → l.two q t Y' p j = l.two q t Y p j + nameLine v.VC p j
  index : (∃ I, v.A = some I ∧ Exact I.testT (full t.l t.h 0 l.last) (fun x p => l.one q t Y' x p - l.one q t Y x p) κ) ∧
    ∃ I, v.C = some I ∧ Exact I.testT (full 0 l.last t.v t.w) (fun p j => l.two q t Y' p j - l.two q t Y p j) κ

/-! ### The change of the two legs -/

open Classical in
/-- A list with one interval for each pivot adds its sign on the mask. -/
theorem told_line {r : ℕ} {m : ℤ → ℤ → Prop} {e : ℤ} : ∀ {U : List Shift}, U.Pairwise (fun v w => v.1 < w.1) → (∀ w ∈ U, w.2.2.2 = e) → ∀ p y,
    nameLine U p y = if ∃ v ∈ U, v.1 = p ∧ v.2.1 ≤ y ∧ y ≤ v.2.2.1 then e else 0
  | [], _, _, p, y => by simp [nameLine]
  | v :: U, h, hs, p, y => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    have ih := told_line (r := r) (m := m) h2 (fun w hw => hs w (List.mem_cons_of_mem _ hw)) p y
    have e0 : nameLine (v :: U) p y = (if v.1 = p ∧ v.2.1 ≤ y ∧ y ≤ v.2.2.1 then v.2.2.2 else 0) + nameLine U p y := by simp [nameLine]
    rw [e0, ih, hs v List.mem_cons_self]
    by_cases c : v.1 = p ∧ v.2.1 ≤ y ∧ y ≤ v.2.2.1
    · rw [if_pos c, if_neg (fun ⟨w, hw, c1, _⟩ => by have := h1 w hw; omega), if_pos ⟨v, List.mem_cons_self, c⟩, add_zero]
    · rw [if_neg c, zero_add]
      refine if_congr ⟨fun ⟨w, hw, c1⟩ => ⟨w, List.mem_cons_of_mem _ hw, c1⟩, fun ⟨w, hw, c1⟩ => ?_⟩ rfl rfl
      rcases List.mem_cons.1 hw with rfl | hw
      · exact absurd c1 c
      · exact ⟨w, hw, c1⟩

open Classical in
/-- **One event is one mask of the first leg.** -/
theorem one_turn (hr : Rim q.spot t l.ps) (h : Turns up z Y Y') (hY : q.spot.Holds Y) (hY' : q.spot.Holds Y') {x p : ℤ} (hx : t.l ≤ x ∧ x ≤ t.h) (hp : 0 ≤ p ∧ p ≤ l.last) :
    l.one q t Y' x p = l.one q t Y x p + if maskA q.spot t l.ps (top' up Y Y') z x p then sign up else 0 := by
  have hW := (top_holds (up := up) hY hY').sorted
  obtain ⟨e, -⟩ := edit_low h
  have i : t.l < (l.pt p).2 ∧ (l.pt p).2 ≤ t.w := (hr.inside p hp.1 hp.2).2
  have m : maskA q.spot t l.ps (top' up Y Y') z x p ↔ WaveLIS.Changed (top' up Y Y') z (q.a, x) (l.pt p) := ⟨fun h => h.2, fun h => ⟨⟨hx, hp⟩, h⟩⟩
  unfold Lay.one legFirst
  by_cases c : x ≤ (l.pt p).2
  · rw [if_pos c, if_pos c, score_band (p := (q.a, x)) hx.1 i.2, score_band (p := (q.a, x)) hx.1 i.2, if_congr m rfl rfl]
    have u := WaveLIS.score_erase_unit hW z (q.a, x) (l.pt p)
    have u' := WaveLIS.score_erase_le hW z (q.a, x) (l.pt p)
    unfold WaveLIS.Changed
    rw [← e] at u u' ⊢
    cases up <;> simp only [BelowHalf.Piece.top', BelowHalf.Piece.low', sign, Bool.false_eq_true, if_true, if_false] at u u' ⊢ <;> split_ifs <;> omega
  · rw [if_neg c, if_neg c, if_neg (fun h => c (WaveLIS.changed_dom hW (m.1 h) |>.elim fun d1 d2 => d1.2.le.trans d2.2)), add_zero]

open Classical in
theorem two_turn (hr : Rim q.spot t l.ps) (h : Turns up z Y Y') (hY : q.spot.Holds Y) (hY' : q.spot.Holds Y') {p j : ℤ} (hp : 0 ≤ p ∧ p ≤ l.last) (hj : t.v ≤ j ∧ j ≤ t.w) :
    l.two q t Y' p j = l.two q t Y p j + if maskB q.spot t l.ps (top' up Y Y') z p j then sign up else 0 := by
  have hW := (top_holds (up := up) hY hY').sorted
  obtain ⟨e, -⟩ := edit_low h
  have i : t.l < (l.pt p).2 ∧ (l.pt p).2 ≤ t.w := (hr.inside p hp.1 hp.2).2
  have m : maskB q.spot t l.ps (top' up Y Y') z p j ↔ WaveLIS.Changed (top' up Y Y') z (l.pt p) (q.b, j) := ⟨fun h => h.2, fun h => ⟨⟨hp, hj⟩, h⟩⟩
  unfold Lay.two legSecond
  by_cases c : (l.pt p).2 ≤ j
  · rw [if_pos c, if_pos c, score_band (r := (q.b, j)) i.1.le hj.2, score_band (r := (q.b, j)) i.1.le hj.2, if_congr m rfl rfl]
    have u := WaveLIS.score_erase_unit hW z (l.pt p) (q.b, j)
    have u' := WaveLIS.score_erase_le hW z (l.pt p) (q.b, j)
    unfold WaveLIS.Changed
    rw [← e] at u u' ⊢
    cases up <;> simp only [BelowHalf.Piece.top', BelowHalf.Piece.low', sign, Bool.false_eq_true, if_true, if_false] at u u' ⊢ <;> split_ifs <;> omega
  · rw [if_neg c, if_neg c, if_neg (fun h => c (WaveLIS.changed_dom hW (m.1 h) |>.elim fun d1 d2 => d1.2.le.trans d2.2)), add_zero]

/-! ### Rectangles -/

theorem rectsA_sum (U : List Shift) (x p : ℤ) : rectSum (rectsA U).val x p = nameLine U p x := by
  simp only [rectsA, val_mapL, rectSum, nameLine, List.map_map]
  congr 1
  refine List.map_congr_left fun v _ => ?_
  simp only [Function.comp]
  exact if_congr (by omega) rfl rfl

theorem rectsC_sum (U : List Shift) (p j : ℤ) : rectSum (rectsC U).val p j = nameLine U p j := by
  simp only [rectsC, val_mapL, rectSum, nameLine, List.map_map]
  congr 1
  refine List.map_congr_left fun v _ => ?_
  simp only [Function.comp]
  exact if_congr (by omega) rfl rfl

theorem lg_double (n : ℕ) : lg (2 * n) ≤ 2 * lg n := by
  have a : Nat.log 2 (2 * n + 2) ≤ Nat.log 2 ((n + 2) * 2) := Nat.log_mono_right (by omega)
  rw [Nat.log_mul_base (by decide) (by omega)] at a
  change Nat.log 2 (2 * n + 2) + 1 ≤ 2 * (Nat.log 2 (n + 2) + 1)
  omega

/-- A price for at most twice as many things. -/
def twice (P : Price) : {Q : Price // ∀ n m, m ≤ 2 * n → P.unit m 0 ≤ Q.unit n 0} := by
  refine ⟨⟨P.c * 2 ^ P.e, P.e⟩, fun n m h => ?_⟩
  unfold Price.unit
  have a : lg m ^ P.e ≤ 2 ^ P.e * lg n ^ P.e := by
    rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left ((DynLIS.CubeBlock.K3.lg_mono h).trans (lg_double n)) _
  calc _ ≤ P.c * (2 ^ P.e * lg n ^ P.e) * (0 + 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ a)
    _ = _ := by ring

end RangeLIS.Curve.Little
