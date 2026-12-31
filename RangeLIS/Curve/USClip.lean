import RangeLIS.Curve.USClipDefs
import RangeLIS.Curve.RBirthGood

/-!
# The birth of a layer for inputs with clips: the comparisons

**Paper:** `lem:joint`, `lem:layer-solvers`.

One name: `g` its weights with the clip `l`, `Λ` the slope below the clip, `L` the slope of the legs, `N` more than every raw score.

* `Bent`: what is asked of the weights.
* `site_none`, `site_some`: the sites for one pivot of height `h`.
* `High_`, `Low_`: the first maximum of a pivot that is not lower, or lower, than the clip; `pivot_none`, `pivot_some`: the pivots for one terminal.
* `answer_at`: an answer of the selector about physical places is the answer about all places.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open WaveLIS
open RangeLIS.BelowHalf.Meet (Mat)
open RangeLIS.BelowHalf.Ord (PMat offer)
open RangeLIS.BelowHalf.Sel (IsAnswer within)

variable {x₀ x₁ l Λ L N : ℤ} {g : ℤ → ℤ}

/-- **The weights of one name**: from the clip on they do not decrease, and their range there with a score is less than the slope `L`; below the clip they fall with the slope `Λ > L + N`. -/
structure Bent (x₀ x₁ l Λ L N : ℤ) (g : ℤ → ℤ) : Prop where
  clip : x₀ ≤ l ∧ l ≤ x₁
  fall : ∀ x, x₀ ≤ x → x < l → g x = g l - Λ * (l - x)
  grow : ∀ x y, l ≤ x → x ≤ y → y ≤ x₁ → g x ≤ g y ∧ g y - g x + N < L
  steep : L + N < Λ
  pos : 0 ≤ N

/-- A leg with the slope `L` after the place `h`. -/
def bend (h L : ℤ) (s : ℤ → ℤ) (x : ℤ) : ℤ := if x ≤ h then s x else -L * (x - h)

theorem Bent.L_pos (H : Bent x₀ x₁ l Λ L N g) : 0 < L := by
  have := (H.grow l l le_rfl le_rfl H.clip.2).2; have := H.pos; omega

/-- **Sites, none of them physical**: every other place is worse than `clipSite`. -/
theorem site_none (H : Bent x₀ x₁ l Λ L N g) {h s t : ℤ} {sc : ℤ → ℤ} (hsc : ∀ x, 0 ≤ sc x ∧ sc x ≤ N) (h1 : x₀ ≤ s) (h2 : s ≤ t) (h3 : t ≤ x₁) (no : ∀ z, s ≤ z → z ≤ t → ¬ (l ≤ z ∧ z ≤ h)) :
    (s ≤ clipSite l s t ∧ clipSite l s t ≤ t) ∧ ∀ y, s ≤ y → y ≤ t → y ≠ clipSite l s t → g y + bend h L sc y < g (clipSite l s t) + bend h L sc (clipSite l s t) := by
  have LP := H.L_pos
  have np := H.pos
  have ΛP : 0 ≤ Λ := by have := H.steep; omega
  unfold clipSite
  by_cases c : t < l
  · rw [if_pos c]
    refine ⟨⟨h2, le_rfl⟩, fun y y1 y2 y3 => ?_⟩
    have yt : y < t := lt_of_le_of_ne y2 y3
    have e1 := H.fall y (h1.trans y1) (yt.trans c)
    have e2 := H.fall t (h1.trans h2) c
    have m := mul_more (show 0 ≤ Λ - L by have := H.steep; omega) (show 1 ≤ t - y by omega)
    have r : (Λ - L) * (t - y) = Λ * (l - y) - Λ * (l - t) - L * (t - y) := by ring
    have s1 := hsc y
    have s2 := hsc t
    have st := H.steep
    have m' := mul_more LP.le (show 1 ≤ t - y by omega)
    unfold bend
    by_cases c1 : t ≤ h
    · rw [if_pos c1, if_pos (yt.le.trans c1)]; linarith
    · rw [if_neg c1]
      have r' : L * (t - h) = L * (t - y) - L * (h - y) := by ring
      by_cases c2 : y ≤ h
      · rw [if_pos c2]
        have : 0 ≤ L * (h - y) := mul_nonneg LP.le (by omega)
        linarith
      · rw [if_neg c2]
        have r2 : L * (y - h) = - (L * (h - y)) := by ring
        linarith
  · rw [if_neg c]
    have lt : l ≤ t := not_lt.1 c
    have e1 : s ≤ max s l := le_max_left _ _
    have e2 : l ≤ max s l := le_max_right _ _
    have e3 : max s l ≤ t := max_le h2 lt
    have e4 : ∀ y, s ≤ y → y < max s l → max s l = l := fun y y1 y2 => max_eq_right (by by_contra k; rw [max_eq_left (by omega)] at y2; omega)
    generalize max s l = e at *
    refine ⟨⟨e1, e3⟩, fun y y1 y2 y3 => ?_⟩
    have eh : h < e := not_le.1 fun k => no e e1 e3 ⟨e2, k⟩
    unfold bend
    rw [if_neg (not_le.2 eh)]
    rcases lt_or_gt_of_ne y3 with yl | yl
    · obtain rfl := e4 y y1 yl
      have w := H.fall y (h1.trans y1) yl
      have m := mul_more (show 0 ≤ Λ - L by have := H.steep; omega) (show 1 ≤ e - y by omega)
      have r : (Λ - L) * (e - y) = Λ * (e - y) - L * (e - y) := by ring
      have r' : L * (e - h) = L * (e - y) - L * (h - y) := by ring
      have s1 := hsc y
      have st := H.steep
      by_cases c2 : y ≤ h
      · rw [if_pos c2]
        have : 0 ≤ L * (h - y) := mul_nonneg LP.le (by omega)
        linarith
      · rw [if_neg c2]
        have r2 : L * (y - h) = - (L * (h - y)) := by ring
        linarith
    · rw [if_neg (by omega)]
      have a := (H.grow e y e2 yl.le (y2.trans h3)).2
      have m := mul_more LP.le (show 1 ≤ y - e by omega)
      have r : L * (y - h) = L * (y - e) + L * (e - h) := by ring
      linarith

/-- **Sites, one of them physical**: every place that is not physical is worse than a physical one. -/
theorem site_some (H : Bent x₀ x₁ l Λ L N g) {h s t z y : ℤ} {sc : ℤ → ℤ} (hsc : ∀ x, 0 ≤ sc x ∧ sc x ≤ N) (h1 : x₀ ≤ s) (h3 : t ≤ x₁) (z1 : s ≤ z) (z2 : z ≤ t) (z3 : l ≤ z ∧ z ≤ h) (y1 : s ≤ y) (y2 : y ≤ t) (ny : ¬ (l ≤ y ∧ y ≤ h)) :
    ∃ x, (s ≤ x ∧ x ≤ t) ∧ (l ≤ x ∧ x ≤ h) ∧ g y + bend h L sc y < g x + bend h L sc x := by
  have LP := H.L_pos
  have st := H.steep
  by_cases c : y < l
  · refine ⟨l, ⟨by omega, z3.1.trans z2⟩, ⟨le_rfl, z3.1.trans z3.2⟩, ?_⟩
    have w := H.fall y (h1.trans y1) c
    have m := mul_more (show 0 ≤ Λ by have := H.pos; omega) (show 1 ≤ l - y by omega)
    unfold bend
    rw [if_pos (by omega), if_pos (z3.1.trans z3.2)]
    have := hsc y; have := hsc l
    linarith
  · have yh : h < y := by by_contra k; exact ny ⟨not_lt.1 c, not_lt.1 k⟩
    refine ⟨z, ⟨z1, z2⟩, z3, ?_⟩
    have a := (H.grow z y z3.1 (by omega) (y2.trans h3)).2
    have m := mul_more LP.le (show 1 ≤ y - h by omega)
    have np := H.pos
    unfold bend
    rw [if_neg (by omega), if_pos z3.2]
    have := hsc z
    linarith

/-! ### The first maximum of a pivot -/

/-- `w` is the greatest value of `g + leg` for the pivot of height `h`. -/
def Tops (x₀ x₁ L : ℤ) (g : ℤ → ℤ) (h : ℤ) (sc : ℤ → ℤ) (w : ℤ) : Prop := (∃ x, (x₀ ≤ x ∧ x ≤ x₁) ∧ g x + bend h L sc x = w) ∧ ∀ x, x₀ ≤ x → x ≤ x₁ → g x + bend h L sc x ≤ w

/-- A pivot that is not lower than the clip: a physical site attains the maximum, and it is at least `g l` and less than `g l + L`. -/
theorem Tops.up (H : Bent x₀ x₁ l Λ L N g) {h w : ℤ} {sc : ℤ → ℤ} (hsc : ∀ x, 0 ≤ sc x ∧ sc x ≤ N) (hw : Tops x₀ x₁ L g h sc w) (hl : l ≤ h) :
    (∃ x, (x₀ ≤ x ∧ x ≤ x₁) ∧ (l ≤ x ∧ x ≤ h) ∧ g x + sc x = w) ∧ g l ≤ w ∧ w < g l + L := by
  obtain ⟨⟨x, x1, x2⟩, k⟩ := hw
  have at_l := k l H.clip.1 H.clip.2
  unfold bend at at_l
  rw [if_pos hl] at at_l
  have px : l ≤ x ∧ x ≤ h := by
    by_contra n
    obtain ⟨x', a, b, c⟩ := site_some H hsc le_rfl le_rfl H.clip.1 H.clip.2 ⟨le_rfl, hl⟩ x1.1 x1.2 n
    have := k x' a.1 a.2; omega
  unfold bend at x2
  rw [if_pos px.2] at x2
  have := hsc l; have := hsc x; have := (H.grow l x le_rfl px.1 x1.2).2
  exact ⟨⟨x, x1, px, x2⟩, by omega, by omega⟩

/-- A pivot lower than the clip: the clip attains the maximum. -/
theorem Tops.down (H : Bent x₀ x₁ l Λ L N g) {h w : ℤ} {sc : ℤ → ℤ} (hsc : ∀ x, 0 ≤ sc x ∧ sc x ≤ N) (hw : Tops x₀ x₁ L g h sc w) (hl : h < l) : w = g l - L * (l - h) := by
  obtain ⟨⟨x, x1, x2⟩, k⟩ := hw
  have cl := H.clip
  obtain ⟨-, n⟩ := site_none H (h := h) hsc le_rfl (cl.1.trans cl.2) le_rfl fun z _ _ c => by omega
  have e : clipSite l x₀ x₁ = l := by unfold clipSite; rw [if_neg (by omega), max_eq_right cl.1]
  rw [e] at n
  have at_l : g l + bend h L sc l = g l - L * (l - h) := by unfold bend; rw [if_neg (by omega)]; ring
  have := k l cl.1 cl.2
  by_cases c : x = l
  · subst c; omega
  · have := n x x1.1 x1.2 c; omega

/-! ### Pivots -/

/-- The second leg of a pivot of height `h` at the terminal `j`. -/
def bend' (j L h s : ℤ) : ℤ := if h ≤ j then s else -L * (h - j)

/-- Two pivots lower than the clip: the higher one is better. -/
theorem pivot_low (H : Bent x₀ x₁ l Λ L N g) {j h h' w w' : ℤ} {sc sc' : ℤ → ℤ} {s s' : ℤ} (hsc : ∀ x, 0 ≤ sc x ∧ sc x ≤ N) (hsc' : ∀ x, 0 ≤ sc' x ∧ sc' x ≤ N) (hs : 0 ≤ s ∧ s ≤ N) (hs' : 0 ≤ s' ∧ s' ≤ N) (hw : Tops x₀ x₁ L g h sc w) (hw' : Tops x₀ x₁ L g h' sc' w')
    (hj : l ≤ j) (hh : h < h') (hl : h' < l) : w + bend' j L h s < w' + bend' j L h' s' := by
  have a := hw.down H hsc (by omega)
  have a' := hw'.down H hsc' hl
  have m := mul_more H.L_pos.le (show 1 ≤ h' - h by omega)
  have r : L * (l - h) = L * (l - h') + L * (h' - h) := by ring
  have : N < L := by have := (H.grow l l le_rfl le_rfl H.clip.2).2; omega
  unfold bend'
  rw [if_pos (by omega), if_pos (by omega)]
  linarith

/-- Two pivots higher than the terminal: the lower one is better. -/
theorem pivot_high (H : Bent x₀ x₁ l Λ L N g) {j h h' w w' : ℤ} {sc sc' : ℤ → ℤ} {s s' : ℤ} (hsc : ∀ x, 0 ≤ sc x ∧ sc x ≤ N) (hsc' : ∀ x, 0 ≤ sc' x ∧ sc' x ≤ N) (hw : Tops x₀ x₁ L g h sc w) (hw' : Tops x₀ x₁ L g h' sc' w')
    (hj : l ≤ j) (hh : h < h') (hl : j < h) : w' + bend' j L h' s' < w + bend' j L h s := by
  obtain ⟨-, a1, a2⟩ := hw.up H hsc (by omega)
  obtain ⟨-, b1, b2⟩ := hw'.up H hsc' (by omega)
  have m := mul_more H.L_pos.le (show 1 ≤ h' - h by omega)
  have r : L * (h' - j) = L * (h - j) + L * (h' - h) := by ring
  unfold bend'
  rw [if_neg (by omega), if_neg (by omega)]
  linarith

/-- A physical pivot is better than every other one. -/
theorem pivot_some (H : Bent x₀ x₁ l Λ L N g) {j h h' w w' : ℤ} {sc sc' : ℤ → ℤ} {s s' : ℤ} (hsc : ∀ x, 0 ≤ sc x ∧ sc x ≤ N) (hsc' : ∀ x, 0 ≤ sc' x ∧ sc' x ≤ N) (hs : 0 ≤ s ∧ s ≤ N) (hs' : 0 ≤ s' ∧ s' ≤ N) (hw : Tops x₀ x₁ L g h sc w) (hw' : Tops x₀ x₁ L g h' sc' w')
    (hj : l ≤ j) (hh : l ≤ h ∧ h ≤ j) (no : ¬ (l ≤ h' ∧ h' ≤ j)) : w' + bend' j L h' s' < w + bend' j L h s := by
  obtain ⟨-, a1, a2⟩ := hw.up H hsc hh.1
  have nl : N < L := by have := (H.grow l l le_rfl le_rfl H.clip.2).2; omega
  unfold bend'
  rw [if_pos hh.2]
  by_cases c : h' < l
  · have b := hw'.down H hsc' c
    have m := mul_more H.L_pos.le (show 1 ≤ l - h' by omega)
    rw [if_pos (by omega)]
    linarith
  · have c' : j < h' := by by_contra k; exact no ⟨not_lt.1 c, not_lt.1 k⟩
    obtain ⟨-, b1, b2⟩ := hw'.up H hsc' (not_lt.1 c)
    have m := mul_more H.L_pos.le (show 1 ≤ h' - j by omega)
    rw [if_neg (by omega)]
    linarith

/-! ### From the selector to all places -/

/-- An answer about the physical places is an answer about all places, if a physical place beats every other one. -/
theorem answer_some {F M : PMat} {i j s t : ℤ} {φ : ℤ → ℤ} {phys : ℤ → Prop} (ok : ∀ z, s ≤ z → z ≤ t → (F.ok i z ∧ M.ok z j ↔ phys z)) (val : ∀ z, s ≤ z → z ≤ t → phys z → F.val i z + M.val z j = φ z)
    (h1 : ∀ z, s ≤ z → z ≤ t → phys z → ∀ y, s ≤ y → y ≤ t → ¬ phys y → ∃ x, (s ≤ x ∧ x ≤ t) ∧ phys x ∧ φ y < φ x)
    {v : ℤ × ℤ × ℤ} (hr : IsAnswer (within (offer F M i) s t) j (some v)) : IsLeast (Winners s t φ) v.2.1 ∧ IsGreatest (Winners s t φ) v.2.2 := by
  have k : s ≤ v.2.1 ∧ v.2.1 ≤ t ∧ phys v.2.1 := by
    obtain ⟨-, ⟨lw, -⟩, -⟩ := hr
    exact ⟨lw.1.1.2.1, lw.1.1.2.2, (ok _ lw.1.1.2.1 lw.1.1.2.2).1 lw.1.2⟩
  exact answer_full (k.1.trans k.2.1) ok val (fun no => absurd k.2.2 (no _ k.1 k.2.1)) h1 hr

/-- The selector finds nothing: there is no physical place. -/
theorem answer_none {F M : PMat} {i j s t : ℤ} {phys : ℤ → Prop} (ok : ∀ z, s ≤ z → z ≤ t → (F.ok i z ∧ M.ok z j ↔ phys z)) (hr : IsAnswer (within (offer F M i) s t) j none) (z : ℤ) (h1 : s ≤ z) (h2 : z ≤ t) : ¬ phys z :=
  fun c => hr z ⟨⟨trivial, h1, h2⟩, (ok z h1 h2).2 c⟩

/-- A place that beats all others is the only winner. -/
theorem only_winner {s t e : ℤ} {φ : ℤ → ℤ} (h1 : s ≤ e ∧ e ≤ t) (h2 : ∀ y, s ≤ y → y ≤ t → y ≠ e → φ y < φ e) : IsLeast (Winners s t φ) e ∧ IsGreatest (Winners s t φ) e := by
  have w : e ∈ Winners s t φ := ⟨h1, fun y a b => by
    by_cases c : y = e
    · rw [c]
    · exact (h2 y a b c).le⟩
  have u : ∀ y ∈ Winners s t φ, y = e := fun y hy => by
    by_contra c
    have := h2 y hy.1.1 hy.1.2 c; have := hy.2 e h1.1 h1.2; omega
  exact ⟨⟨w, fun y hy => (u y hy).ge⟩, ⟨w, fun y hy => (u y hy).le⟩⟩

end RangeLIS.Curve
