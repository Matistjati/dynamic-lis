import RangeLIS.Short.DeskStore
import RangeLIS.Curve.OTwo

/-!
# Short proof: a term as the sweep sees it

**Paper:** `lem:sweep`, *Line 1*; `lem:steep`.

| words of the text | here |
|---|---|
| "The extended scores do not increase with the site. So with the weights `0` the least best row in an interval of rows is its first one" | `legFirst_anti`, `Drops.anti` |
| an ordinary term; a layer with at least one pivot | `plainOf`, `layerOf`: the records of the library |
| "No result is too large, by lem:steep (b)" | `far`, `far'` of `plain_fits`, `layer_fits`: an infeasible row or pivot loses against the first site.  The slope `Ω` must exceed the range of the weights and the range of heights together: `W + (h₁ - h₀) < Ω` |
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Steps
open RangeLIS.Curve
open RangeLIS.Curve.Low (Plain Layered Drops oneSlab)
open WaveLIS
open RangeLIS.BelowHalf.Meet (Mat Rising)
open RangeLIS.BelowHalf.Sel (Marks)
open Pass (Term)

variable {Z : List Point} {a b Ω W h₀ h₁ : ℤ} {mk : ℤ → Point} {t : Term} {n κ d w : ℕ} {r c : Entry}

/-- "The extended scores do not increase with the site." -/
theorem legFirst_anti (hZ : Sorted Z) (hΩ : 1 ≤ Ω) (p : ℤ) {x y : ℤ} (h : x ≤ y) : legFirst Z a mk Ω y p ≤ legFirst Z a mk Ω x p := by
  unfold legFirst
  by_cases c1 : y ≤ (mk p).2
  · rw [if_pos c1, if_pos (h.trans c1)]
    exact DynLIS.CubeBlock.K1.score_mono hZ fun z _ h1 h2 => ⟨⟨h1.1, lt_of_le_of_lt h h1.2⟩, h2⟩
  · rw [if_neg c1]
    by_cases c2 : x ≤ (mk p).2
    · rw [if_pos c2]
      have := score_pos Z (a, x) (mk p); nlinarith
    · rw [if_neg c2]; nlinarith

/-- An ordinary term. -/
def plainOf (d : ℕ) (t : Term) (r : Entry) : Plain := ⟨t.X₀, t.X₁, t.C₀, t.C₁, d, r⟩

/-- A layer with the pivots `1 … w`, of the heights `h p`. -/
def layerOf (d : ℕ) (t : Term) (w : ℤ) (h : ℤ → Steps ℤ) (r c : Entry) : Layered := ⟨t.X₀, t.X₁, t.C₀, t.C₁, 1, w, d, r, c, h⟩

/-- The term as it must be: not empty, sites not behind the ends, short; `2^d` is enough. -/
structure Fine (n d : ℕ) (t : Term) : Prop where
  sites : t.X₀ ≤ t.X₁ ∧ t.X₁ - t.X₀ ≤ n ∧ t.X₁ - t.X₀ < 2 ^ d
  ends : t.X₀ ≤ t.C₀ ∧ t.C₀ ≤ t.C₁ ∧ t.C₁ - t.C₀ ≤ n
  depth : d ≤ DynLIS.CubeOuter.lg n + 1

theorem plain_fits (hZ : Sorted Z) (hd : (Z.map Prod.snd).Nodup) (hab : a ≤ b) (hΩ : 1 ≤ Ω) (hW : W < Ω) (ht : Fine n d t) (hr : r.Reads (full t.X₀ t.X₁ t.C₀ t.C₁) (transfer Z a b Ω) κ) :
    (plainOf d t r).Fits (transfer Z a b Ω) n κ W where
  slab := ⟨⟨le_rfl, by simp [plainOf, Plain.slab, oneSlab]⟩, ht.sites, ht.ends.2, ht.depth⟩
  first := ht.ends.1
  drops :=
    { one := ⟨rfl, rfl⟩
      reads := hr
      rising := (steep_a_order hZ hd hΩ t.X₀ t.X₁ t.C₀ t.C₁ hab (marks_ends hab t.C₀ t.C₁)).1
      anti := fun x y p _ _ h => legFirst_anti (a := a) (mk := fun z => (b, z)) hZ hΩ p h }
  far x j f h := by
    have f : (t.X₀ ≤ x ∧ x ≤ t.X₁) ∧ t.C₀ ≤ j ∧ j ≤ t.C₁ := feas_full.1 f
    have e := ht.ends
    show transfer Z a b Ω x j + W < transfer Z a b Ω t.X₀ j
    have p := score_pos Z (a, t.X₀) (b, j)
    unfold transfer
    rw [if_neg (by omega), if_pos (by omega)]; nlinarith

theorem layer_fits {W : ℤ} (hZ : Sorted Z) (hd : (Z.map Prod.snd).Nodup) (hab : a ≤ b) (hΩ : W + (h₁ - h₀) < Ω) (hW : 0 ≤ W) (ht : Fine n d t) (hh : h₀ ≤ t.X₀) (hw : 1 ≤ w ∧ w ≤ n)
    (hm : Marks a b 1 w mk) (up : ∀ p q : ℤ, 1 ≤ p → p ≤ q → q ≤ w → (mk p).2 ≤ (mk q).2) (hin : ∀ p : ℤ, 1 ≤ p → p ≤ w → t.X₀ ≤ (mk p).2 ∧ (mk p).2 ≤ h₁) {h : ℤ → Steps ℤ} (hh' : ∀ p : ℤ, 1 ≤ p → p ≤ w → (h p).val = (mk p).2 ∧ (h p).cost ≤ κ)
    (hr : r.Reads (full t.X₀ t.X₁ 1 w) (legFirst Z a mk Ω) κ) (hc : c.Reads (full 1 w t.C₀ t.C₁) (legSecond Z b mk Ω) κ) :
    (layerOf d t w h r c).Fits (legFirst Z a mk Ω) (legSecond Z b mk Ω) (fun p => (mk p).2) n κ W := by
  have in1 := hin 1 le_rfl (by omega)
  have o1 : 1 ≤ Ω := by omega
  obtain ⟨-, o2, o3, -⟩ := steep_a_order hZ hd o1 t.X₀ t.X₁ t.C₀ t.C₁ hab hm
  refine { slab := ⟨⟨le_rfl, by simp [layerOf, Layered.slab, oneSlab]⟩, ht.sites, ⟨by show (1 : ℤ) ≤ w; omega, by show (w : ℤ) - 1 ≤ n; omega⟩, ht.depth⟩, ends := ht.ends,
           drops := ⟨⟨rfl, rfl⟩, hr, o2, fun x y p _ _ h => legFirst_anti hZ o1 p h⟩, reads := hc, rising := o3, heights := hh', order := up, low := fun p h1 h2 => (hin p h1 h2).1, far := ?_, far' := ?_ }
  · intro x p f h
    have f : (t.X₀ ≤ x ∧ x ≤ t.X₁) ∧ 1 ≤ p ∧ p ≤ (w : ℤ) := feas_full.1 f
    have i := hin p f.2.1 f.2.2
    have e := score_pos Z (a, t.X₀) (mk p)
    show legFirst Z a mk Ω x p + W < legFirst Z a mk Ω t.X₀ p
    unfold legFirst
    rw [if_neg (by omega), if_pos i.1]; nlinarith
  · intro p q j f g h h'
    have f : (1 ≤ p ∧ p ≤ (w : ℤ)) ∧ t.C₀ ≤ j ∧ j ≤ t.C₁ := feas_full.1 f
    have g : (1 ≤ q ∧ q ≤ (w : ℤ)) ∧ t.C₀ ≤ j ∧ j ≤ t.C₁ := feas_full.1 g
    have ip := hin p f.1.1 f.1.2
    have iq := hin q g.1.1 g.1.2
    show legFirst Z a mk Ω t.X₀ q + W + legSecond Z b mk Ω q j < legFirst Z a mk Ω t.X₀ p + legSecond Z b mk Ω p j
    have e1 := score_pos Z (a, t.X₀) (mk p)
    have e2 := score_pos Z (mk p) (b, j)
    have e3 := score_heights hZ hd (u := (a, t.X₀)) (v := mk q) iq.1
    unfold legFirst legSecond
    rw [if_pos ip.1, if_pos iq.1, if_pos h, if_neg (not_le.2 h')]
    dsimp only at e3
    nlinarith

end RangeLIS.Short
