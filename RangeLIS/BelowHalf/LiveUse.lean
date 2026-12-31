module

public import RangeLIS.BelowHalf.LiveFinal
public import RangeLIS.BelowHalf.OrderMask
public import RangeLIS.BelowHalf.SelContracts

/-!
# Part 5: where the hypotheses of `LiveGood` come from

* `matrix_reads`: from the two directories of a mask (part 3, `DirReads`, given by `maskGood`) the event of one maximum, after two searches (`Event.clip`).
* `Seed.base`, `base_good`: from the cold selector of part 4 (`Seed.Good`, the conclusion of `ColdGood`) the four initial functions. No other reader is needed.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Dual

open Steps Store
open _root_.RangeLIS.BelowHalf.Ord (clampI)
open Meet (Shape Mat Rising Top Wins Sits Edit MaskEnds Up)
open DynLIS.CubeOuter (Price)

/-- **The event of one maximum, from the directories of the mask `A`**: its rows and arguments only. -/
theorem matrix_reads {P : Price} (hP : ClipGood P) {B : Base} {n κ k : ℕ} {S : Shape} (F : Fr B n κ S) (up : Bool) {D : Mask} {A : ℤ → ℤ → Prop}
    {L U L' U' : ℤ} {a b a' b' : ℤ → ℤ} (h1 : DirReads n k L U D.rows A a b) (h2 : DirReads n k L' U' D.cols (fun x z => A z x) a' b')
    (r1 : -n ≤ B.lo) (r2 : B.hi ≤ n) (r3 : -n ≤ B.x0) (r4 : B.x1 ≤ n) : let K := Event.clip B D;
    K.cost ≤ 2 * P.unit n k ∧ (Event.matrix up D K.val.1 K.val.2).Reads (P.unit n k) S (fun z x => A z x ∧ (B.lo ≤ z ∧ z ≤ B.hi) ∧ B.x0 ≤ x ∧ x ≤ B.x1)
      (fun z => clampI B.x0 B.x1 (a z)) fun z => clampI B.x0 B.x1 (b z) := by
  obtain ⟨c1, c2, c3⟩ := hP n k L U D.rows A a b B.lo B.hi B.x0 B.x1 h1 r1 F.some r2 F.wide
  obtain ⟨d1, d2, d3⟩ := hP n k L' U' D.cols _ a' b' B.x0 B.x1 B.lo B.hi h2 r3 F.wide r4 F.some
  refine ⟨by simp only [Event.clip, cost_bind, cost_pure]; omega, ?_⟩
  have e := h1.is_ends.clamp B.x0 B.x1
  have e' := h2.is_ends.clamp B.lo B.hi
  refine ⟨⟨fun z hz x => ?_, fun z _ => e.le z, fun _ _ _ _ h => e.lower h, fun _ _ _ _ h => e.upper h⟩, fun z hz => ?_, fun x hx => ?_, fun x y hx hy h => ?_, fun l h => ?_⟩
  · rw [← e.mem z x]; have := F.row.1 hz; tauto
  · obtain ⟨g1, g2⟩ := F.row.1 hz
    obtain ⟨g3, g4, -⟩ := c2 z g1 g2
    exact ⟨g3, g4⟩
  · obtain ⟨g1, g2⟩ := F.col.1 hx
    obtain ⟨-, g4, g5⟩ := d2 x g1 g2
    exact ⟨fun z => Iff.trans (by tauto) (g5 z), g4⟩
  · obtain ⟨g1, g2⟩ := F.col.1 hx
    obtain ⟨g3, g4⟩ := F.col.1 hy
    have i1 := (d2 x g1 g2).1
    have i2 := (d2 y g3 g4).1
    simp only [Event.matrix, Event.clip, val_bind, val_pure]
    rw [i1, i2]
    exact ⟨e'.lower h, e'.upper h⟩
  · exact c3 l h

/-- The readers of one name of the cold selector as the initial functions of a live maximum. `x0` is the begin of its first site. -/
def base (s : Sel.Seed) (S : Sel.Src) (B : Sel.Frame) (T : Sel.Tree) (x0 : ℤ) : Base :=
  ⟨s.lo, s.hi, x0, B.x1, S.adm, s.coldB S, s.coldG S B T, s.coldU S B T, s.coldGap S B T⟩

/-- `Seed.make` returns a name with at least one site. (Not said in `ColdGood`.) -/
theorem make_some {S : Sel.Src} {B : Sel.Frame} {i c : ℤ} {s : Sel.Seed} (h : (Sel.Seed.make S B i c).val = some s) : s.lo ≤ s.hi := by
  simp only [Sel.Seed.make, val_bind, val_pure] at h
  split_ifs at h with h'
  obtain rfl := Option.some.inj h
  exact h'

/-- **The cold selector gives all that a live maximum starts from.** -/
theorem base_good {s : Sel.Seed} {S : Sel.Src} {B : Sel.Frame} {T : Sel.Tree} {M : Ord.PMat} {ad b G g u : ℤ → ℤ} {κ : ℕ} (H : s.Good S B T M ad b κ G g u)
    (hs : s.lo ≤ s.hi) (ha : ∀ z, s.lo ≤ z → z ≤ s.hi → (S.adm z).val = ad z ∧ (S.adm z).cost ≤ κ) :
    (base s S B T (ad s.lo)).Good κ (s.shape B ad) M.val b G g u where
  shape := rfl
  some := hs
  begins := rfl
  good := H.shape
  adm z hz := ha z hz.1 (Int.lt_add_one_iff.1 hz.2)
  rising := H.rising
  top := H.top
  coldB := H.coldB
  coldG := H.coldG
  coldU := H.coldU
  coldZ := H.coldGap
  gap := H.gap
  sit z hz := (H.wit z hz.1 (Int.lt_add_one_iff.1 hz.2)).1
  up := H.up

end RangeLIS.BelowHalf.Dual
