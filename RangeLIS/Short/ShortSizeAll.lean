import RangeLIS.Short.ShortSizeTower
import RangeLIS.Short.ShortSizeThe

/-!
# Short proof, sizes 25: the theorem for the whole curve with the numbers of all units

**Paper:** thm:main with `sec:limits`, "The size of the numbers".

**`the_sized_units`**: `the_sized` where the statement about the outermost group is `towerNum`: its own numbers, those of its units (leaf, crossing with its cells, leg and low calculation, bottom, fixed dates), and those of all groups inside.  What the kits keep comes in through `LegKit.Sized`, `LowKit.Sized`.  **`the_sized_core`**: without a statement about the kits, and without any hypothesis.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Curve.Ind (Truth Place)

/-- The statement about the outermost group, for each choice of the numbers. -/
def unitsNum (P : Pieces) (KN : ℕ → P.legKit.St → Prop) (LN : ℕ → P.lowKit.St → Prop) : GroupProp (towerOf P) := fun N _ M s => towerNum P KN LN N.h M s

/-- **In every epoch** the numbers in the outermost group are powers of the size and the date. -/
theorem units_run {P : Pieces} (H : P.std.Ok) {KN : ℕ → P.legKit.St → Prop} {LN : ℕ → P.lowKit.St → Prop} (hk : P.legKit.Sized KN) (hl : P.lowKit.Sized LN) : GroupRun (towerOf P) (unitsNum P KN LN) := by
  intro b h
  obtain ⟨e₀, ht⟩ := tower_sized H hk hl b
  refine ⟨fun j => (j + h + 3) * e₀, fun n S g hn z W hW en hχ e he m hm y j p hy hd hp k hk => ?_⟩
  have ok : (Query.lifeOf S g h n e m W).Ok W ⟨b, n, h⟩ := ⟨hW, en, ⟨rfl, z⟩, rootLife_right hW (by omega)⟩
  have cap : InCap h W (Query.lifeOf S g h n e m W) := fun D _ _ => cap_root z (by rw [← en]; exact root_pop' hW D)
  have dr : Drawn W := fun i => by rw [en]; exact hχ i
  have tm : Tame W (Query.lifeOf S g h n e m W).G := ⟨le_rfl, by show (0 : ℤ) + (0 : ℕ) ≤ _; omega, Nat.zero_le _, le_rfl, Int.natCast_nonneg _⟩
  have y2 : 2 ≤ y := by omega
  have y1 : 1 ≤ y := by omega
  have bs : base W ⟨b, n, h⟩ (Query.lifeOf S g h n e m W) ≤ y ^ (j + h + 3) := by
    have a1 : W.n + 2 ≤ y ^ (j + h + 1) := by
      rw [en]; exact hy.trans (by simpa using Nat.pow_le_pow_right y1 (by omega : 1 ≤ j + h + 1))
    have a2 : e + m ≤ y ^ (j + h + 1) := hd.trans (Nat.pow_le_pow_right y1 (by omega))
    have a3 : h ≤ y ^ (j + h + 1) := (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left y2 h)).trans (Nat.pow_le_pow_right y1 (by omega))
    have a4 : 4 * y ^ (j + h + 1) ≤ y ^ (j + h + 3) := by
      rw [show j + h + 3 = 2 + (j + h + 1) by omega, pow_add y 2]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left y2 2)
    show W.n + (e + m) + h + 2 ≤ _
    omega
  have hM : base W ⟨b, n, h⟩ (Query.lifeOf S g h n e m W) ^ e₀ ≤ y ^ p :=
    (Nat.pow_le_pow_left bs e₀).trans (by rw [← pow_mul]; exact Nat.pow_le_pow_right y1 hp)
  exact (ht n h h hn le_rfl).num W _ ok dr cap tm _ hM k hk

/-- **thm:main with the sizes of the numbers in all units.** -/
theorem the_sized_units {KN : ℕ → thePieces.legKit.St → Prop} {LN : ℕ → thePieces.lowKit.St → Prop} (hk : thePieces.legKit.Sized KN) (hl : thePieces.lowKit.Sized LN) : CurveSized theOuter (rootLive thePieces (unitsNum thePieces KN LN)) :=
  the_sized_with (units_run (P := thePieces) thePieces_ok.asked hk hl)

/-- Without a statement about the kits: no hypothesis. -/
theorem the_sized_core : CurveSized theOuter (rootLive thePieces (unitsNum thePieces (fun _ _ => True) fun _ _ => True)) :=
  the_sized_units (LegKit.Ok.sized legKit_ok) (LowKit.Ok.sized lowKit_ok)

end RangeLIS.Short
