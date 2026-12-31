module

public import RangeLIS.CubeBlock.StripBuild

/-!
# The transfer matrix of one strip under point changes (`stripGood`)

The main theorem. The state `stripOps` keeps is the grid, how the two cuts are read, and the tree of `StripTree.lean` on the positions
`(0, X]`; so the root holds the kernel of the whole strip. `build` is `stat_cells` and `buildT_spec`, `read` is `kread_spec` at the root, `toggle` is
`togT_spec` for the bound `h = lis Z + 1` on the height before and after the change.

Hypotheses: a counted store of cells (`DomGood`, `Store*.lean`) and what one point changes in a transfer matrix (`ToggleStmt`, `Cuts*.lean`). The statements of
`Grid*.lean` are theorems of `Grid*.lean` and are used as such.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock

open DynLIS.CubeOuter RangeLIS RangeLIS.Steps WaveLIS DirectLIS

namespace K6

variable {X Y : ℤ} {P Q : ℤ → ℤ} {κ n : ℕ} {z : Point} {p q : Eye} {Z Z' : Grid}
variable {δ : Type} {O : DomOps δ} {invD : ℕ → δ → (ℤ → ℤ → ℤ) → Prop} {D : Price}

/-- What the state of `stripOps` satisfies when it stands for the points `Z`. -/
structure SInv (invD : ℕ → δ → (ℤ → ℤ → ℤ) → Prop) (n κ : ℕ) (X Y : ℤ) (P Q : ℤ → ℤ) (S : Strip δ) (Z : Grid) : Prop where
  en : S.n = n
  eX : S.X = X
  eY : S.Y = Y
  hp : Reads P S.p κ
  hq : Reads Q S.q κ
  hZ : InGrid X Y Z
  wi : between P Q Z = Z
  tree : TInv invD n X Y P Q S.tree 0 X Z

theorem pts_all (hZ : InGrid X Y Z) : pts 0 X Z = Z :=
  List.filter_eq_self.2 fun z hz => decide_eq_true (by have := hZ.box z hz; exact ⟨by omega, this.2.1⟩)

theorem within_of (h : between P Q Z = Z) : ∀ z ∈ Z, Past P z ∧ ¬ Past Q z := fun z hz => by
  rw [← h] at hz; exact (K1.mem_between.1 hz).2

theorem score_all (hZ : InGrid X Y Z) : score Z (0, 0) (X, Y) = lis (Z.map Prod.snd) := by
  unfold score
  rw [List.filter_eq_self.2 fun z hz => ?_]
  have := hZ.box z hz
  unfold WaveLIS.interior
  exact decide_eq_true ⟨by simp only; omega, by simp only; omega, this.2.1, this.2.2.2⟩

/-- The height changes by at most one. -/
theorem lis_flip (hZ : InGrid X Y Z) (hZ' : InGrid X Y Z') (hf : Flip Z Z' z) : lis (Z'.map Prod.snd) ≤ lis (Z.map Prod.snd) + 1 := by
  rcases hf with ⟨-, -, e⟩ | ⟨-, e⟩
  · have := score_erase_unit hZ'.sorted z (0, 0) (X, Y)
    rw [← e, score_all hZ, score_all hZ'] at this
    exact_mod_cast this
  · have : lis (Z'.map Prod.snd) ≤ lis (Z.map Prod.snd) := by rw [e]; exact DynLIS.lis_mono (List.erase_sublist.map _)
    omega

/-- What a build costs for each point, and a change for each step of the height. -/
def cAll (D : Price) (n κ : ℕ) : ℕ := lg n + 2 + cStat n κ * (lg n + 1) + cStat n κ + cBuild D n κ * (lg n + 1)
def cOne (D : Price) (n κ : ℕ) : ℕ := (1 + 4 * D.unit n 0 + 4 * cKer D n κ) * (lg n + 1)

def price (D : Price) : {R : Price // ∀ n κ, cAll D n κ + cRead D n κ + cOne D n κ ≤ R.unit n κ} := by
  have read : K3.Cheap (cRead D) := by unfold cRead; cheap
  have entry : K3.Cheap cEntry := by unfold cEntry; cheap
  have side : K3.Cheap (cSide D) := by unfold cSide; cheap
  have edge : K3.Cheap cEdge := by unfold cEdge; cheap
  have patch : K3.Cheap (cPatch D) := by unfold cPatch; cheap
  have two : K3.Cheap fun n κ => cEdge n (2 * κ) := edge.comp (g := fun _ κ => 2 * κ) (by cheap)
  have node : K3.Cheap (cNode D) := ((entry.comp read).add (entry.comp read)).add read |>.mono fun n κ => by unfold cNode; omega
  have c5 : K3.Cheap fun n κ => cPatch D n (cNode D n κ) := patch.comp node
  have s2 : K3.Cheap fun n κ => cSide D n (cRead D n κ) := side.comp read
  have ker : K3.Cheap (cKer D) := by
    have e : K3.Cheap fun n κ => 6 * (lg n * (κ + 1) + 1) := by cheap
    exact (e.add ((K3.Cheap.const 2).mul' s2)).add ((K3.Cheap.const 5).mul' c5)
  have own : K3.Cheap cOwn := by
    have e : K3.Cheap fun n _ => 5 * (16 * lg n + 26) + 9 := by cheap
    exact (((K3.Cheap.const 4).mul' two).add e).mono fun n κ => by unfold cOwn; omega
  have stat : K3.Cheap cStat := by
    have e : K3.Cheap fun n κ => 2 * ((lg n + 1) * (2 * (2 * (2 * κ)) + 1)) + 1 := by cheap
    exact ((((K3.Cheap.const 2).mul' own).add ((K3.Cheap.const 2).mul' two)).add e).mono fun n κ => by unfold cStat; omega
  have lg1 : K3.Cheap fun n _ => lg n + 1 := by cheap
  have lg2 : K3.Cheap fun n _ => lg n + 2 := by cheap
  have fill : K3.Cheap (cFill D) := by
    have e : K3.Cheap fun n κ => 1 + 2 * κ + 2 * D.unit n 0 := by cheap
    exact (e.add edge).mono fun n κ => by unfold cFill; omega
  have kerB : K3.Cheap (cKerB D) := by
    have e : K3.Cheap fun n _ => D.unit n 0 + 1 := by cheap
    exact (((stat.mul lg2).add e).add ((K3.Cheap.const 2).mul' fill)).mono fun n κ => by unfold cKerB; omega
  have build : K3.Cheap (cBuild D) := ((K3.Cheap.const 4).mul' kerB).add (K3.Cheap.const 6)
  have all : K3.Cheap (cAll D) := ((lg2.add (stat.mul lg1)).add stat).add (build.mul lg1)
  have one : K3.Cheap (cOne D) := by
    have e : K3.Cheap fun n _ => 1 + 4 * D.unit n 0 := by cheap
    exact (e.add ((K3.Cheap.const 4).mul' ker)).mul lg1
  exact (all.add read).add one

theorem build_ok (hO : DomGood O invD D) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hn : X + Y ≤ n) (hP : IsCut X Y P) (hQ : IsCut X Y Q) (PQ : Under X Y P Q)
    (hp : Reads P p κ) (hq : Reads Q q κ) (hZ : InGrid X Y Z) (wi : between P Q Z = Z) : let o := (stripOps O).build n X Y p q Z
      SInv invD n κ X Y P Q o.val.1 Z ∧ IsCells X Y P Q Z o.val.2 ∧ o.cost ≤ cAll D n κ * (Z.length + 1) := by
  have small := K3.lt_two_pow_lg n
  obtain ⟨b1, b2⟩ := bits_spec n
  obtain ⟨b3, b4⟩ := b2 (lg n) (by omega)
  have pow : (n : ℤ) ≤ 2 ^ lg n := by exact_mod_cast (by omega : n ≤ 2 ^ lg n)
  have hB : X + Y ≤ 2 ^ (bits n).val := hn.trans (by exact_mod_cast b1.le)
  obtain ⟨s1, -, s3⟩ := stat_cells hP hQ PQ hX hY hn hp hq hB b3 hZ (within_of wi)
  obtain ⟨t1, t2⟩ := buildT_spec (O := O) hO hP hQ PQ hX hY hn hp hq hB b3 (lg n) 0 X Z (by omega) hZ fun z hz => by
    have := hZ.box z hz; exact ⟨within_of wi z hz, by omega, this.2.1⟩
  refine ⟨⟨rfl, rfl, rfl, hp, hq, hZ, wi, t1⟩, s1, ?_⟩
  simp only [stripOps, cost_bind, cost_pure]
  unfold cAll
  generalize Z.length = m at *
  have e : (lg n + 2 + cStat n κ * (lg n + 1) + cStat n κ + cBuild D n κ * (lg n + 1)) * (m + 1) = (lg n + 2) * m + (lg n + 2) +
      cStat n κ * (m * (lg n + 1) + 1) + cStat n κ * (m + (lg n + 1)) + cBuild D n κ * (m * (lg n + 1)) + cBuild D n κ * (lg n + 1) := by ring
  rw [e]; omega

theorem toggle_ok (hO : DomGood O invD D) (tog : ToggleStmt) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hn : X + Y ≤ n) (hP : IsCut X Y P) (hQ : IsCut X Y Q)
    (PQ : Under X Y P Q) {S : Strip δ} (hS : SInv invD n κ X Y P Q S Z) (hf : Flip Z Z' z) (hZ' : InGrid X Y Z') (past : Past P z)
    (npast : ¬ Past Q z) : let o := (stripOps O).toggle S z
      SInv invD n κ X Y P Q o.val.1 Z' ∧ IsMoves X Y P Q Z Z' o.val.2.1 ∧ IsBox X Y P Q Z' z o.val.2.2 ∧
        o.cost ≤ cOne D n κ * (lis (Z.map Prod.snd) + 2) := by
  obtain ⟨en, eX, eY, hp, hq, hZ, wi, tree⟩ := hS
  obtain ⟨n₀, X₀, Y₀, p, q, T⟩ := S
  simp only at en eX eY hp hq tree
  subst en eX eY
  have bz : 1 ≤ z.1 ∧ z.1 ≤ X₀ := by
    rcases hf with g | g
    · have := hZ'.box z g.2.1; exact ⟨this.1, this.2.1⟩
    · have := hZ.box z g.1; exact ⟨this.1, this.2.1⟩
  have wi' : between P Q Z' = Z' := between_self fun w hw => by
    by_cases e : w = z
    · rw [e]; exact ⟨past, npast⟩
    · refine within_of wi w ?_
      rcases hf with g | g
      · rw [g.2.2]; exact (List.mem_erase_of_ne e).2 hw
      · rw [g.2] at hw; exact List.mem_of_mem_erase hw
  have low : lis (Z.map Prod.snd) + 1 ≤ n₀ + 2 := by
    have a := DynLIS.lis_le_length (Z.map Prod.snd)
    have b := len_le hZ hX
    rw [List.length_map] at a; omega
  have pow : (n₀ : ℤ) ≤ 2 ^ lg n₀ := by have := K3.lt_two_pow_lg n₀; exact_mod_cast (by omega : n₀ ≤ 2 ^ lg n₀)
  obtain ⟨t1, t2, t3, t4⟩ := togT_spec (O := O) (h := lis (Z.map Prod.snd) + 1)
    ⟨hX, hY, hn, hP, hQ, PQ, hp, hq, hZ, hZ', hf, past, npast, Nat.le_succ _, lis_flip hZ hZ' hf⟩ hO tog low (lg n₀) 0 X₀ T (by omega)
    (by omega) bz.2 tree
  rw [pts_all hZ, pts_all hZ'] at t2
  rw [pts_all hZ'] at t3
  refine ⟨⟨rfl, rfl, rfl, hp, hq, hZ', wi', t1⟩, t2, t3, ?_⟩
  simp only [stripOps, cost_bind, cost_pure, Nat.add_zero]
  refine t4.trans ?_
  unfold cTog cOne
  generalize lis (Z.map Prod.snd) = h
  rw [Nat.mul_right_comm]
  refine Nat.mul_le_mul_right _ ?_
  have := Nat.le_mul_of_pos_right (1 + 4 * D.unit n₀ 0) (show 0 < h + 2 by omega)
  have e : (1 + 4 * D.unit n₀ 0 + 4 * cKer D n₀ κ) * (h + 2) = (1 + 4 * D.unit n₀ 0) * (h + 2) + 4 * (cKer D n₀ κ * (h + 1 + 1)) := by ring
  rw [e]; omega

end K6

open K6 in
/-- The invariant of `stripOps`. -/
def stripInv {δ : Type} (invD : ℕ → δ → (ℤ → ℤ → ℤ) → Prop) (n κ : ℕ) (X Y : ℤ) (P Q : ℤ → ℤ) (S : Strip δ) (Z : Grid) : Prop :=
  SInv invD n κ X Y P Q S Z

open K6 in
/-- **Part 5.** The kernel of a strip is built in `Õ(1)` steps a point, and brought up to date in `Õ(1)` steps for each unit of its height, with the
list of the cells that moved and of the new cells at the box of the point. -/
def stripGood {δ : Type} {O : DomOps δ} {invD : ℕ → δ → (ℤ → ℤ → ℤ) → Prop} {D : Price} (hO : DomGood O invD D) (tog : ToggleStmt) :
    {R : Price // StripGood (stripOps O) (stripInv invD) R} := by
  obtain ⟨R, hR⟩ := price D
  refine ⟨R, fun n κ X Y P Q hX hY hn hP hQ PQ => ⟨fun p q Z hp hq hZ wi => ?_, fun S Z hS => ⟨fun s t hs ht => ?_, ?_⟩⟩⟩
  · obtain ⟨a, b, c⟩ := build_ok (O := O) hO hX hY hn hP hQ PQ hp hq hZ wi
    exact ⟨a, b, c.trans (Nat.mul_le_mul_right _ (by have := hR n κ; omega))⟩
  · obtain ⟨a, b⟩ := kread_spec hO hn hX hY hS.hp hS.hq hS.tree.ker.1 hs ht
    rw [pts_all hS.hZ] at a
    exact ⟨a, b.trans (by have := hR n κ; unfold cRead at this; omega)⟩
  · intro Z' z hf hg past npast
    have hZ' : InGrid X Y Z' := by
      by_cases m : z ∈ Z
      · rcases hf with g | g
        · exact absurd m g.1
        · have h := hS.hZ
          rw [g.2]
          exact ⟨h.sorted.sublist List.erase_sublist, h.keys.sublist (List.erase_sublist.map _), fun w hw => h.box w (List.mem_of_mem_erase hw)⟩
      · rwa [ite_eq_right m] at hg
    obtain ⟨a, b, c, d⟩ := toggle_ok (O := O) hO tog hX hY hn hP hQ PQ hS hf hZ' past npast
    exact ⟨a, b, c, d.trans (Nat.mul_le_mul_right _ (by have := hR n κ; omega))⟩

end DynLIS.CubeBlock
