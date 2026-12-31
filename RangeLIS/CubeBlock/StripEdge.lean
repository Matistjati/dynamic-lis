module

public import RangeLIS.CubeBlock.StripStat
public import RangeLIS.CubeBlock.StripTree

/-!
# Edges by their label, and the cells of one point

Each position `1 … X` and each key `1 … Y` is the label of exactly one edge of a cut; binary searches find it (`edgeX_spec`,
`edgeY_spec`, `twin_spec`). `ids` lists the pairs of edges with equal labels, for the labels of a list of points (`ids_spec`). `HasCells` says that
a list is the kernel of two cuts on the rows with a label in `L`; `oneCells_spec` is the kernel of one point.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock.K6

open DynLIS.CubeOuter RangeLIS RangeLIS.Steps WaveLIS DirectLIS
open K3 (first)

variable {X Y : ℤ} {P Q : ℤ → ℤ} {κ n : ℕ} {z : Point} {p q : Eye} {Z : Grid}

/-! ### Edges and labels -/

theorem label_inj (hP : IsCut X Y P) {e e' : ℤ} (he : IsE X Y e) (he' : IsE X Y e') (h : label P e = label P e') : e = e' := by
  wlog lt : e < e' generalizing e e' with W
  · rcases lt_trichotomy e e' with g | g | g
    · exact W he he' h g
    · exact g
    · exact (W he' he h.symm g).symm
  have a := K1.IsCut.anti hP (s := e + 1) (t := e') (by have := he.1; omega) (by omega) he'.2.le
  have b := K1.IsCut.mono hP (s := e + 1) (t := e') (by have := he.1; omega) (by omega) he'.2.le
  have c := hP.step e he.1 he.2
  have d := hP.step e' he'.1 he'.2
  unfold label at h
  split_ifs at h <;> simp only [Prod.mk.injEq, true_and, reduceCtorEq, false_and] at h <;> omega

def cEdge (n κ : ℕ) : ℕ := lg n * (κ + 1) + 1

theorem edgeX_spec (hP : IsCut X Y P) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hn : X + Y ≤ n) (hp : Reads P p κ) {x : ℤ} (h1 : 1 ≤ x) (h2 : x ≤ X) :
    IsE X Y (edgeX X Y p x).val ∧ label P (edgeX X Y p x).val = (false, x) ∧ (edgeX X Y p x).cost ≤ cEdge n κ := by
  let t : ℤ → Run Bool := fun s => do let a ← p (s + 1); return decide (a < x)
  have tv : ∀ s, (t s).val = true ↔ P (s + 1) < x := fun s => by simp [t, (hp (s + 1)).1]
  have up : K3.Up (-X) (Y - 1) t := fun i j a b c g => by
    rw [tv] at g ⊢; exact (K1.IsCut.anti hP (by omega) (by omega) (by omega)).trans_lt g
  have xy : 1 ≤ X + Y := by omega
  have iff : ∀ s, IsE X Y s → (P (s + 1) < x ↔ (edgeX X Y p x).val ≤ s) := fun s hs =>
    (tv s).symm.trans (K3.first_iff up hs.1 (by have := hs.2; omega))
  have rg : -X ≤ (edgeX X Y p x).val ∧ (edgeX X Y p x).val ≤ Y - 1 + 1 := K3.first_range t (by omega)
  have cost : (edgeX X Y p x).cost ≤ cEdge n κ := K3.first_cost_le (by omega) fun i _ _ => by simpa [t] using (hp (i + 1)).2
  generalize (edgeX X Y p x).val = e at *
  have last := (iff (Y - 1) ⟨by omega, by omega⟩).1 (by rw [show Y - 1 + 1 = Y by ring, hP.last]; omega)
  have he : IsE X Y e := ⟨rg.1, by omega⟩
  have a := (iff e he).2 le_rfl
  have b : x ≤ P e := by
    rcases eq_or_lt_of_le rg.1 with g | g
    · rw [← g, hP.first]; exact h2
    · have := iff (e - 1) ⟨by omega, by omega⟩
      rw [show e - 1 + 1 = e by ring] at this
      by_contra c; exact absurd (this.1 (by omega)) (by omega)
  have c := hP.step e he.1 he.2
  refine ⟨he, ?_, cost⟩
  unfold label
  rw [ite_eq_left (by omega), show P e = x by omega]

theorem edgeY_spec (hP : IsCut X Y P) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hn : X + Y ≤ n) (hp : Reads P p κ) {y : ℤ} (h1 : 1 ≤ y) (h2 : y ≤ Y) :
    IsE X Y (edgeY X Y p y).val ∧ label P (edgeY X Y p y).val = (true, y) ∧ (edgeY X Y p y).cost ≤ cEdge n κ := by
  let t : ℤ → Run Bool := fun s => do let a ← p (s + 1); return decide (y ≤ a + s + 1)
  have tv : ∀ s, (t s).val = true ↔ y ≤ P (s + 1) + (s + 1) := fun s => by simp [t, (hp (s + 1)).1, add_assoc]
  have up : K3.Up (-X) (Y - 1) t := fun i j a b c g => by
    rw [tv] at g ⊢; exact g.trans (K1.IsCut.mono hP (by omega) (by omega) (by omega))
  have iff : ∀ s, IsE X Y s → (y ≤ P (s + 1) + (s + 1) ↔ (edgeY X Y p y).val ≤ s) := fun s hs =>
    (tv s).symm.trans (K3.first_iff up hs.1 (by have := hs.2; omega))
  have rg : -X ≤ (edgeY X Y p y).val ∧ (edgeY X Y p y).val ≤ Y - 1 + 1 := K3.first_range t (by omega)
  have cost : (edgeY X Y p y).cost ≤ cEdge n κ := K3.first_cost_le (by omega) fun i _ _ => by simpa [t] using (hp (i + 1)).2
  generalize (edgeY X Y p y).val = e at *
  have last := (iff (Y - 1) ⟨by omega, by omega⟩).1 (by rw [show Y - 1 + 1 = Y by ring, hP.last]; omega)
  have he : IsE X Y e := ⟨rg.1, by omega⟩
  have a := (iff e he).2 le_rfl
  have b : P e + e < y := by
    rcases eq_or_lt_of_le rg.1 with g | g
    · rw [← g, hP.first]; omega
    · have := iff (e - 1) ⟨by omega, by omega⟩
      rw [show e - 1 + 1 = e by ring] at this
      by_contra c; exact absurd (this.1 (by omega)) (by omega)
  have c := hP.step e he.1 he.2
  refine ⟨he, ?_, cost⟩
  unfold label
  rw [ite_eq_right (by omega), show P e + e + 1 = y by omega]

theorem twin_spec (hP : IsCut X Y P) (hQ : IsCut X Y Q) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hn : X + Y ≤ n) (hp : Reads P p κ) (hq : Reads Q q κ) {e : ℤ}
    (he : IsE X Y e) : IsE X Y (twin X Y p q e).val ∧ label P e = label Q (twin X Y p q e).val ∧ (twin X Y p q e).cost ≤ 2 * κ + cEdge n κ := by
  have a := K1.IsCut.box hP (s := e) ⟨he.1, he.2.le⟩
  have b := K1.IsCut.box hP (s := e + 1) ⟨by have := he.1; omega, he.2⟩
  have c := hP.step e he.1 he.2
  have r1 := hp e; have r2 := hp (e + 1)
  unfold twin
  simp only [val_bind, cost_bind, r1.1, r2.1]
  by_cases g : P (e + 1) < P e
  · obtain ⟨s1, s2, s3⟩ := edgeX_spec hQ hX hY hn hq (x := P e) (by omega) (by omega)
    simp only [ite_eq_left g]
    exact ⟨s1, by rw [s2, label, ite_eq_left g], by have := r1.2; have := r2.2; omega⟩
  · obtain ⟨s1, s2, s3⟩ := edgeY_spec hQ hX hY hn hq (y := P e + e + 1) (by omega) (by omega)
    simp only [ite_eq_right g]
    exact ⟨s1, by rw [s2, label, ite_eq_right g], by have := r1.2; have := r2.2; omega⟩

/-! ### Equal labels -/

theorem mem_labels_cons {l : Bool × ℤ} : l ∈ labels (z :: Z) ↔ (l = (false, z.1) ∨ l = (true, z.2)) ∨ l ∈ labels Z := by
  rw [K1.mem_labels, K1.mem_labels]; simp only [List.mem_cons]
  constructor
  · rintro ⟨w, rfl | h, g⟩
    · exact Or.inl g
    · exact Or.inr ⟨w, h, g⟩
  · rintro (g | ⟨w, h, g⟩)
    · exact ⟨z, Or.inl rfl, g⟩
    · exact ⟨w, Or.inr h, g⟩

theorem ids_spec (hP : IsCut X Y P) (hQ : IsCut X Y Q) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hn : X + Y ≤ n) (hp : Reads P p κ) (hq : Reads Q q κ) :
    ∀ Z : List Point, InGrid X Y Z → (ids X Y p q Z).val.Nodup ∧ (∀ e c, (e, c) ∈ (ids X Y p q Z).val ↔
      IsE X Y e ∧ IsE X Y c ∧ label P e ∈ labels Z ∧ label P e = label Q c) ∧ (ids X Y p q Z).val.length = 2 * Z.length ∧
      (ids X Y p q Z).cost ≤ Z.length * (4 * cEdge n κ + 1) + 1 := by
  intro Z
  induction Z with
  | nil => intro _; simp [ids, labels]
  | cons z Z ih =>
    intro hZ
    have bz := hZ.box z (by simp)
    have hs := List.pairwise_cons.1 hZ.sorted
    have hk := List.nodup_cons.1 (by simpa using hZ.keys : (z.2 :: Z.map Prod.snd).Nodup)
    have hZ' : InGrid X Y Z := ⟨hs.2, hk.2, fun w hw => hZ.box w (by simp [hw])⟩
    obtain ⟨i1, i2, i3, i4⟩ := ih hZ'
    have n1 : (false, z.1) ∉ labels Z := fun h => by
      obtain ⟨w, hw, g | g⟩ := K1.mem_labels.1 h
      · have := hs.1 w hw; simp only [Prod.mk.injEq, true_and] at g; omega
      · simp at g
    have n2 : (true, z.2) ∉ labels Z := fun h => by
      obtain ⟨w, hw, g | g⟩ := K1.mem_labels.1 h
      · simp at g
      · simp only [Prod.mk.injEq, true_and] at g
        exact hk.1 (List.mem_map.2 ⟨w, hw, g.symm⟩)
    obtain ⟨a1, a2, a3⟩ := edgeX_spec hP hX hY hn hp bz.1 bz.2.1
    obtain ⟨b1, b2, b3⟩ := edgeX_spec hQ hX hY hn hq bz.1 bz.2.1
    obtain ⟨c1, c2, c3⟩ := edgeY_spec hP hX hY hn hp bz.2.2.1 bz.2.2.2
    obtain ⟨d1, d2, d3⟩ := edgeY_spec hQ hX hY hn hq bz.2.2.1 bz.2.2.2
    simp only [ids, val_bind, val_pure, cost_bind, cost_tick, cost_pure]
    generalize (edgeX X Y p z.1).val = e at *
    generalize (edgeX X Y q z.1).val = c at *
    generalize (edgeY X Y p z.2).val = e' at *
    generalize (edgeY X Y q z.2).val = c' at *
    refine ⟨List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨?_, i1⟩⟩, fun x y => ?_, ?_, ?_⟩
    · rw [List.mem_cons, i2, a2]
      rintro (g | g)
      · simp only [Prod.mk.injEq] at g; rw [g.1, c2] at a2; simp at a2
      · exact n1 g.2.2.1
    · rw [i2, c2]; exact fun g => n2 g.2.2.1
    · rw [List.mem_cons, List.mem_cons, i2, mem_labels_cons]
      simp only [Prod.mk.injEq]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨g1, g2, g3, g4⟩)
        · exact ⟨a1, b1, Or.inl (Or.inl a2), a2.trans b2.symm⟩
        · exact ⟨c1, d1, Or.inl (Or.inr c2), c2.trans d2.symm⟩
        · exact ⟨g1, g2, Or.inr g3, g4⟩
      · rintro ⟨g1, g2, (g3 | g3) | g3, g4⟩
        · exact Or.inl ⟨label_inj hP g1 a1 (g3.trans a2.symm), label_inj hQ g2 b1 (g4.symm.trans (g3.trans b2.symm))⟩
        · exact Or.inr (Or.inl ⟨label_inj hP g1 c1 (g3.trans c2.symm), label_inj hQ g2 d1 (g4.symm.trans (g3.trans d2.symm))⟩)
        · exact Or.inr (Or.inr ⟨g1, g2, g3, g4⟩)
    · simp only [List.length_cons, i3]; ring
    · rw [List.length_cons, Nat.succ_mul]; omega

end DynLIS.CubeBlock.K6
