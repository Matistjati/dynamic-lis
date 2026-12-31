module

public import RangeLIS.CubeBlock.GridRaw

/-!
# `unitStmt`, `labelStmt`, `readStmt`

The density of the transfer matrix of a strip is a permutation matrix (nonnegative, all row and column sums are one); outside the labels of
its points it joins equal labels; and an entry is the entry without points plus a sum of densities. The lemmas are in `GridRaw`.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock

open WaveLIS DirectLIS CubeOuter

open K1

theorem unitStmt : UnitStmt := by
  intro X Y P Q Z hZ hP hQ _
  have hB := (InGrid.between hZ P Q).sorted
  have pos : ∀ e c, IsE X Y e → IsE X Y c → 0 ≤ raw (mat P Q Z) e c := fun e c he hc => by
    rw [mat_eq]; exact raw_nonneg hB wt_id (inside_univ _) hP hQ he hc
  have row : ∀ e, IsE X Y e → ∑ c ∈ Finset.Ico (-X) Y, raw (mat P Q Z) e c = 1 := by
    intro e he
    have v : IsV X Y e := ⟨he.1, he.2.le⟩
    have v' : IsV X Y (e + 1) := ⟨by have := he.1; omega, he.2⟩
    have b := IsCut.box hP v
    have b' := IsCut.box hP v'
    rw [mat_eq, sum_raw_row _ e (by have := he.1; have := he.2; omega), side_right hP hQ v, side_right hP hQ v', side_left hP hQ v,
      side_left hP hQ v']
    simp only [id]
    omega
  have col : ∀ c, IsE X Y c → ∑ e ∈ Finset.Ico (-X) Y, raw (mat P Q Z) e c = 1 := by
    intro c hc
    have v : IsV X Y c := ⟨hc.1, hc.2.le⟩
    have v' : IsV X Y (c + 1) := ⟨by have := hc.1; omega, hc.2⟩
    have b := IsCut.box hQ v
    have b' := IsCut.box hQ v'
    rw [mat_eq, sum_raw_col _ c (by have := hc.1; have := hc.2; omega), side_top hP hQ v, side_top hP hQ v', side_bottom hP hQ v,
      side_bottom hP hQ v']
    simp only [id]
    omega
  refine ⟨fun e c he hc => ?_, fun e he => ?_, fun c hc => ?_⟩
  · exact (single (fun c hc => pos e c he (mem_edges.mp hc)) (row e he)).1 c (mem_edges.mpr hc)
  · simpa only [mem_edges] using (single (fun c hc => pos e c he (mem_edges.mp hc)) (row e he)).2
  · simpa only [mem_edges] using (single (fun e he => pos e c (mem_edges.mp he) hc) (col c hc)).2

theorem labelStmt : LabelStmt := by
  classical
  intro X Y P Q Z e c hZ hP hQ _ he hc h
  rw [mat_eq, raw_label wt_id hP hQ he hc h]
  simp

theorem readStmt : ReadStmt := by
  intro X Y P Q Z s t hZ hP hQ hPQ hs ht
  have empty : ∀ e ∈ Finset.Ico (-X) s, ∀ c ∈ Finset.Ico (-X) t, (if label P e = label Q c then (1 : ℤ) else 0) = raw (mat P Q []) e c := by
    intro e he c hc
    have a := Finset.mem_Ico.mp he
    have b := Finset.mem_Ico.mp hc
    have g : InGrid X Y [] := ⟨List.Pairwise.nil, List.nodup_nil, by simp⟩
    exact (labelStmt X Y P Q [] e c g hP hQ hPQ ⟨a.1, a.2.trans_le hs.2⟩ ⟨b.1, b.2.trans_le ht.2⟩ (Or.inl (by simp [labels, between]))).symm
  have v : IsV X Y (-X) := ⟨le_rfl, hs.1.trans hs.2⟩
  rw [Finset.sum_congr rfl fun e he => Finset.sum_congr rfl fun c hc => by rw [empty e he c hc]]
  simp only [Finset.sum_sub_distrib]
  rw [sum_raw _ hs.1 ht.1, sum_raw _ hs.1 ht.1]
  simp only [mat_eq, side_left hP hQ hs, side_bottom hP hQ ht, side_left hP hQ v]
  ring

end DynLIS.CubeBlock
