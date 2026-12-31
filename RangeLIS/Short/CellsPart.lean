import RangeLIS.Short.CellsRight

/-!
# Short proof: the partition of a crossing, as the program finds it

**Paper:** lem:cells: "at most one low rectangle and `≲ 1` high ones"; "each pair of the crossing in exactly one".

`cells_val`: the values of `cells`; `cross_part`: the partition; `cells_right`: everything of `CellsOk` but the cost.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open Steps
open RangeLIS.Curve.Sample (bins)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L six_le lg_le_L one_le_pow pow_mono const_le)
open RangeLIS.BelowHalf (Crossing strip crossS band)
open DynLIS.CubeOuter

variable {W : Truth} {r : Life} {E : Env}

/-- The terms that the program finds. -/
noncomputable def cellTs (W : Truth) (r : Life) : Steps (List BelowHalf.Term) :=
  crossS (bins W.n) (2 * r.G.N.S * r.G.N.g * r.G.x) r.G.I.d r.G.mid r.G.I.e (band (ptsOf W r.G.I r.G.I.D₀) r.G.I.d r.G.mid) (band (ptsOf W r.G.I r.G.I.D₀) r.G.mid r.G.I.e)

theorem bins_two (n : ℕ) : 2 ≤ bins n := by
  have : 1 ≤ PaperText.Below.bits n ^ 6 := Nat.pow_pos (Curve.Sample.bits_one n)
  unfold bins; omega

theorem seed_chis (W : Truth) : W.seed.χ.toList = chis W := by unfold Curve.Ind.Truth.seed chis; simp

theorem cross_part (h : r.Ok W E) (U : Unit r W) (lo : r.G.I.d < r.G.mid) (hi : r.G.mid ≤ r.G.I.e) :
    Crossing (strip (ptsOf W r.G.I r.G.I.D₀) r.G.I.a r.G.I.b) (bins W.n) (2 * r.G.N.S * r.G.N.g * r.G.x) r.G.I.d r.G.mid r.G.I.e (cellTs W r).val ∧
      (cellTs W r).val.length ≤ BelowHalf.perNode (bins W.n) r.G.Z.length ∧
      (cellTs W r).cost ≤ 27 * lg r.G.Z.length * (2 * r.G.Z.length + 2) + 2 * BelowHalf.perNode (bins W.n) r.G.Z.length := by
  have hS : 0 < 2 * r.G.N.S * r.G.N.g * r.G.x := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos two_pos U.S1) U.g1) U.x1
  have hZ := (pts_fine (I := r.G.I) (u := r.G.I.D₀) h.truth).1
  have inside : ∀ z ∈ ptsOf W r.G.I r.G.I.D₀, r.G.I.a < z.1 ∧ z.1 ≤ r.G.I.b := fun z hz => (Curve.Ind.Logs.mem_pop.1 (Clock.mem_pts.1 hz)).2.1
  obtain ⟨s1, s2⟩ := BelowHalf.crossS_size (bins_two W.n) hS hZ inside lo hi (N := r.G.Z.length) (by rw [h.right.list])
  refine ⟨BelowHalf.crossS_spec (bins_two W.n) hS hZ h.right.place.slab.2.1 inside lo hi, s1, s2.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ ?_) _)⟩
  have l1 : ∀ a c, (band (ptsOf W r.G.I r.G.I.D₀) a c).length ≤ r.G.Z.length := fun a c => by rw [h.right.list]; exact List.length_filter_le _ _
  have a1 := l1 r.G.I.d r.G.mid
  have a2 := l1 r.G.mid r.G.I.e
  exact (Nat.add_le_add_right (Nat.add_le_add a1 a2) 2).trans (le_of_eq (by ring))

theorem cells_val (h : r.Ok W E) (U : Unit r W) (lo : r.G.I.d < r.G.mid) (hi : r.G.mid ≤ r.G.I.e) : (cells r.G).val = (cellTs W r).val.map (cellOf W r.G.I) := by
  have e1 := h.right.seed
  have e2 := h.right.list
  have : (cells r.G).val = (cellTs W r).val.map fun t => (cellOfT (bins W.n) (chis W) (ptsOf W r.G.I r.G.I.D₀) t).val := by
    unfold cells cellsWith cellTs
    simp only [val_bind, val_mapL, val_filterL, mapsT_val, List.map_id]
    rw [e1, seed_chis, e2]
    rfl
  rw [this]
  refine List.map_congr_left fun t ht => ?_
  obtain ⟨-, b1, b2, b3, b4, b5, b6⟩ := (cross_part h U lo hi).1.shape t ht
  exact cellOfT_val h.truth b1 b6

/-- The low rectangle touches the divider. -/
theorem low_edge (h : r.Ok W E) (U : Unit r W) (lo : r.G.I.d < r.G.mid) (hi : r.G.mid ≤ r.G.I.e) {t : BelowHalf.Term} (ht : t ∈ (cellTs W r).val) (k : t.kind = .low) : t.h = r.G.mid - 1 ∧ t.v = r.G.mid := by
  unfold cellTs at ht
  rw [BelowHalf.crossS_val] at ht
  rcases BelowHalf.mem_gridS.1 ht with ⟨s', -, e, -, -, rfl⟩ | ht
  · exact absurd k (by simp [BelowHalf.rect])
  · rw [List.mem_singleton.1 ht]; exact ⟨rfl, rfl⟩

/-- A power of `L` above all that is counted. -/
def cellA (b : ℕ) : ℕ := 16 * (3 * b + 20) + 40

theorem bins_le (n : ℕ) : bins n ≤ L n ^ 10 := by
  have h6 := six_le n
  have e : PaperText.Below.bits n = L n := by unfold L; rfl
  unfold bins
  rw [e]
  calc 256 * L n ^ 6 ≤ L n ^ 4 * L n ^ 6 := Nat.mul_le_mul_right _ (le_trans (by norm_num) (Nat.pow_le_pow_left h6 4))
    _ = _ := by rw [← pow_add]

theorem draws_le (b n : ℕ) : 1 ≤ Curve.Sample.draws b n ∧ Curve.Sample.draws b n ≤ L n ^ (16 * (3 * b + 20) + 5) := by
  have e : PaperText.Below.bits n = L n := by unfold L; rfl
  have h1 := one_le_pow n 5
  unfold Curve.Sample.draws
  rw [e]
  refine ⟨Nat.mul_pos (by omega) h1, ?_⟩
  rw [pow_add]; exact Nat.mul_le_mul_right _ (const_le n _)

theorem per_le {n m : ℕ} (h : m ≤ n) : BelowHalf.perNode (bins n) m ≤ L n ^ 25 := by
  have h6 := six_le n
  have l1 : lg m ≤ L n := (DynLIS.CubeBlock.K3.lg_mono h).trans (lg_le_L n)
  have l2 : lg m + 1 ≤ L n ^ 2 := by nlinarith
  have l3 : bins n * (lg m + 1) ≤ L n ^ 12 := (Nat.mul_le_mul (bins_le n) l2).trans (le_of_eq (by rw [← pow_add]))
  have l4 := Nat.pow_le_pow_left l3 2
  have l5 := one_le_pow n 24
  unfold BelowHalf.perNode
  calc _ ≤ L n ^ 24 + L n ^ 24 := Nat.add_le_add (l4.trans (le_of_eq (by rw [← pow_mul]))) l5
    _ = 2 * L n ^ 24 := by ring
    _ ≤ L n * L n ^ 24 := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by rw [← pow_succ']

theorem unique_index {α β : Type} {f : α → β} {P : β → Prop} : ∀ {l : List α}, (l.Pairwise fun a a' => ¬ (P (f a) ∧ P (f a'))) → (∃ a ∈ l, P (f a)) → ∃! i : ℕ, ∃ q, (l.map f)[i]? = some q ∧ P q := by
  intro l pw ⟨a, ha, pa⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
  refine ⟨i, ⟨f l[i], by simp [hi], pa⟩, fun j ⟨q, hq, pq⟩ => ?_⟩
  rw [List.getElem?_map, Option.map_eq_some_iff] at hq
  obtain ⟨a', ha', rfl⟩ := hq
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 ha'
  have key := List.pairwise_iff_getElem.1 pw
  rcases lt_trichotomy i j with c | c | c
  · exact absurd ⟨pa, pq⟩ (key i j hi hj c)
  · exact c.symm
  · exact absurd ⟨pq, pa⟩ (key j i hj hi c)

/-- **lem:cells, eq:pivots, eq:quota, lem:dense for the program**, without the cost. -/
theorem cells_right (h : r.Ok W E) (hn : E.n = W.n) (U : Unit r W) (lo : r.G.I.d < r.G.mid) (hi : r.G.mid ≤ r.G.I.e) :
    (∀ q ∈ (cells r.G).val, q.Ok W r (L W.n ^ cellA E.b)) ∧ ((cells r.G).val.filter fun q => q.layers.isNone).length ≤ 1 ∧ (cells r.G).val.length ≤ L W.n ^ 25 ∧
      (∀ x z, Crosses r.G.I r.G.mid x z → ∃! i : ℕ, ∃ q : Cell, (cells r.G).val[i]? = some q ∧ q.box.Site x ∧ q.box.End z) ∧
      ((cells r.G).val.map fun q => q.points).sum ≤ L W.n ^ 25 * r.G.Z.length := by
  obtain ⟨C, len, -⟩ := cross_part h U lo hi
  have zn : r.G.Z.length ≤ W.n := by
    have h4 := Clock.pts_few (J := r.G.I) (D := r.G.I.D₀) h.truth h.right.place.labels.2.1
    have h5 := h.right.place.labels
    rw [← h.right.list] at h4; omega
  have len' := len.trans (per_le zn)
  rw [cells_val h U lo hi]
  obtain ⟨d1, d2⟩ := draws_le E.b W.n
  refine ⟨fun q hq => ?_, ?_, by rw [List.length_map]; exact len', fun x z hx => ?_, ?_⟩
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hq
    refine cell_ok h U C ht h.right.list (b := E.b) (d2.trans (pow_mono _ (by unfold cellA; omega))) d1 ?_ rfl (low_edge h U lo hi ht)
    calc 2 * bins W.n ≤ L W.n * L W.n ^ 10 := Nat.mul_le_mul (by have := six_le W.n; omega) (bins_le _)
      _ = L W.n ^ 11 := by rw [← pow_succ']
      _ ≤ _ := pow_mono _ (by unfold cellA; omega)
  · have pw : ((((cellTs W r).val.map (cellOf W r.G.I)).filter fun q => q.layers.isNone)).Pairwise fun _ _ => False := by
      rw [List.filter_map, List.pairwise_map, List.pairwise_filter]
      refine C.once.imp_of_mem fun {t t'} ht ht' no k k' => ?_
      have low : ∀ t ∈ (cellTs W r).val, (cellOf W r.G.I t).layers.isNone = true → t.kind = .low := fun t ht k => by
        have k : (if t.kind.isHigh then some (layersOf W r.G.I r.G.I.D₀ t.l t.w) else none).isNone = true := k
        cases e : t.kind
        · exact absurd e (C.shape t ht).1
        · rfl
        · rw [e] at k; cases k
      have e := low_edge h U lo hi ht (low t ht k)
      have e' := low_edge h U lo hi ht' (low t' ht' k')
      obtain ⟨-, b1, b2, b3, b4, b5, b6⟩ := C.shape t ht
      obtain ⟨-, c1, c2, c3, c4, c5, c6⟩ := C.shape t' ht'
      refine no (r.G.mid - 1) r.G.mid ⟨?_, ?_⟩
      · unfold BelowHalf.Term.Has; omega
      · unfold BelowHalf.Term.Has; omega
    generalize (((cellTs W r).val.map (cellOf W r.G.I)).filter fun q => q.layers.isNone) = l at pw
    match l, pw with
    | [], _ => exact Nat.zero_le _
    | [_], _ => exact le_rfl
    | a :: a' :: _, pw => exact ((List.pairwise_cons.1 pw).1 a' (List.mem_cons_self)).elim
  · obtain ⟨⟨x1, x2⟩, z1, z2⟩ := hx
    have xz : x ≤ z := by omega
    refine unique_index (f := cellOf W r.G.I) (P := fun q => q.box.Site x ∧ q.box.End z) (C.once.imp fun {t t'} no hh => ?_) ?_
    · obtain ⟨⟨⟨a1, a2⟩, a3, a4⟩, ⟨c1, c2⟩, c3, c4⟩ := hh
      exact no x z ⟨⟨a1, a2, a3, a4, xz⟩, c1, c2, c3, c4, xz⟩
    · obtain ⟨t, ht, a1, a2, a3, a4, -⟩ := C.cover x z x1 x2 z1 z2
      exact ⟨t, ht, ⟨a1, a2⟩, a3, a4⟩
  · refine (List.sum_le_card_nsmul _ r.G.Z.length fun p hp => ?_).trans ?_
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hq
      show (cellPts W r.G.I t).length ≤ _
      rw [h.right.list]; exact List.length_filter_le _ _
    · rw [List.length_map, List.length_map, smul_eq_mul]
      exact Nat.mul_le_mul_right _ len'

end RangeLIS.Short
