import RangeLIS.Curve.GGroup

/-!
# One group: coverage, the tree of the cells, and the masks (the other hypotheses of `high_terms`)

**Paper:** `lem:group-points`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.One

open RangeLIS.BelowHalf.Meet (Shape Mat Rising)
open RangeLIS.Curve.High (mx First Legs low low_eq sumL sumL_le sumL_const sumL_add sumL_mul sumL_congr sumL_names sumL_cons sumL_map Way)
open RangeLIS.Curve.Pass (Probe)

variable {σ τ α : Type} {N : Nums} {V : View σ τ} {G : Stand σ τ} {Φ : Family} {M : Mat} {n k r q miss κ B : ℕ} {L : List Probe} {C : Call σ τ} {t : ℕ} {Ds : List (CellS σ τ)}

/-! ### Counting layers by their cells -/

theorem countP_sum (p : α → Bool) (L : List α) : L.countP p = sumL L fun x => if p x = true then 1 else 0 := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [List.countP_cons, sumL_cons, ih, Nat.add_comm]

/-- The layers of one cell with a property. -/
theorem cell_count (hc : Called N G Φ n r L C t Ds) {v : ℕ} {D : CellS σ τ} (h : Ds[v]? = some D) (P : LayerS σ τ → Prop) [DecidablePred P] :
    C.A.toList.countP (fun Y => decide (Y.cell = v ∧ P Y.lay)) = D.layers.countP fun Y => decide (P Y) := by
  rw [← hc.cell v D h, List.countP_map, List.countP_filter]
  refine List.countP_congr fun Y _ => ?_
  simp [and_comm]

/-- The layers of the visited cells with a property. -/
theorem cells_count (hc : Called N G Φ n r L C t Ds) (hr : ∀ D ∈ G.cells, D.layers.length ≤ r) (P : CellS σ τ → Prop) [DecidablePred P] [DecidablePred fun Y : Seen σ τ => ∃ D, Ds[Y.cell]? = some D ∧ P D] :
    C.A.toList.countP (fun Y => decide (∃ D, Ds[Y.cell]? = some D ∧ P D)) ≤ r * (G.cells.filter fun D => decide (P D)).length := by
  rw [countP_sum, sumL_names (c := Seen.cell) (v := List.range Ds.length) List.nodup_range fun Y hY => by
    obtain ⟨c, hY⟩ := List.getElem?_of_mem hY
    obtain ⟨D, d1, -⟩ := hc.seen c Y (by simpa using hY)
    exact List.mem_range.2 (List.getElem?_eq_some_iff.1 d1).1]
  have each : ∀ v ∈ List.range Ds.length, (sumL C.A.toList fun Y => if Y.cell = v then (if decide (∃ D, Ds[Y.cell]? = some D ∧ P D) = true then 1 else 0) else 0) ≤ if (∃ D, Ds[v]? = some D ∧ P D) then r else 0 := fun v hv => by
    have hv := List.mem_range.1 hv
    have e : Ds[v]? = some Ds[v] := List.getElem?_eq_getElem hv
    split_ifs with h
    · calc _ ≤ sumL C.A.toList fun Y => if decide (Y.cell = v ∧ True) = true then 1 else 0 := sumL_le fun Y _ => by
            by_cases c : Y.cell = v <;> simp [c]; split_ifs <;> omega
        _ = Ds[v].layers.countP fun _ => decide True := by rw [← countP_sum]; exact cell_count hc e fun _ => True
        _ ≤ Ds[v].layers.length := List.countP_le_length
        _ ≤ r := hr _ (hc.sub.subset (List.mem_of_getElem? e))
    · refine le_of_eq ((sumL_congr fun Y _ => ?_).trans (by rw [sumL_const, Nat.mul_zero]))
      · by_cases c : Y.cell = v
        · rw [if_pos c, if_neg]; rw [decide_eq_true_eq, c]; exact h
        · rw [if_neg c]
  refine (sumL_le each).trans ?_
  have : (sumL (List.range Ds.length) fun v => if (∃ D, Ds[v]? = some D ∧ P D) then r else 0) = r * ((List.range Ds.length).filter fun v => decide (∃ D, Ds[v]? = some D ∧ P D)).length := by
    rw [← List.countP_eq_length_filter, countP_sum, Nat.mul_comm, ← sumL_mul]
    exact sumL_congr fun v _ => by simp
  rw [this, range_count P (fun v => ∃ D, Ds[v]? = some D ∧ P D) fun c D h => by simp [h], List.countP_eq_length_filter]
  exact Nat.mul_le_mul_left _ (subperm_filter hc.sub _).length_le

/-! ### Coverage -/

theorem group_dense (hB : Base N V G Φ M n k r q miss κ B) (hL : Listed Φ M L) (hc : Called N G Φ n r L C t Ds) : (groupOf Φ G M V C).Dense N.D miss := by
  classical
  constructor
  · intro i x h1 h2 h
    have a := ask_at hL hc h1 h2
    have w := win_in hB hL hc h1 h2 h
    have p := a.2.1.pair
    have cl := hB.family.clip _ _ a.2.1.name.1 le_rfl a.2.1.name.2
    rcases hB.view.cover x (C.req i).j (by rw [hB.ends.1]; omega) w.2 (by rw [hB.ends.2]; omega) with ⟨D, hD, d⟩ | ⟨Z, hZ, z⟩
    · right
      have hD' := hc.all D hD ⟨_, a.1, exit_iff.2 d.2⟩
      obtain ⟨v, hv⟩ := List.getElem?_of_mem hD'
      have ne := (hB.view.layers D hD).1
      have := hc.cell v D hv
      have : ((C.A.toList.filter fun Y => decide (Y.cell = v)).map Seen.lay).length ≠ 0 := by rw [this]; omega
      obtain ⟨Y, hY⟩ := List.exists_mem_of_length_pos (l := C.A.toList.filter fun Y => decide (Y.cell = v)) (by rw [List.length_map] at this; omega)
      obtain ⟨y1, y2⟩ := List.mem_filter.1 hY
      obtain ⟨c, hY⟩ := List.getElem?_of_mem y1
      obtain ⟨D', b⟩ := at_of (Φ := Φ) (V := V) (M := M) hc (c := c) (Y := Y) (by simpa using hY)
      have : D' = D := Option.some.inj (b.cell.symm.trans (by rw [of_decide_eq_true y2]; exact hv))
      subst this
      refine ⟨c, b.vis, ?_⟩
      unfold High.Group.In
      rw [b.box]
      exact ⟨d.1.1, d.1.2, d.2.1, d.2.2⟩
    · exact Or.inl ⟨w.2, Z, hZ, z⟩
  · intro i x h1 h2 h c hv hin
    have w := win_in hB hL hc h1 h2 h
    obtain ⟨Y, D, a⟩ := vis_at hc hv
    unfold High.Group.In at hin
    rw [a.box] at hin
    have e := vis_count (Φ := Φ) (V := V) (M := M) hc (fun Y' => Y'.cell = Y.cell ∧ ¬∃ p, Meets (G.leg Y'.lay.name) Y'.lay.p₀ Y'.lay.p₁ M x (C.req i).j p)
      (fun c' => (groupOf Φ G M V C).cell c' = (groupOf Φ G M V C).cell c ∧ ¬∃ p, (groupOf Φ G M V C).Contact c' i x p) fun c' Y' hY' => by
        obtain ⟨D', a'⟩ := at_of (Φ := Φ) (V := V) (M := M) hc hY'
        unfold High.Group.Contact
        rw [a.num, a'.num, a'.box, a'.leg]
        refine and_congr_right fun _ => not_congr (exists_congr fun p => ?_)
        change _ ∧ _ ∧ _ = tail Φ.Λ M x (C.req i).j ↔ _
        rw [tail_eq w.2]; exact and_assoc.symm
    have e' := cell_count hc a.cell fun Y' => ¬∃ p, Meets (G.leg Y'.name) Y'.p₀ Y'.p₁ M x (C.req i).j p
    have key := hB.view.hit D a.mem x (C.req i).j ⟨⟨hin.1, hin.2.1⟩, hin.2.2⟩
    refine le_trans (le_of_eq ?_) (le_trans (le_of_eq (e.trans e')) (le_trans (le_of_eq ?_) key))
    · congr 1
    · congr 1
  · intro c hv
    obtain ⟨Y, D, a⟩ := vis_at hc hv
    have e := vis_count (Φ := Φ) (V := V) (M := M) hc (fun Y' => Y'.cell = Y.cell ∧ True) (fun c' => (groupOf Φ G M V C).cell c' = (groupOf Φ G M V C).cell c) fun c' Y' hY' => by
      obtain ⟨D', a'⟩ := at_of (Φ := Φ) (V := V) (M := M) hc hY'
      rw [a.num, a'.num, and_true]
    have e' := cell_count hc a.cell fun _ => True
    have q1 := (hB.view.layers D a.mem).1
    have q2 := hB.nums.dense
    refine lt_of_lt_of_eq (q2.trans_lt q1) (Eq.trans ?_ (e.trans e').symm |>.trans ?_)
    · simp
    · congr 1

end RangeLIS.Curve.One
