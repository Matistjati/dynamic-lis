module

public import RangeLIS.LowerWhole.MasksIsolation

/-!
# Reading a masked paid script

With accurate votes a positive bit implies a hit. For the converse it is enough for some
mask to isolate one hit list. This includes the case of several hits in that list.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small RangeLIS.Lower.Final
open RangeLIS.Lower.Rand Finset

namespace Masks

variable (b : Block) (v : Vector)

noncomputable def seen (j : ℤ) : Bool :=
  if hj : 1 ≤ j ∧ j ≤ b.C then
    decide ((lis (b.queryArray v hj) : ℤ) % 2 = b.target j % 2)
  else false

noncomputable def observed (m : ℕ) :=
  (List.range m).map fun i : ℕ => seen b v (i + 1)

theorem seen_eq {j : ℤ} (hj : b.row j) :
    seen b v j = true ↔ (lis (b.queryArray v hj) : ℤ) % 2 = b.target j % 2 := by
  unfold Block.row at hj
  simp only [seen, dite_eq_left hj, decide_eq_true_eq]

theorem sweep_read (m : ℕ) (hm : (m : ℤ) ≤ b.C) :
    List.zipWith (fun (r : Frame) (l : ℕ) => decide ((l : ℤ) = r.threshold % 2))
        (b.sweep m) ((lengths (b.queryArray v b.first)
          ((b.sweep m).flatMap Frame.ops)).map (· % 2)) =
      observed b v m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hm' : (m : ℤ) ≤ b.C := by omega
    have hj : b.row ((m : ℤ) + 1) := ⟨by omega, by omega⟩
    have ha := (frames_run (b.sweep m) (b.queryArray v b.first)).1
    rw [b.run_sweep v m hm'] at ha
    have hl : (b.sweep m).length =
        ((lengths (b.queryArray v b.first) ((b.sweep m).flatMap Frame.ops)).map
          (· % 2)).length := by rw [List.length_map, lengths_length, frames_reports]
    rw [Block.sweep, List.flatMap_append, List.flatMap_singleton, lengths_append,
      ha, List.map_append, List.zipWith_append hl, ih hm', Frame.ops,
      lengths_append, lengths_writes, after_writes, b.step_fill v (b.within hm') hj]
    unfold observed
    rw [List.range_succ, List.map_append]
    unfold Block.row at hj
    simp only [List.map_append, lengths, List.nil_append, List.map_cons, List.map_nil,
      List.zipWith_cons_cons,
      List.zipWith_nil_left, Block.step, seen, dite_eq_left hj, Int.natCast_mod, Nat.cast_ofNat]

/-- The output used in the proof if all votes on this script are right. -/
theorem mask_read (prev : Vector) :
    maskProg.read b ((lengths (b.state prev) (maskProg.ops b v)).map maskProg.mod) =
      observed b v b.C.toNat := by
  change List.zipWith _ _ ((lengths (b.state prev) (Request.ops (b.plan v))).map (· % 2)) = _
  rw [Request.ops, lengths_append, lengths_writes, after_writes, List.nil_append]
  have he : fill (b.state prev) (b.plan v).setup = b.queryArray v b.first := by
    simp only [Block.state, Block.plan, fill_append, b.install prev v b.last,
      b.relocate v b.last b.first]
  rw [he]
  exact sweep_read b v _ b.toNat_le

variable {n : ℕ}

open Classical in
/-- Zero-based indices of the hit lists. This set is only used in the proof. -/
noncomputable def hitLists (n : ℕ) (j : ℤ) : Finset (Fin n) :=
  univ.filter (fun i => ∃ r, b.real (i + 1) r ∧ b.M j (i + 1) r ∧ v (i + 1) r)

theorem mem_hits {j : ℤ} (i : Fin n) : i ∈ hitLists b v n j ↔
    ∃ r, b.real ((i.val : ℤ) + 1) r ∧ b.M j (i + 1) r ∧ v (i + 1) r := by
  simp [hitLists]

theorem hit_index (hn : b.A ≤ n) {a r : ℤ} (hr : b.real a r) :
    ∃ i : Fin n, (i.val : ℤ) + 1 = a :=
  ⟨⟨(a - 1).toNat, by unfold Block.real at hr; omega⟩, by
    have := hr.1; simp only; omega⟩

theorem hits_ne (hn : b.A ≤ n) {j : ℤ} (hy : b.product v j) :
    (hitLists b v n j).Nonempty := by
  obtain ⟨a, r, hr, hm, hv⟩ := hy
  obtain ⟨i, rfl⟩ := hit_index b hn hr
  exact ⟨i, (mem_hits b v i).mpr ⟨r, hr, hm, hv⟩⟩

theorem seen_sound (m : ℤ → Bool) {j : ℤ} (hj : b.row j)
    (hy : seen b (masked m v) j) : b.product v j := by
  rw [seen_eq _ _ hj] at hy
  by_contra hn
  have he := b.query_empty (masked m v) hj (by
    rintro ⟨a, r, hr, hm, hv⟩
    simp only [masked, Bool.and_eq_true] at hv
    exact hn ⟨a, r, hr, hm, hv.2⟩)
  omega

theorem seen_isolated (hn : b.A ≤ n) (m : ℤ → Bool) {j : ℤ} (hj : b.row j)
    (hi : isolates (hitLists b v n j) m) : seen b (masked m v) j := by
  obtain ⟨i, hi, h⟩ := hi
  obtain ⟨r, hr, hm, hv⟩ := (mem_hits b v i).mp hi
  have prod : b.product (masked m v) j :=
    ⟨_, r, hr, hm, by simp [masked, (h i hi).mpr rfl, hv]⟩
  rw [seen_eq _ _ hj, b.query_isolated _ hj prod]
  refine ⟨(i.val : ℤ) + 1, ?_⟩
  intro a r ha hx hy
  obtain ⟨k, rfl⟩ := hit_index b hn ha
  simp only [masked, Bool.and_eq_true] at hy
  obtain ⟨hk, hy⟩ := hy
  have he := (h k ((mem_hits b v k).mpr ⟨r, ha, hx, hy⟩)).mp hk
  rw [he]

/-- OR across masks for a single row. -/
theorem or_eq (hn : b.A ≤ n) (u : Tables n) {i : ℕ} (hi : i < b.C.toNat)
    (h : ¬ Miss (hitLists b v n (i + 1)) u) :
    (∃ t, (observed b (masked (masks u t) v) b.C.toNat).getD i false = true) ↔
      b.bitAnswer v (i + 1) = true := by
  have hj : b.row ((i : ℤ) + 1) := ⟨by omega, by omega⟩
  rw [b.bitAnswer_iff]
  simp only [observed, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hi, Option.map_some, Option.getD_some]
  refine ⟨fun ⟨t, ht⟩ => seen_sound b v _ hj ht, fun hy => ?_⟩
  by_contra hf
  exact h ⟨hits_ne b v hn hy, fun t ht => hf ⟨t, seen_isolated b v hn _ hj ht⟩⟩

end Masks
end RangeLIS.Lower.Whole
