import RangeLIS.PaperText.GFileTree

/-!
# One assignment in the file of the text and in the file of the library

`thin F` is the file `F` of the library without the lists in the leaves.

* **`assignT_eq`**: from `thin F` the program `assignT` makes the same events as `assignS` from `F`, ends in `thin` of the library's new file, and takes at most 5 times the steps.
* **`buildT_eq`**: the same for the build.

So everything that is proved about the slots, the events and their number holds for `assignT`; the steps are those of `assignT` itself.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below.TextFile
open RangeLIS.BelowHalf RangeLIS.Steps RangeLIS.Gap
open RangeLIS.PivotAlg (lg)

/-! ### Searching -/

/-- A binary search with a slower test that says the same. -/
theorem search_slow {P P' : ℕ → Steps Bool} {c : ℕ} (hc : 1 ≤ c) : ∀ (k lo hi : ℕ), hi - lo ≤ k → (∀ i, lo ≤ i → i < hi → (P' i).val = (P i).val ∧ (P' i).cost ≤ c * (P i).cost) →
    (TreeAlg.searchS P' lo hi).val = (TreeAlg.searchS P lo hi).val ∧ (TreeAlg.searchS P' lo hi).cost ≤ c * (TreeAlg.searchS P lo hi).cost := by
  intro k
  induction k with
  | zero =>
    intro lo hi hk h
    have : ¬ lo < hi := by omega
    rw [TreeAlg.searchS.eq_1 P' lo hi, TreeAlg.searchS.eq_1 P lo hi]
    simp only [this, dite_false, val_bind, val_pure, cost_bind, cost_tick, cost_pure]
    exact ⟨trivial, by omega⟩
  | succ k ih =>
    intro lo hi hk h
    rw [TreeAlg.searchS.eq_1 P' lo hi, TreeAlg.searchS.eq_1 P lo hi]
    by_cases hl : lo < hi
    · obtain ⟨a1, a2⟩ := h ((lo + hi) / 2) (by omega) (by omega)
      simp only [hl, dite_true, val_bind, cost_bind, cost_tick, val_ite, cost_ite, a1]
      split_ifs
      · obtain ⟨b1, b2⟩ := ih lo ((lo + hi) / 2) (by omega) fun i h1 h2 => h i h1 (by omega)
        exact ⟨b1, by rw [Nat.mul_add, Nat.mul_add]; omega⟩
      · obtain ⟨b1, b2⟩ := ih ((lo + hi) / 2 + 1) hi (by omega) fun i h1 h2 => h i (by omega) h2
        exact ⟨b1, by rw [Nat.mul_add, Nat.mul_add]; omega⟩
    · simp only [hl, dite_false, val_bind, val_pure, cost_bind, cost_tick, cost_pure]
      exact ⟨trivial, by omega⟩

/-- **The place of a key**: the same number, in at most three times the steps. -/
theorem placeT_eq (F : File) (v : ℤ) (p : ℕ) :
    (placeT Mem.std (thin F) v p).val = (rankS F v p).val ∧ (placeT Mem.std (thin F) v p).cost ≤ 3 * (rankS F v p).cost := by
  obtain ⟨a, b⟩ := search_slow (P := probeS F v p) (P' := probeT Mem.std (thin F) v p) (c := 3) (by omega) _ 0 F.gap.lay.cnt le_rfl fun i _ _ => by
    simp only [probeT, probeS, thin, seatT_eq, Mem.std, val_bind, val_pure, cost_bind, cost_tick, cost_pure]
    exact ⟨trivial, by omega⟩
  have e : (thin F).tree.num = F.gap.lay.cnt := num_thinL _
  simp only [placeT, rankS, val_bind, cost_bind, cost_tick, e]
  exact ⟨a, by omega⟩

/-! ### Events -/

theorem fillT_eq (own : Array (Option ℕ)) (acc : List Phase) : ∀ ws : Moves, (fillT Mem.std own ws acc).val = (fillsS own ws acc).val ∧ (fillT Mem.std own ws acc).cost = 2 * ws.length + 1 ∧
    (fillsS own ws acc).cost = ws.length + 1
  | [] => ⟨rfl, rfl, rfl⟩
  | m :: ws => by
    obtain ⟨a, b, c⟩ := fillT_eq own acc ws
    simp only [Mem.std] at a b
    simp only [fillT, fillsS, Mem.std, val_bind, val_pure, cost_bind, cost_tick, cost_pure, a, b, c, List.length_cons]
    exact ⟨rfl, by omega, by omega⟩

theorem emptyT_eq (own : Array (Option ℕ)) (acc : List Phase) : ∀ ws : Moves, (emptyT Mem.std own ws acc).val = (clearsS own ws acc).val ∧ (emptyT Mem.std own ws acc).cost = 2 * ws.length + 1 ∧
    (clearsS own ws acc).cost = ws.length + 1
  | [] => ⟨rfl, rfl, rfl⟩
  | m :: ws => by
    obtain ⟨a, b, c⟩ := emptyT_eq own acc ws
    simp only [Mem.std] at a b
    simp only [emptyT, clearsS, Mem.std, val_bind, val_pure, cost_bind, cost_tick, cost_pure, a, b, c, List.length_cons]
    exact ⟨rfl, by omega, by omega⟩

theorem writeT_eq : ∀ (ws : Moves) (a : Array (Option ℕ)), writeT Mem.std a ws = ownS a ws ∧ (ownS a ws).cost = 2 * ws.length + 1
  | [], _ => ⟨rfl, rfl⟩
  | m :: ws, a => by
    have h := fun a => writeT_eq ws a
    simp only [Mem.std] at h
    constructor
    · simp only [writeT, ownS, Mem.std, h]
    · simp only [ownS, cost_bind, cost_tick, cost_writeA, (h _).2, List.length_cons]; omega

/-- The events and the slots after new contents `R`, and the price. -/
theorem renewT_eq (F : File) (c : Cnt) (ws : Moves) :
    (renewT Mem.std (thin F) (c, ws)).val = (⟨F.gap.s, F.gap.H, F.gap.w, c, (ownS F.own ws).val, F.keys⟩, (clearsS F.own ws (fillsS F.own ws []).val).val) ∧
      (renewT Mem.std (thin F) (c, ws)).cost = 6 * ws.length + 4 := by
  obtain ⟨a1, a2, -⟩ := fillT_eq F.own [] ws
  obtain ⟨b1, b2, -⟩ := emptyT_eq F.own (fillsS F.own ws []).val ws
  obtain ⟨c1, c2⟩ := writeT_eq ws F.own
  simp only [renewT, thin, val_bind, val_pure, cost_bind, cost_tick, cost_pure, a1, a2, b1, b2, c1, c2]
  exact ⟨trivial, by omega⟩

/-! ### The two halves of an assignment -/

variable {A : List ℤ} {ks : List ℕ} {F : File}

theorem at_root (h : Keeps A ks F) : At (slotS A.length) F.own 0 F.gap.lay := by
  refine ⟨⟨[], [], ?_, rfl⟩, fun x hx => ?_⟩
  · have := h.own; simpa [File.slots] using this
  · rw [h.gap.elems_eq] at hx
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
    exact Int.natCast_nonneg p

/-- **Taking an element out.** -/
theorem del_half (h : Keeps A ks F) {k : ℕ} (hk : k < ks.length) :
    let T := takeOutT Mem.std F.own F.gap.s F.gap.w 0 k (thinL F.gap.lay)
    let R := rewriteS F (.del k)
    (renewT Mem.std (thin F) T.val).val = (thin R.val.1, R.val.2) ∧ T.cost + (renewT Mem.std (thin F) T.val).cost ≤ 5 * R.cost := by
  intro T R
  have hc : k < F.gap.lay.cnt := by rw [h.gap.cnt, List.length_map]; exact hk
  have hs : 1 ≤ slotS A.length := (fits A.length).pos
  obtain ⟨a1, a2⟩ := takeOutT_eq hs 0 k (at_root h) h.gap.good hc
  have eT : T = takeOutT Mem.std F.own (slotS A.length) (2 ^ slotH A.length) 0 k (thinL F.gap.lay) := by simp only [T, h.gap.s_eq, h.gap.w_eq]
  rw [← eT] at a1 a2
  set D := delLay (slotS A.length) (2 ^ slotH A.length) 0 k F.gap.lay with hD
  obtain ⟨b1, b2⟩ := renewT_eq F (thinL D.val.1) D.val.2
  have g1 : (gapStep F.gap (.del k)).val = (⟨F.gap.n, F.gap.s, F.gap.H, F.gap.w, D.val.1⟩, D.val.2) ∧ (gapStep F.gap (.del k)).cost = D.cost + 1 := by
    simp only [gapStep, h.gap.s_eq, h.gap.w_eq, hc, ite_true, val_bind, val_pure, cost_bind, cost_tick, cost_pure, ← hD]
    exact ⟨trivial, by omega⟩
  obtain ⟨-, -, f3⟩ := fillT_eq F.own [] D.val.2
  obtain ⟨-, -, e3⟩ := emptyT_eq F.own (fillsS F.own D.val.2 []).val D.val.2
  obtain ⟨-, w3⟩ := writeT_eq D.val.2 F.own
  rw [a1]
  refine ⟨?_, ?_⟩
  · rw [b1]
    simp only [R, rewriteS, val_bind, val_pure, g1.1, thin]
  · rw [b2]
    simp only [R, rewriteS, cost_bind, cost_tick, cost_pure, g1.1, g1.2, f3, e3, w3]
    omega

/-- **Putting an element in.** -/
theorem ins_half (h : Keeps A ks F) (p : ℤ) {k : ℕ} (hk : k ≤ ks.length) (room : ks.length < A.length) :
    let T := putInT Mem.std F.own F.gap.s p F.gap.H F.gap.w 0 k (thinL F.gap.lay)
    let R := rewriteS F (.ins k p)
    (renewT Mem.std (thin F) T.val).val = (thin R.val.1, R.val.2) ∧ T.cost + (renewT Mem.std (thin F) T.val).cost ≤ 5 * R.cost := by
  intro T R
  have hc : F.gap.lay.cnt = ks.length := by rw [h.gap.cnt, List.length_map]
  have cap := (fits A.length).cap
  obtain ⟨a1, a2⟩ := putInT_eq p 0 k (at_root h) h.gap.good (by omega) (by omega)
  have eT : T = putInT Mem.std F.own (slotS A.length) p (slotH A.length) (2 ^ slotH A.length) 0 k (thinL F.gap.lay) := by simp only [T, h.gap.s_eq, h.gap.w_eq, h.gap.H_eq]
  rw [← eT] at a1 a2
  set D := insLay (slotS A.length) p (slotH A.length) (2 ^ slotH A.length) 0 k F.gap.lay with hD
  obtain ⟨b1, b2⟩ := renewT_eq F (thinL D.val.1) D.val.2
  have g1 : (gapStep F.gap (.ins k p)).val = (⟨F.gap.n, F.gap.s, F.gap.H, F.gap.w, D.val.1⟩, D.val.2) ∧ (gapStep F.gap (.ins k p)).cost = D.cost + 1 := by
    have c : F.gap.lay.cnt < F.gap.n ∧ k ≤ F.gap.lay.cnt := by rw [h.gap.n_eq]; omega
    simp only [gapStep, ite_eq_left c, val_bind, val_pure, cost_bind, cost_tick, cost_pure, h.gap.s_eq, h.gap.w_eq, h.gap.H_eq, ← hD]
    exact ⟨trivial, by omega⟩
  obtain ⟨-, -, f3⟩ := fillT_eq F.own [] D.val.2
  obtain ⟨-, -, e3⟩ := emptyT_eq F.own (fillsS F.own D.val.2 []).val D.val.2
  obtain ⟨-, w3⟩ := writeT_eq D.val.2 F.own
  rw [a1]
  refine ⟨?_, ?_⟩
  · rw [b1]
    simp only [R, rewriteS, val_bind, val_pure, g1.1, thin]
  · rw [b2]
    simp only [R, rewriteS, cost_bind, cost_tick, cost_pure, g1.1, g1.2, f3, e3, w3]
    omega

/-! ### An assignment -/

/-- The library's file between the two halves: the element `p` is out, and its value is written. -/
def midF (F : File) (p : ℕ) (v : ℤ) : File :=
  let D := (rewriteS F (.del (rankS F (F.keys.getD p 0) p).val)).val.1
  ⟨D.gap, D.own, D.keys.setIfInBounds p v⟩

theorem mid_ok (h : FileInv A F) {p : ℕ} (hp : p < A.length) (v : ℤ) : ∃ ks ks₁, Keeps A ks F ∧ ks.length = A.length ∧ (rankS F (F.keys.getD p 0) p).val < ks.length ∧
    Keeps (A.set p v) ks₁ (midF F p v) ∧ ks₁.length + 1 = A.length ∧ (rankS (midF F p v) v p).val ≤ ks₁.length := by
  obtain ⟨ks, hK, hperm⟩ := h
  have hn : ks.length = A.length := by rw [hperm.length_eq, List.length_range]
  have hmem : p ∈ ks := hperm.mem_iff.2 (List.mem_range.2 hp)
  have hkey : F.keys.getD p 0 = A.getD p 0 := by rw [hK.keys]; simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
  obtain ⟨r1, r2, -⟩ := rankS_spec hK p
  obtain ⟨i, hi, hip⟩ := List.getElem_of_mem hmem
  have hr : (rankS F (A.getD p 0) p).val = i := by
    refine le_antisymm (not_lt.1 fun hlt => ?_) (not_lt.1 fun hlt => ?_)
    · exact KeyLt.irrefl A p (by have := (r2 i hi).1 hlt; rwa [hip] at this)
    · have h1 := List.pairwise_iff_getElem.1 hK.sorted _ i (by omega) hi hlt
      rw [hip] at h1
      exact lt_irrefl _ ((r2 _ (by omega)).2 h1)
  have her : ks.eraseIdx i = ks.erase p := by rw [← hip]; exact (List.Nodup.erase_getElem hK.nodup i hi).symm
  have s1 : (ks.eraseIdx i).Sublist ks := List.eraseIdx_sublist ..
  have e1 : applyOp A.length (ks.map (Nat.cast : ℕ → ℤ)) (.del i) = (ks.eraseIdx i).map Nat.cast := by
    rw [applyOp, eraseIdx_eq, List.eraseIdx_eq_take_drop_succ, List.map_append, List.map_take, List.map_drop]
  obtain ⟨a1, -⟩ := rewriteS_spec hK (.del i) e1 (hK.sorted.sublist s1) fun q hq => hK.lt q (s1.subset hq)
  have hp₁ : p ∉ ks.eraseIdx i := by rw [her]; exact fun hm => (hK.nodup.mem_erase_iff.1 hm).1 rfl
  have hW := a1.write hp₁ v
  have em : midF F p v = ⟨(rewriteS F (.del i)).val.1.gap, (rewriteS F (.del i)).val.1.own, (rewriteS F (.del i)).val.1.keys.setIfInBounds p v⟩ := by
    unfold midF; rw [hkey, hr]
  refine ⟨ks, ks.eraseIdx i, hK, hn, by rw [hkey, hr]; exact hi, by rw [em]; exact hW, by rw [List.length_eraseIdx_of_lt hi]; omega, ?_⟩
  have := (rankS_spec hW p).1
  rw [getD_set_self A v hp] at this
  rw [em]; exact this

/-- **One assignment**: the same events, the library's new file without the lists, at most five times the steps. -/
theorem assignT_eq (h : FileInv A F) {p : ℕ} (hp : p < A.length) (v : ℤ) :
    (assignT (thin F) p v).val = (thin (assignS F p v).val.1, (assignS F p v).val.2) ∧ (assignT (thin F) p v).cost ≤ 5 * (assignS F p v).cost := by
  obtain ⟨ks, ks₁, hK, hn, hk, hE, hn₁, hk₁⟩ := mid_ok h hp v
  have hl : (A.set p v).length = A.length := List.length_set ..
  obtain ⟨p1, p2⟩ := placeT_eq F (F.keys.getD p 0) p
  obtain ⟨d1, d2⟩ := del_half hK hk
  obtain ⟨q1, q2⟩ := placeT_eq (midF F p v) v p
  obtain ⟨i1, i2⟩ := ins_half hE (p : ℤ) hk₁ (by omega)
  have s1 : (assignS F p v).val = ((rewriteS (midF F p v) (.ins (rankS (midF F p v) v p).val p)).val.1,
      (rewriteS F (.del (rankS F (F.keys.getD p 0) p).val)).val.2 ++ (rewriteS (midF F p v) (.ins (rankS (midF F p v) v p).val p)).val.2) := rfl
  have s2 : (assignS F p v).cost = 1 + ((rankS F (F.keys.getD p 0) p).cost + ((rewriteS F (.del (rankS F (F.keys.getD p 0) p).val)).cost + (1 + ((rankS (midF F p v) v p).cost +
      ((rewriteS (midF F p v) (.ins (rankS (midF F p v) v p).val p)).cost + ((rewriteS F (.del (rankS F (F.keys.getD p 0) p).val)).val.2.length + 1 + 0)))))) := rfl
  have key : (Mem.std.key (thin F).keys p).val = F.keys.getD p 0 ∧ (Mem.std.key (thin F).keys p).cost = 1 := ⟨rfl, rfl⟩
  have put : ∀ ks : Array ℤ, (Mem.std.putKey ks p v).val = ks.setIfInBounds p v ∧ (Mem.std.putKey ks p v).cost = 1 := fun ks => ⟨rfl, rfl⟩
  have fields : (thin F).own = F.own ∧ (thin F).s = F.gap.s ∧ (thin F).w = F.gap.w ∧ (thin F).tree = thinL F.gap.lay := ⟨rfl, rfl, rfl, rfl⟩
  set D := (rewriteS F (.del (rankS F (F.keys.getD p 0) p).val)).val with hD
  have parts : (thin D.1).own = (midF F p v).own ∧ (thin D.1).s = (midF F p v).gap.s ∧ (thin D.1).w = (midF F p v).gap.w ∧ (thin D.1).h = (midF F p v).gap.H ∧
      (thin D.1).tree = thinL (midF F p v).gap.lay := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have em' : (⟨(midF F p v).gap.s, (midF F p v).gap.H, (midF F p v).gap.w, thinL (midF F p v).gap.lay, (midF F p v).own, (thin D.1).keys.setIfInBounds p v⟩ : FileT) = thin (midF F p v) := rfl
  refine ⟨?_, ?_⟩
  · rw [s1]
    simp only [assignT, assignM, val_bind, val_pure, val_appendL, key.1, (put _).1, p1, fields.1, fields.2.1, fields.2.2.1, fields.2.2.2, d1, em', q1, parts.1, parts.2.1, parts.2.2.1, parts.2.2.2.1, parts.2.2.2.2, i1]
  · rw [s2]
    simp only [assignT, assignM, cost_bind, cost_tick, cost_pure, cost_appendL, key.1, key.2, (put _).1, (put _).2, p1, fields.1, fields.2.1, fields.2.2.1, fields.2.2.2, d1, em', q1, parts.1, parts.2.1, parts.2.2.1, parts.2.2.2.1, parts.2.2.2.2]
    omega

/-! ### The build -/

theorem buildT_eq (A : List ℤ) : (buildT A).val = thin (buildS A).val ∧ (buildT A).cost ≤ 2 * (buildS A).cost := by
  refine ⟨by simp only [buildT, val_bind, val_pure, numsT_val]; rfl, ?_⟩
  obtain ⟨ks, hK, -⟩ := (buildS_spec A).1
  have n1 := numsT_cost hK.gap.good
  have c1 : (buildS A).val.own.size + 1 ≤ (buildS A).cost := by
    simp only [buildS, val_bind, val_pure, cost_bind, cost_tick, cost_pure, val_toArrayL, cost_toArrayL, List.size_toArray]
    omega
  have c2 : (buildS A).val.own.size = slotN A.length := by rw [← (buildS_spec A).1.length_slots]; exact (Array.length_toList ..).symm
  have c3 : 2 * 2 ^ slotH A.length ≤ slotN A.length := Nat.mul_le_mul_right _ (by have := two_le_lg A.length; unfold slotS; omega)
  simp only [buildT, cost_bind, cost_pure]
  omega

end RangeLIS.PaperText.Below.TextFile
