import RangeLIS.PaperText.GFileStep

/-!
# The file never reads or writes outside of its arrays

A `Mem` that is `Ok` is right inside of an array.  Outside it may return anything and take any number of steps.  **`assign_mem`**: on every such memory an assignment gives the same result in the same number of steps.  If a program made one access outside, also one whose value
it does not use, then a memory that takes one step more for it would change the number of steps (`outside_seen`).  The build makes its arrays from lists and has no access by number.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below.TextFile
open RangeLIS.BelowHalf RangeLIS.Steps RangeLIS.Gap

theorem steps_ext {α : Type} {a b : Steps α} (h : a.val = b.val) (h' : a.cost = b.cost) : a = b := by
  cases a; cases b; simp only at h h'; subst h; subst h'; rfl

theorem bind_same {α β : Type} (m : Steps α) {f g : α → Steps β} (h : f m.val = g m.val) : m >>= f = m >>= g :=
  steps_ext (by rw [val_bind, val_bind, h]) (by rw [cost_bind, cost_bind, h])

variable {M : Mem}

theorem search_same {P P' : ℕ → Steps Bool} : ∀ (k lo hi : ℕ), hi - lo ≤ k → (∀ i, lo ≤ i → i < hi → P' i = P i) → TreeAlg.searchS P' lo hi = TreeAlg.searchS P lo hi := by
  intro k
  induction k with
  | zero =>
    intro lo hi hk h
    have : ¬ lo < hi := by omega
    rw [TreeAlg.searchS.eq_1 P' lo hi, TreeAlg.searchS.eq_1 P lo hi]
    simp only [this, dite_false]
  | succ k ih =>
    intro lo hi hk h
    rw [TreeAlg.searchS.eq_1 P' lo hi, TreeAlg.searchS.eq_1 P lo hi]
    by_cases hl : lo < hi
    · simp only [hl, dite_true, h ((lo + hi) / 2) (by omega) (by omega), ih lo ((lo + hi) / 2) (by omega) fun i h1 h2 => h i h1 (by omega),
        ih ((lo + hi) / 2 + 1) hi (by omega) fun i h1 h2 => h i (by omega) h2]
    · simp only [hl, dite_false]

variable {A : List ℤ} {ks : List ℕ} {F : File}

/-- The slot of the element with rank `m` is a slot of the file, and it holds this element. -/
theorem seat_in (h : Keeps A ks F) {m : ℕ} (hm : m < ks.length) :
    (seatT F.gap.s F.gap.w 0 m (thinL F.gap.lay)).val < F.own.size ∧ F.own.getD (seatT F.gap.s F.gap.w 0 m (thinL F.gap.lay)).val none = some ks[m] := by
  have hc : m < F.gap.lay.cnt := by rw [h.gap.cnt, List.length_map]; exact hm
  obtain ⟨⟨X, x, Y, a1, a2, a3⟩, -⟩ := findLay_spec 0 m h.gap.good hc
  rw [Nat.zero_add] at a3
  have hx : x = (ks[m] : ℤ) := by
    have e1 : ks.map (Nat.cast : ℕ → ℤ) = (ks.map (Nat.cast : ℕ → ℤ)).take m ++ x :: vals Y := by
      conv_lhs => rw [← h.gap.elems_eq, ← vals_slots (slotS A.length), a1, vals_append, a2, h.gap.elems_eq]
      rfl
    have e2 := congrArg (fun l => l[m]?) e1
    simp only [List.getElem?_map, List.getElem?_eq_getElem hm, Option.map_some] at e2
    rw [List.getElem?_append_right (by simp), List.length_take, List.length_map, min_eq_left hm.le, Nat.sub_self] at e2
    simpa using e2.symm
  have ho : F.own.toList = X.map decode ++ decode (some x) :: Y.map decode := by
    have := h.own
    rw [a1] at this
    simpa [File.slots] using this
  have hg := getD_mid ho
  have hl := congrArg List.length ho
  rw [List.length_map] at hg
  rw [Array.length_toList, List.length_append, List.length_map, List.length_cons] at hl
  rw [seatT_eq, h.gap.s_eq, h.gap.w_eq, a3]
  exact ⟨by omega, by rw [hg, hx]; rfl⟩

theorem place_mem (hM : M.Ok) (h : Keeps A ks F) (v : ℤ) (p : ℕ) : placeT M (thin F) v p = placeT Mem.std (thin F) v p := by
  have e : (thin F).tree.num = ks.length := by rw [show (thin F).tree.num = F.gap.lay.cnt from num_thinL _, h.gap.cnt, List.length_map]
  unfold placeT
  rw [e]
  refine bind_same _ (search_same _ 0 _ le_rfl fun m _ hm => ?_)
  obtain ⟨s1, s2⟩ := seat_in h hm
  have k1 : ks[m] < F.keys.size := by rw [h.keys, List.size_toArray]; exact h.lt _ (List.getElem_mem hm)
  unfold probeT
  refine bind_same _ (bind_same _ ?_)
  have a : M.slot (thin F).own (seatT (thin F).s (thin F).w 0 m (thin F).tree).val = Mem.std.slot (thin F).own (seatT (thin F).s (thin F).w 0 m (thin F).tree).val := hM.slot _ _ s1
  rw [a]
  refine bind_same _ ?_
  have b : (Mem.std.slot (thin F).own (seatT (thin F).s (thin F).w 0 m (thin F).tree).val).val = some ks[m] := s2
  rw [b, Option.getD_some]
  have c : M.key (thin F).keys ks[m] = Mem.std.key (thin F).keys ks[m] := hM.key _ _ k1
  rw [c]

/-! ### New contents -/

theorem gather_mem (hM : M.Ok) (own : Array (Option ℕ)) (off : ℕ) : ∀ k : ℕ, off + k ≤ own.size → ∀ acc : List ℤ, gatherT M own off k acc = gatherT Mem.std own off k acc
  | 0, _, _ => rfl
  | k + 1, h, acc => by
    have ih := gather_mem hM own off k (by omega)
    simp only [gatherT, hM.slot own (off + k) (by omega), ih]

theorem spread_mem (hM : M.Ok) {s j : ℕ} {own : Array (Option ℕ)} {off : ℕ} {t : Lay} (h : At s own off t) (hg : Good s j t) (m i : ℕ) (y : ℤ) :
    spreadT M own s j (2 ^ j) off m i y = spreadT Mem.std own s j (2 ^ j) off m i y := by
  simp only [spreadT, gather_mem hM own off _ (h.inside hg)]

theorem putIn_mem (hM : M.Ok) {s : ℕ} {own : Array (Option ℕ)} (y : ℤ) : ∀ {t : Lay} {j : ℕ} (off i : ℕ), At s own off t → Good s j t →
    putInT M own s y j (2 ^ j) off i (thinL t) = putInT Mem.std own s y j (2 ^ j) off i (thinL t)
  | .leaf m xs, 0, off, i, h, hg => by
    have := spread_mem hM h hg m i y
    simp only [pow_zero] at this
    simp only [thinL, putInT, this]
  | .node m l r, j + 1, off, i, h, hg => by
    simp only [thinL, putInT, half_pow, Nat.add_sub_cancel, putIn_mem hM y off i h.left hg.2.2.1, putIn_mem hM y (off + s * 2 ^ j) (i - (thinL l).num) (h.right hg.2.2.1) hg.2.2.2, spread_mem hM h hg m i y]
  | .leaf .., j + 1, _, _, _, h => h.elim
  | .node .., 0, _, _, _, h => h.elim

theorem takeOut_mem (hM : M.Ok) {s : ℕ} {own : Array (Option ℕ)} : ∀ {t : Lay} {j : ℕ} (off i : ℕ), At s own off t → Good s j t →
    takeOutT M own s (2 ^ j) off i (thinL t) = takeOutT Mem.std own s (2 ^ j) off i (thinL t)
  | .leaf m xs, 0, off, i, h, hg => by
    have := h.inside hg
    simp only [thinL, takeOutT, gather_mem hM own off s (by simpa using this)]
  | .node m l r, j + 1, off, i, h, hg => by
    simp only [thinL, takeOutT, half_pow, takeOut_mem hM off i h.left hg.2.2.1, takeOut_mem hM (off + s * 2 ^ j) (i - (thinL l).num) (h.right hg.2.2.1) hg.2.2.2]
  | .leaf .., j + 1, _, _, _, h => h.elim
  | .node .., 0, _, _, _, h => h.elim

/-! ### Events -/

theorem fill_mem (hM : M.Ok) (own : Array (Option ℕ)) (acc : List Phase) : ∀ ws : Moves, (∀ m ∈ ws, m.1 < own.size) → fillT M own ws acc = fillT Mem.std own ws acc
  | [], _ => rfl
  | m :: ws, h => by
    simp only [fillT, fill_mem hM own acc ws fun x hx => h x (List.mem_cons_of_mem _ hx), hM.slot own m.1 (h m List.mem_cons_self)]

theorem empty_mem (hM : M.Ok) (own : Array (Option ℕ)) (acc : List Phase) : ∀ ws : Moves, (∀ m ∈ ws, m.1 < own.size) → emptyT M own ws acc = emptyT Mem.std own ws acc
  | [], _ => rfl
  | m :: ws, h => by
    simp only [emptyT, empty_mem hM own acc ws fun x hx => h x (List.mem_cons_of_mem _ hx), hM.slot own m.1 (h m List.mem_cons_self)]

theorem write_mem (hM : M.Ok) : ∀ (ws : Moves) (a : Array (Option ℕ)), (∀ m ∈ ws, m.1 < a.size) → writeT M a ws = writeT Mem.std a ws
  | [], _, _ => rfl
  | m :: ws, a, h => by
    unfold writeT
    refine bind_same _ ?_
    rw [hM.put a m.1 _ (h m List.mem_cons_self)]
    refine bind_same _ (write_mem hM ws _ fun x hx => ?_)
    have : (Mem.std.put a m.1 (decode m.2)).val.size = a.size := Array.size_setIfInBounds ..
    rw [this]; exact h x (List.mem_cons_of_mem _ hx)

theorem renew_mem (hM : M.Ok) (F : FileT) (R : Cnt × Moves) (h : ∀ m ∈ R.2, m.1 < F.own.size) : renewT M F R = renewT Mem.std F R := by
  simp only [renewT, fill_mem hM F.own _ R.2 h, empty_mem hM F.own _ R.2 h, write_mem hM R.2 F.own h]

theorem wr_mem : ∀ (cs : Arr) (off : ℕ), ∀ m ∈ wr off cs, m.1 < off + cs.length
  | [], _, _, h => by cases h
  | c :: cs, off, m, h => by
    rw [List.length_cons]
    rcases List.mem_cons.1 h with rfl | h
    · simp only; omega
    · have := wr_mem cs (off + 1) m h; omega

/-- The new contents are for slots of the file. -/
theorem turns_in {own : Array (Option ℕ)} {S S' : Arr} {ws : Moves} (ho : own.toList = S.map decode) (h : Turns 0 S S' ws) : ∀ m ∈ ws, m.1 < own.size := by
  obtain ⟨X, o, n, Y, rfl, -, h3, rfl⟩ := h
  intro m hm
  have := wr_mem n _ m hm
  have l := congrArg List.length ho
  simp only [Array.length_toList, List.length_map, List.length_append] at l
  omega

/-! ### An assignment -/

theorem del_mem (hM : M.Ok) (h : Keeps A ks F) {k : ℕ} (hk : k < ks.length) :
    takeOutT M F.own F.gap.s F.gap.w 0 k (thinL F.gap.lay) = takeOutT Mem.std F.own F.gap.s F.gap.w 0 k (thinL F.gap.lay) ∧
      let R := (takeOutT Mem.std F.own F.gap.s F.gap.w 0 k (thinL F.gap.lay)).val
      renewT M (thin F) R = renewT Mem.std (thin F) R := by
  have hc : k < F.gap.lay.cnt := by rw [h.gap.cnt, List.length_map]; exact hk
  have r := at_root h
  rw [h.gap.s_eq, h.gap.w_eq]
  refine ⟨takeOut_mem hM 0 k r h.gap.good, renew_mem hM _ _ ?_⟩
  rw [(takeOutT_eq (fits A.length).pos 0 k r h.gap.good hc).1]
  exact turns_in h.own (delLay_spec 0 k h.gap.good hc).2.2.2.1

theorem ins_mem (hM : M.Ok) (h : Keeps A ks F) (p : ℤ) {k : ℕ} (hk : k ≤ ks.length) (room : ks.length < A.length) :
    putInT M F.own F.gap.s p F.gap.H F.gap.w 0 k (thinL F.gap.lay) = putInT Mem.std F.own F.gap.s p F.gap.H F.gap.w 0 k (thinL F.gap.lay) ∧
      let R := (putInT Mem.std F.own F.gap.s p F.gap.H F.gap.w 0 k (thinL F.gap.lay)).val
      renewT M (thin F) R = renewT Mem.std (thin F) R := by
  have hc : F.gap.lay.cnt = ks.length := by rw [h.gap.cnt, List.length_map]
  have cap := (fits A.length).cap
  have r := at_root h
  rw [h.gap.s_eq, h.gap.w_eq, h.gap.H_eq]
  refine ⟨putIn_mem hM p 0 k r h.gap.good, renew_mem hM _ _ ?_⟩
  rw [(putInT_eq p 0 k r h.gap.good (by omega) (by omega)).1]
  exact turns_in h.own (insLay_spec p 0 k h.gap.good (by omega) (by omega)).2.2.2.1

/-- **No access outside of an array**: on every memory that is right inside of the arrays, an assignment has the same result and the same number of steps. -/
theorem assign_mem (hM : M.Ok) (h : FileInv A F) {p : ℕ} (hp : p < A.length) (v : ℤ) : assignM M (thin F) p v = assignT (thin F) p v := by
  obtain ⟨ks, ks₁, hK, hn, hk, hE, hn₁, hk₁⟩ := mid_ok h hp v
  have hl : (A.set p v).length = A.length := List.length_set ..
  have sz : F.keys.size = A.length := by rw [hK.keys]; exact List.size_toArray ..
  obtain ⟨p1, -⟩ := placeT_eq F (F.keys.getD p 0) p
  obtain ⟨d1, -⟩ := del_half hK hk
  obtain ⟨q1, -⟩ := placeT_eq (midF F p v) v p
  obtain ⟨m1, m2⟩ := del_mem hM hK hk
  obtain ⟨n1, n2⟩ := ins_mem hM hE (p : ℤ) hk₁ (by omega)
  have g1 := place_mem hM hK (F.keys.getD p 0) p
  have g2 := place_mem hM hE v p
  have k1 : M.key (thin F).keys p = Mem.std.key (thin F).keys p := hM.key _ _ (by rw [← sz] at hp; exact hp)
  set D := (rewriteS F (.del (rankS F (F.keys.getD p 0) p).val)).val with hD
  have k2 : M.putKey (thin D.1).keys p v = Mem.std.putKey (thin D.1).keys p v := hM.putKey _ _ _ (by change p < F.keys.size; omega)
  have key : (Mem.std.key (thin F).keys p).val = F.keys.getD p 0 := rfl
  have put : ∀ ks : Array ℤ, (Mem.std.putKey ks p v).val = ks.setIfInBounds p v := fun ks => rfl
  have fields : (thin F).own = F.own ∧ (thin F).s = F.gap.s ∧ (thin F).w = F.gap.w ∧ (thin F).tree = thinL F.gap.lay := ⟨rfl, rfl, rfl, rfl⟩
  have parts : (thin D.1).own = (midF F p v).own ∧ (thin D.1).s = (midF F p v).gap.s ∧ (thin D.1).w = (midF F p v).gap.w ∧ (thin D.1).h = (midF F p v).gap.H ∧
      (thin D.1).tree = thinL (midF F p v).gap.lay := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have em : (⟨(midF F p v).gap.s, (midF F p v).gap.H, (midF F p v).gap.w, thinL (midF F p v).gap.lay, (midF F p v).own, (thin D.1).keys.setIfInBounds p v⟩ : FileT) = thin (midF F p v) := rfl
  refine steps_ext ?_ ?_
  · simp only [assignT, assignM, val_bind, val_pure, val_appendL, k1, key, g1, p1, fields.1, fields.2.1, fields.2.2.1, fields.2.2.2, m1, m2, d1, k2, put, parts.1, parts.2.1, parts.2.2.1, parts.2.2.2.1, parts.2.2.2.2, em, g2, q1, n1, n2]
  · simp only [assignT, assignM, cost_bind, k1, key, g1, p1, fields.1, fields.2.1, fields.2.2.1, fields.2.2.2, m1, m2, d1, k2, put, parts.1, parts.2.1, parts.2.2.1, parts.2.2.2.1, parts.2.2.2.2, em, g2, q1, n1, n2]

/-- A memory that takes one step more outside of the slots is `Ok`, and it notices one read there: so the hypothesis of `assign_mem` excludes nothing that it should not. -/
theorem outside_seen : ∃ M : Mem, M.Ok ∧ ∀ (own : Array (Option ℕ)) (i : ℕ), own.size ≤ i → (M.slot own i).cost = (Mem.std.slot own i).cost + 1 := by
  refine ⟨{ Mem.std with slot := fun a i => if i < a.size then Mem.std.slot a i else do tick; Mem.std.slot a i }, ⟨fun a i h => ite_eq_left h, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩, fun own i h => ?_⟩
  have : ¬ i < own.size := by omega
  simp only [this, ite_false, cost_bind, cost_tick]
  exact Nat.add_comm _ _

end RangeLIS.PaperText.Below.TextFile
