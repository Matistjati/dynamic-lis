import RangeLIS.PaperText.GFileRun

/-!
# The sentences on time in the proof of `lem:file`, one by one

* **`ranks_T`**: "the element with a given rank `i` is found in `O(Lg)` time", and "the place of a key … takes `O(Lg²)` time", for the programs `seatT`, `placeT`.
* `oldT`, `newT`: the slots that an assignment rewrites, in its deletion and in its insertion.  **`moves_T`**: the deletion rewrites `s` slots, the insertion at most `X`; "the number of events is at most twice the number of slots that are rewritten"; and "an assignment takes
  `O(Lg²)` time for the two searches and the paths, and `O(1)` time for each slot that it rewrites".
* **`rewritten_T`**: "for every `t` the first `t` assignments rewrite `t · O(Lg²)` slots".
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below.TextFile
open RangeLIS.BelowHalf RangeLIS.Steps RangeLIS.Gap
open RangeLIS.PivotAlg (lg)

/-! ### Ranks and places -/

/-- `ks` are the positions in the order of the file.  The slot of the element with rank `i` (from 0) is found in `Lg + 1` steps.  The place of the key of `p` is the number of smaller keys, `p` need not be in the file; it is found in `3 Lg² + 9 Lg + 6` steps. -/
theorem ranks_T {A : List ℤ} {G : FileT} (h : FileInvT A G) : ∃ ks : List ℕ, ks.Perm (List.range A.length) ∧ ks.Pairwise (KeyLt A) ∧
    (∀ (i : ℕ) (hi : i < ks.length), G.own.getD (seatT G.s G.w 0 i G.tree).val none = some ks[i] ∧ (seatT G.s G.w 0 i G.tree).cost ≤ lg A.length + 1) ∧
    ∀ p : ℕ, (placeT Mem.std G (A.getD p 0) p).val ≤ ks.length ∧ (∀ (m : ℕ) (hm : m < ks.length), m < (placeT Mem.std G (A.getD p 0) p).val ↔ KeyLt A ks[m] p) ∧
      (placeT Mem.std G (A.getD p 0) p).cost ≤ 3 * (lg A.length ^ 2 + 3 * lg A.length + 2) := by
  obtain ⟨F, rfl, ks, hK, perm⟩ := h
  refine ⟨ks, perm, hK.sorted, fun i hi => ⟨(seat_in hK hi).2, ?_⟩, fun p => ?_⟩
  · have hc : i < F.gap.lay.cnt := by rw [hK.gap.cnt, List.length_map]; exact hi
    have h1 := (findLay_spec 0 i hK.gap.good hc).2
    have h2 := slotH_le A.length
    change (seatT F.gap.s F.gap.w 0 i (thinL F.gap.lay)).cost ≤ _
    rw [seatT_eq, hK.gap.s_eq, hK.gap.w_eq]
    omega
  · obtain ⟨a1, a2⟩ := placeT_eq F (A.getD p 0) p
    obtain ⟨b1, b2, b3⟩ := rankS_spec hK p
    rw [a1]
    exact ⟨b1, b2, by omega⟩

/-! ### The slots that are rewritten -/

/-- The slots that the deletion in `A[p] := v` rewrites, with their new contents. -/
def oldT (G : FileT) (p : ℕ) : Moves := (takeOutT Mem.std G.own G.s G.w 0 (placeT Mem.std G (G.keys.getD p 0) p).val G.tree).val.2

/-- The file between the deletion and the insertion, with the new key. -/
def halfT (G : FileT) (p : ℕ) (v : ℤ) : FileT :=
  let G' := (renewT Mem.std G (takeOutT Mem.std G.own G.s G.w 0 (placeT Mem.std G (G.keys.getD p 0) p).val G.tree).val).val.1
  ⟨G'.s, G'.h, G'.w, G'.tree, G'.own, G'.keys.setIfInBounds p v⟩

/-- The slots that the insertion in `A[p] := v` rewrites, with their new contents. -/
def newT (G : FileT) (p : ℕ) (v : ℤ) : Moves :=
  let E := halfT G p v
  (putInT Mem.std E.own E.s p E.h E.w 0 (placeT Mem.std E v p).val E.tree).val.2

theorem fill_len (own : Array (Option ℕ)) (acc : List Phase) : ∀ ws : Moves, (fillsS own ws acc).val.length ≤ ws.length + acc.length
  | [] => by simp [fillsS]
  | m :: ws => by
    have := fill_len own acc ws
    simp only [fillsS, val_bind, val_pure, List.length_cons]
    split <;> try split_ifs
    all_goals first | omega | (simp only [List.length_cons]; omega)

theorem empty_len (own : Array (Option ℕ)) (acc : List Phase) : ∀ ws : Moves, (clearsS own ws acc).val.length ≤ ws.length + acc.length
  | [] => by simp [clearsS]
  | m :: ws => by
    have := empty_len own acc ws
    simp only [clearsS, val_bind, val_pure, List.length_cons]
    split <;> try split_ifs
    all_goals first | omega | (simp only [List.length_cons]; omega)

theorem len_wr : ∀ (cs : Arr) (off : ℕ), (wr off cs).length = cs.length
  | [], _ => rfl
  | c :: cs, off => by rw [wr, List.length_cons, List.length_cons, len_wr cs]

theorem turns_len {S S' : Arr} {ws : Moves} (h : Turns 0 S S' ws) : ws.length ≤ S.length := by
  obtain ⟨X, o, n, Y, rfl, -, h3, rfl⟩ := h
  rw [len_wr]
  simp only [List.length_append]
  omega

variable {A : List ℤ} {F : File}

/-- What one assignment rewrites, against the library's file. -/
theorem moves_eq (h : FileInv A F) {p : ℕ} (hp : p < A.length) (v : ℤ) :
    (oldT (thin F) p).length = slotS A.length ∧ (newT (thin F) p v).length ≤ slotN A.length ∧
      (oldT (thin F) p).length + (newT (thin F) p v).length + (assignS F p v).val.1.pot ≤ F.pot + (2 * slotH A.length + 2) * slotS A.length ∧
      (assignS F p v).val.2.length ≤ 2 * ((oldT (thin F) p).length + (newT (thin F) p v).length) ∧
      (assignT (thin F) p v).cost ≤ 22 * lg A.length ^ 2 + 33 * ((oldT (thin F) p).length + (newT (thin F) p v).length) := by
  obtain ⟨ks, ks₁, hK, hn, hk, hE, hn₁, hk₁⟩ := mid_ok h hp v
  have hl : (A.set p v).length = A.length := List.length_set ..
  have hs : 1 ≤ slotS A.length := (fits A.length).pos
  have cap := (fits A.length).cap
  have hc : (rankS F (F.keys.getD p 0) p).val < F.gap.lay.cnt := by rw [hK.gap.cnt, List.length_map]; exact hk
  have hc₁ : (midF F p v).gap.lay.cnt = ks₁.length := by rw [hE.gap.cnt, List.length_map]
  have gE := hE.gap; rw [hl] at gE
  have rE := at_root hE; rw [hl] at rE
  obtain ⟨p1, p2⟩ := placeT_eq F (F.keys.getD p 0) p
  obtain ⟨q1, q2⟩ := placeT_eq (midF F p v) v p
  have ek : F.keys.getD p 0 = A.getD p 0 := by rw [hK.keys]; simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
  have r1 := (rankS_spec hK p).2.2
  rw [← ek] at r1
  have r2 := (rankS_spec hE p).2.2
  rw [getD_set_self A v hp, hl] at r2
  -- the deletion
  obtain ⟨-, -, -, dt, dp, dl, dc⟩ := delLay_spec 0 (rankS F (F.keys.getD p 0) p).val hK.gap.good hc
  obtain ⟨a1, a2⟩ := takeOutT_eq hs 0 (rankS F (F.keys.getD p 0) p).val (at_root hK) hK.gap.good hc
  set D := delLay (slotS A.length) (2 ^ slotH A.length) 0 (rankS F (F.keys.getD p 0) p).val F.gap.lay with hD
  have g1 : (rewriteS F (.del (rankS F (F.keys.getD p 0) p).val)).val = (⟨⟨F.gap.n, F.gap.s, F.gap.H, F.gap.w, D.val.1⟩, (ownS F.own D.val.2).val, F.keys⟩, (clearsS F.own D.val.2 (fillsS F.own D.val.2 []).val).val) := by
    simp only [rewriteS, gapStep, hK.gap.s_eq, hK.gap.w_eq, hc, ite_true, val_bind, val_pure, ← hD]
  have m1 : (midF F p v).gap = ⟨F.gap.n, F.gap.s, F.gap.H, F.gap.w, D.val.1⟩ := by unfold midF; rw [g1]
  -- the insertion
  obtain ⟨-, -, -, it, ip, il, ic⟩ := insLay_spec (p : ℤ) 0 (rankS (midF F p v) v p).val gE.good (by omega) (by omega)
  obtain ⟨b1, b2⟩ := putInT_eq (p : ℤ) 0 (rankS (midF F p v) v p).val rE gE.good (by omega) (by omega)
  set I := insLay (slotS A.length) p (slotH A.length) (2 ^ slotH A.length) 0 (rankS (midF F p v) v p).val (midF F p v).gap.lay with hI
  have g2 : (rewriteS (midF F p v) (.ins (rankS (midF F p v) v p).val p)).val = (⟨⟨(midF F p v).gap.n, (midF F p v).gap.s, (midF F p v).gap.H, (midF F p v).gap.w, I.val.1⟩, (ownS (midF F p v).own I.val.2).val, (midF F p v).keys⟩,
      (clearsS (midF F p v).own I.val.2 (fillsS (midF F p v).own I.val.2 []).val).val) := by
    have c : (midF F p v).gap.lay.cnt < (midF F p v).gap.n ∧ (rankS (midF F p v) v p).val ≤ (midF F p v).gap.lay.cnt := by rw [gE.n_eq]; omega
    simp only [rewriteS, gapStep, ite_eq_left c, val_bind, val_pure, gE.s_eq, gE.w_eq, gE.H_eq, ← hI]
  -- the programs
  have t1 : (takeOutT Mem.std (thin F).own (thin F).s (thin F).w 0 (placeT Mem.std (thin F) ((thin F).keys.getD p 0) p).val (thin F).tree) = takeOutT Mem.std F.own (slotS A.length) (2 ^ slotH A.length) 0 (rankS F (F.keys.getD p 0) p).val (thinL F.gap.lay) := by
    rw [← hK.gap.s_eq, ← hK.gap.w_eq, ← p1]; rfl
  have eh : halfT (thin F) p v = thin (midF F p v) := by
    unfold halfT
    have := (del_half hK hk).1
    rw [hK.gap.s_eq, hK.gap.w_eq] at this
    simp only [t1, this]; rfl
  have t2 : (putInT Mem.std (thin (midF F p v)).own (thin (midF F p v)).s p (thin (midF F p v)).h (thin (midF F p v)).w 0 (placeT Mem.std (thin (midF F p v)) v p).val (thin (midF F p v)).tree) =
      putInT Mem.std (midF F p v).own (slotS A.length) p (slotH A.length) (2 ^ slotH A.length) 0 (rankS (midF F p v) v p).val (thinL (midF F p v).gap.lay) := by
    rw [← gE.s_eq, ← gE.w_eq, ← gE.H_eq, ← q1]; rfl
  have o1 : oldT (thin F) p = D.val.2 := by unfold oldT; rw [t1, a1]
  have o2 : newT (thin F) p v = I.val.2 := by unfold newT; simp only [eh]; rw [t2, b1]
  have s1 : (assignS F p v).val = ((rewriteS (midF F p v) (.ins (rankS (midF F p v) v p).val p)).val.1,
      (rewriteS F (.del (rankS F (F.keys.getD p 0) p).val)).val.2 ++ (rewriteS (midF F p v) (.ins (rankS (midF F p v) v p).val p)).val.2) := rfl
  have e1 : (rewriteS F (.del (rankS F (F.keys.getD p 0) p).val)).val.2.length ≤ 2 * D.val.2.length := by
    rw [g1]
    have h1 := empty_len F.own (fillsS F.own D.val.2 []).val D.val.2
    have h2 := fill_len F.own [] D.val.2
    rw [List.length_nil] at h2
    dsimp only; omega
  have e2 : (rewriteS (midF F p v) (.ins (rankS (midF F p v) v p).val p)).val.2.length ≤ 2 * I.val.2.length := by
    rw [g2]
    have h1 := empty_len (midF F p v).own (fillsS (midF F p v).own I.val.2 []).val I.val.2
    have h2 := fill_len (midF F p v).own [] I.val.2
    rw [List.length_nil] at h2
    dsimp only; omega
  rw [o1, o2]
  refine ⟨dl, ?_, ?_, ?_, ?_⟩
  · have := turns_len it
    rw [gE.good.length_slots] at this; exact this
  · have hp0 : F.pot = 2 * slotS A.length * Gap.pot (slotS A.length) (slotH A.length) F.gap.lay := by unfold File.pot; rw [hK.gap.s_eq, hK.gap.H_eq]
    have hp1 : (assignS F p v).val.1.pot = 2 * slotS A.length * Gap.pot (slotS A.length) (slotH A.length) I.val.1 := by
      rw [s1, g2]; unfold File.pot; dsimp only; rw [gE.s_eq, gE.H_eq]
    have hp2 : (midF F p v).gap.lay = D.val.1 := by rw [m1]
    rw [hp2] at ip
    have mono := Nat.mul_le_mul_left (2 * slotS A.length) dp
    have ring1 : (2 * slotH A.length + 2) * slotS A.length = (2 * slotH A.length + 1) * slotS A.length + slotS A.length := by ring
    rw [hp0, hp1, ring1]
    omega
  · rw [s1, List.length_append]; omega
  · have hH := slotH_le A.length
    have two := two_le_lg A.length
    have sq : 2 * lg A.length ≤ lg A.length ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ two
    have n1 := (renewT_eq F (thinL D.val.1) D.val.2).2
    have n2 := (renewT_eq (midF F p v) (thinL I.val.1) I.val.2).2
    have total : (assignT (thin F) p v).cost = 1 + (1 + ((placeT Mem.std (thin F) (F.keys.getD p 0) p).cost +
        ((takeOutT Mem.std F.own (slotS A.length) (2 ^ slotH A.length) 0 (rankS F (F.keys.getD p 0) p).val (thinL F.gap.lay)).cost + ((6 * D.val.2.length + 4) +
          (1 + ((placeT Mem.std (thin (midF F p v)) v p).cost + ((putInT Mem.std (midF F p v).own (slotS A.length) p (slotH A.length) (2 ^ slotH A.length) 0 (rankS (midF F p v) v p).val (thinL (midF F p v).gap.lay)).cost +
            ((6 * I.val.2.length + 4) + ((rewriteS F (.del (rankS F (F.keys.getD p 0) p).val)).val.2.length + 1 + 0))))))))) := by
      have key : (Mem.std.key (thin F).keys p).val = (thin F).keys.getD p 0 ∧ (Mem.std.key (thin F).keys p).cost = 1 := ⟨rfl, rfl⟩
      have put : ∀ ks : Array ℤ, (Mem.std.putKey ks p v).val = ks.setIfInBounds p v ∧ (Mem.std.putKey ks p v).cost = 1 := fun ks => ⟨rfl, rfl⟩
      obtain ⟨d1, -⟩ := del_half hK hk
      have fields : (thin F).own = F.own ∧ (thin F).s = F.gap.s ∧ (thin F).w = F.gap.w ∧ (thin F).tree = thinL F.gap.lay := ⟨rfl, rfl, rfl, rfl⟩
      have n1' := n1
      rw [← a1, ← hK.gap.s_eq, ← hK.gap.w_eq] at n1'
      have n2' := n2
      rw [← b1, ← gE.s_eq, ← gE.w_eq, ← gE.H_eq] at n2'
      set R := (rewriteS F (.del (rankS F (F.keys.getD p 0) p).val)).val with hR
      have parts : (thin R.1).own = (midF F p v).own ∧ (thin R.1).s = (midF F p v).gap.s ∧ (thin R.1).w = (midF F p v).gap.w ∧ (thin R.1).h = (midF F p v).gap.H ∧
          (thin R.1).tree = thinL (midF F p v).gap.lay := ⟨rfl, rfl, rfl, rfl, rfl⟩
      have em : (⟨(midF F p v).gap.s, (midF F p v).gap.H, (midF F p v).gap.w, thinL (midF F p v).gap.lay, (midF F p v).own, (thin R.1).keys.setIfInBounds p v⟩ : FileT) = thin (midF F p v) := rfl
      have key0 : (thin F).keys.getD p 0 = F.keys.getD p 0 := rfl
      simp only [assignT, assignM, cost_bind, cost_tick, cost_pure, cost_appendL, key.1, key.2, key0, (put _).1, (put _).2, p1, fields.1, fields.2.1, fields.2.2.1, fields.2.2.2, d1, em, q1, parts.1, parts.2.1, parts.2.2.1, parts.2.2.2.1,
        parts.2.2.2.2, n1', n2']
      simp only [hK.gap.s_eq, hK.gap.w_eq, gE.s_eq, gE.w_eq, gE.H_eq]
    rw [total]
    omega

/-- **One assignment**: how many slots it rewrites, how many events it makes, and its time. -/
theorem moves_T {G : FileT} (h : FileInvT A G) {p : ℕ} (hp : p < A.length) (v : ℤ) :
    (oldT G p).length = 2 * lg A.length ∧ (newT G p v).length ≤ slotN A.length ∧ (assignT G p v).val.2.length ≤ 2 * ((oldT G p).length + (newT G p v).length) ∧
      (assignT G p v).cost ≤ 22 * lg A.length ^ 2 + 33 * ((oldT G p).length + (newT G p v).length) := by
  obtain ⟨F, rfl, hF⟩ := h
  obtain ⟨a, b, -, c, d⟩ := moves_eq hF hp v
  exact ⟨a, b, by rw [(assignT_eq hF hp v).1]; exact c, d⟩

/-- The number of slots that the assignments `as` rewrite together. -/
def rewrittenT : FileT → List (ℕ × ℤ) → ℕ
  | _, [] => 0
  | G, a :: as => (oldT G a.1).length + (newT G a.1 a.2).length + rewrittenT (assignT G a.1 a.2).val.1 as

theorem rewritten_pot : ∀ (as : List (ℕ × ℤ)) {A : List ℤ} {F : File}, FileInv A F → (∀ a ∈ as, a.1 < A.length) →
    rewrittenT (thin F) as ≤ F.pot + as.length * ((2 * slotH A.length + 2) * slotS A.length)
  | [], _, _, _, _ => Nat.zero_le _
  | a :: as, A, F, h, has => by
    have hp := has a List.mem_cons_self
    have hl : (A.set a.1 a.2).length = A.length := List.length_set ..
    obtain ⟨-, -, m, -, -⟩ := moves_eq h hp a.2
    have ih := rewritten_pot as (assignS_spec h hp a.2).1 fun b hb => by rw [hl]; exact has b (List.mem_cons_of_mem _ hb)
    rw [hl] at ih
    rw [rewrittenT, (assignT_eq h hp a.2).1, List.length_cons, Nat.add_mul, Nat.one_mul]
    dsimp only
    omega

/-- **"For every `t` the first `t` assignments rewrite `t · O(sh) = t · O(Lg²)` slots."**  `as` are any assignments after the build. -/
theorem rewritten_T (A : List ℤ) (as : List (ℕ × ℤ)) (has : ∀ a ∈ as, a.1 < A.length) : rewrittenT (buildT A).val as ≤ as.length * (6 * lg A.length ^ 2) := by
  obtain ⟨b1, b2, -⟩ := buildS_spec A
  have h := rewritten_pot as b1 has
  rw [b2, Nat.zero_add] at h
  rw [(buildT_eq A).1]
  refine h.trans (Nat.mul_le_mul_left _ ?_)
  have h1 := slotH_le A.length
  have h2 := two_le_lg A.length
  calc (2 * slotH A.length + 2) * slotS A.length ≤ (3 * lg A.length) * (2 * lg A.length) := Nat.mul_le_mul (by omega) le_rfl
    _ = 6 * lg A.length ^ 2 := by ring

end RangeLIS.PaperText.Below.TextFile
