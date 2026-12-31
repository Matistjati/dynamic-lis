import RangeLIS.Machine.BelowRoomPlay

/-!
# Runs in which every assignment does work

For `SafeOk` (`BelowRoomClaim.lean`) it is not enough that its hypotheses hold for a state in which the sampled index was given up (`live = none`): there an assignment changes only the file and the mirror.

`Works F z`: in the frame `F` the phase `z` finds an epoch, and at least one term of its partition that sees the point of `z` and has a state; this state is edited.
**`works_run`**: with the constants `K`, `e` of the counted theorem, for every array of `n ≥ 1` numbers and at most `n ^ a` assignments fixed in advance there is a tape on which each assignment
has at least one phase, and every phase of every assignment works.

What this does NOT say: how many tapes are like this (only that there is one); which branch inside the term is taken (a leaf that only notes the point in its log, or an event in a piece). For other `K`, `e` nothing is said.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.BelowPossible

open RangeLIS.BelowHalf RangeLIS.BelowHalf.Frame RangeLIS.BelowHalf.Frame.Layers
open RangeLIS.BelowHalf.Odds (numBits tapes drawS gridN few_bad_grid)
open RangeLIS.Machine.BelowRoom (stateAt ledgerAt frame₀)
open RangeLIS.PivotAlg (lg)
open RangeLIS.BelowHalf.Scale (side)
open scoped RangeLIS.BelowHalf.Scale

variable {a c : ℕ}

/-- The phase `z` edits the state of a term in a live epoch. -/
def Works (F : GFrame) (z : Phase) : Prop := ∃ x : EState, F.live = some x ∧ ∃ en ∈ (incidentS z.head.2 x.part).val, ∃ s : Layers.TState, x.terms.getD en.id none = some s

open Classical in
/-- **A good tape exists**, for phases that are fixed in advance. -/
theorem good_tape {n : ℕ} {f : Slots} {zs : List Phase} (hf : Proper n f) (hz : Legal n f zs) (hT : zs.length ≤ n ^ a * (4 * n)) : ∃ ω : List Bool, ω.length = numBits a c n ∧ Odds.Good 256 n f zs (drawS a c n ω).val := by
  by_contra h
  push Not at h
  have few := few_bad_grid (a := a) (c := c) hf hz hT
  rw [Finset.filter_true_of_mem fun ω m => h ω (Odds.mem_tapes.1 m)] at few
  have pos : 0 < (tapes (numBits a c n)).card := by rw [Odds.card_tapes]; positivity
  have big : 2 ≤ gridN n ^ (c + 1) := (show 2 ≤ gridN n by unfold gridN; omega).trans (Nat.le_self_pow (Nat.succ_ne_zero c) _)
  have := Nat.mul_le_mul_left (tapes (numBits a c n)).card big
  omega

section
open DynLIS.CubeOuter (Price)
open Piece (innerK pieceOps PieceGood GeoGood)

variable {VP : Piece.PieceInv _ _ _ _} {P : Price} {VG : _ → _ → _ → _ → _ → Prop} {PG : Price}

/-- As `parts_of` (`FinalParts.lean`), which does not say what the terms are. -/
theorem terms_of (hP : PieceGood (pieceOps innerK) VP P) (hG : GeoGood innerK VG PG) (a c : ℕ) : ∃ (k d : ℕ) (Inv : Ctx a c → ℕ → ℕ → Entry → (joinT leafTerms lowTerms highTerms).State → ℕ → Prop),
    (∀ i, TermGood (joinT leafTerms lowTerms highTerms) Inv i k d) ∧ Headline.BelowHalfFor a c (rangeLisS ((k + 1) * 268435456) (d + 3) a c) (Headline.Stores epochS ((k + 1) * 268435456) (d + 3) a c) := by
  obtain ⟨M⟩ := exists_tools hP a c
  let Q : Parts a c := {
    leaf := leafTerms
    low := lowTerms
    high := highTerms
    leafInv := leafInv innerK VG PG
    lowInv := lowInv M
    highInv := highInv M
    K := 4 * leafK a c PG + 20000 * M.K ^ 2 + M.highK
    e := leafE PG + 2 * M.e + M.highE
    leafGood := (leafGood hG).mono (by omega) (by omega)
    lowGood := (lowGood M).mono (by omega) (by omega)
    highGood := (highGood M).mono (Nat.le_add_left _ _) (Nat.le_add_left _ _) }
  exact ⟨Q.K, Q.e, _, join_good Q, Headline.BelowHalf_parts Q⟩

end

/-- The terms of the program keep their contracts, with the constants of the counted theorem. -/
theorem terms_good (a c : ℕ) : ∃ (k d : ℕ) (Inv : Ctx a c → ℕ → ℕ → Entry → (joinT leafTerms lowTerms highTerms).State → ℕ → Prop),
    (∀ i, TermGood (joinT leafTerms lowTerms highTerms) Inv i k d) ∧ Headline.BelowHalfFor a c (rangeLisS ((k + 1) * 268435456) (d + 3) a c) (Headline.Stores epochS ((k + 1) * 268435456) (d + 3) a c) := by
  obtain ⟨_, _, hP⟩ := Piece.pieceGood
  obtain ⟨_, _, hG⟩ := Piece.geoGood
  exact terms_of hP hG a c

/-- **At a right date the next phase works.** -/
theorem works_of {Inv : Ctx a c → ℕ → ℕ → Entry → (joinT leafTerms lowTerms highTerms).State → ℕ → Prop} {u : ℕ → ℕ} {K e s t : ℕ} {C : Ctx a c} {F : Frame epochS.State}
    (h : Fine (O := epochS) (EpochInv Inv) u K e C s t F) (ht : t < C.zs.length) : Works F C.zs[t] := by
  obtain ⟨x, φ, l1, ⟨sp, -, -, φs, -, st⟩, -⟩ := h.live
  have y : 0 < C.zs[t].head.2 ∧ C.zs[t].head.2 ≤ 2 * C.n := by
    have n := C.next ht
    split_ifs at n
    · exact (C.inside _ _ n.1).2
    · exact (C.inside _ _ n.1).2
  obtain ⟨en, he, f⟩ := sp.locate (C.zs[t].head.2 - 1) C.zs[t].head.2 (by omega) (by omega) y.2
  have has : en.term.Has (C.zs[t].head.2 - 1) C.zs[t].head.2 := by
    have m : en ∈ [en] := List.mem_singleton_self en
    rw [← f] at m
    exact of_decide_eq_true (List.mem_filter.1 m).2
  obtain ⟨z, z1, -⟩ := st en he
  refine ⟨x, l1, en, ?_, z, z1⟩
  have i := (incidentS_spec sp C.zs[t].head.2 (Account.heights_lt C.n)).1
  rw [i]
  exact List.mem_filter.2 ⟨he, decide_eq_true ⟨by have := has.1; omega, has.2.2.2.1⟩⟩

/-- **An assignment has a phase**: the cell leaves its slot. -/
theorem phases_ne {A : List ℤ} {F : File} (h : FileInv A F) {p : ℕ} (hp : p < A.length) (v : ℤ) : (assignS F p v).val.2 ≠ [] := fun e => by
  obtain ⟨c₁, f₁, c₂, f₂, h1, -, -, h2⟩ := assignS_clear_first h hp v
  rw [e] at h1
  obtain ⟨h1, -⟩ := List.append_eq_nil_iff.1 h1.symm
  rw [h1] at h2
  have l1 := h2.length_eq
  have l2 := h.holds.1.length_eq
  rw [List.length_erase_of_mem (List.mem_range.2 hp)] at l1
  change (owners F.slots).length = _ at l1
  rw [List.length_range] at l1 l2
  omega

/-- The frame does not depend on the ledger. -/
theorem frame_eq (K e a c : ℕ) (zs : List Phase) (F : GFrame) (m m' : Ledger) : (goF E zs F m).1 = (goF E zs F m').1 := (goF_index E K e a c zs F m).trans (goF_index E K e a c zs F m').symm

/-- Every assignment of `as` has a phase, and every phase works. -/
def Busy (K e a c : ℕ) (ω : List Bool) (A : List ℤ) (as : List (ℕ × ℤ)) : Prop :=
  ∀ pre x rest, as = pre ++ x :: rest → let s := stateAt K e a c ω A pre; let zs := (assignS s.1 x.1 x.2).val.2
    zs ≠ [] ∧ ∀ (t : ℕ) (h : t < zs.length), Works (goF E (zs.take t) s.2 ⟨0, 0⟩).1 zs[t]

/-- **Runs that work.** -/
theorem works_run (a c : ℕ) : ∃ K e : ℕ, Headline.BelowHalfFor a c (rangeLisS K e a c) (Headline.Stores epochS K e a c) ∧
    ∀ A : List ℤ, 1 ≤ A.length → ∀ as : List (ℕ × ℤ), (∀ x ∈ as, x.1 < A.length) → as.length ≤ A.length ^ a → ∃ ω : List Bool, ω.length = numBits a c A.length ∧ Busy K e a c ω A as := by
  obtain ⟨k, d, Inv, good, head⟩ := terms_good a c
  obtain ⟨K, hK⟩ : ∃ K, K = (k + 1) * 268435456 := ⟨_, rfl⟩
  rw [← hK] at head
  refine ⟨K, d + 3, head, fun A hA as has len => ?_⟩
  obtain ⟨f1, f2, -, f4⟩ := Odds.file_ok A as has
  obtain ⟨ω, hω, gd⟩ := good_tape (a := a) (c := c) f1 f2 (f4.trans (Nat.mul_le_mul_right _ len))
  refine ⟨ω, hω, ?_⟩
  rintro pre x rest rfl
  intro s zs
  have inv := (buildS_spec A).1
  let C : Ctx a c := ⟨A.length, (buildS A).val.slots, filePhases (buildS A).val (pre ++ x :: rest), (drawS a c A.length ω).val, hA, f1, f2, by
    rw [show (buildS A).val.slots.length = Gap.slotN A.length from inv.length_slots]; exact Gap.slotN_le' hA, by rw [Odds.drawS_val, Odds.length_words], gd⟩
  have file := (file_run A pre fun y hy => has y (List.mem_append_left _ hy)).1
  have hx : x.1 < A.length := has x (List.mem_append_right _ List.mem_cons_self)
  have wide : (arrayRun A pre).length = A.length := by
    have l := file.length_slots
    exact length_arrayRun A pre
  refine ⟨phases_ne file (by rw [wide]; exact hx) x.2, fun t ht => ?_⟩
  have cut : C.zs = filePhases (buildS A).val pre ++ (zs ++ filePhases (assignS s.1 x.1 x.2).val.1 rest) := filePhases_append pre (x :: rest) _
  have tl : (filePhases (buildS A).val pre).length + t < C.zs.length := by rw [cut, List.length_append, List.length_append]; omega
  have tk : C.zs.take ((filePhases (buildS A).val pre).length + t) = filePhases (buildS A).val pre ++ zs.take t := by
    rw [cut, List.take_length_add_append, List.take_append_of_le_length ht.le]
  have gt : C.zs[(filePhases (buildS A).val pre).length + t] = zs[t] := by
    simp only [cut]
    rw [List.getElem_append_right (Nat.le_add_right _ _)]
    simp only [Nat.add_sub_cancel_left]
    rw [List.getElem_append_left ht]
  have lim := Account.limits_enough k d hA
  rw [show (k + 1) * 2 ^ 28 = K by rw [hK]; norm_num] at lim
  obtain ⟨s', fine⟩ := run_fine (epoch_good good) (C := C) lim (bits := ω) rfl (own := (buildS A).val.own) rfl _ tl.le
  have w := works_of fine tl
  rw [gt, tk] at w
  have e1 : (goF E (zs.take t) s.2 ⟨0, 0⟩).1 = ((index epochS K (d + 3) a c).pushS (startF epochS K (d + 3) a c ω A.length (buildS A).val.own).val
      (filePhases (buildS A).val pre ++ zs.take t)).val := by
    refine (frame_eq K (d + 3) a c _ _ _ (ledgerAt K (d + 3) a c ω A pre).2).trans ?_
    refine Eq.trans ?_ (goF_index epochS K (d + 3) a c _ _ ⟨(frame₀ K (d + 3) a c ω A).cost, 0⟩)
    exact (congrArg Prod.fst (goF_append E (filePhases (buildS A).val pre) (zs.take t) _ _)).symm
  rw [e1]
  exact w

end RangeLIS.Machine.BelowPossible
