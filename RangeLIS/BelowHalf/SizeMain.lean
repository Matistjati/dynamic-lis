module

public import RangeLIS.BelowHalf.SizeEpoch

/-!
# The size of the numbers that `rangeLisS` stores: the clauses hold in every state

**`sizes`**: for every array, every tape, every policy and every number of operations, the state of the service consists of

* a file (`FileSize`): numbers in the slots below `n`, at most `12 n` slots, all counts of the tree at most `n`, its elements below `n`, its parameters at most `12 n`; the keys are the numbers of
  the array and are only compared and copied,
* a frame (`FrameSize`): the mirror is the array of the slots; age below `E`, credit at most `age · U`, fixed parameters (`limits_size`, `words_size` in `SizeFrame.lean`),
* an epoch (`EpochSize`), if there is one: the partition, and leaves, low and high terms of the right size.

**To cite, use `stored_small`** (`SizeClosed.lean`): one statement for all of this, with an explicit list of the numbers (`SizeWords.lean`) and the bound `2 ^ 64 (n + 2) ^ 5`; the limits and the
credit have the factor `K (lg n) ^ e` and a bound of their own. `sizes` is a conjunction of clauses, and to see that no field is missing one has to read them all.

The number of operations does not occur: an epoch has at most `E` phases, and then it is built again from the mirror. Nothing is assumed about the tape.
The insides of the short and leg indices of `CubeBlock` are covered: their sums grow with each event, and an index has at most as many events as its version has edits (`Aged`, `SizeInside.lean`).
**Not covered**: numbers that a call makes and forgets; lengths of lists and arrays.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Frame

open scoped Scale
open Steps WaveLIS Gap
open PivotAlg (lg)
open Odds (gridN)
open Scale (side)
open Piece (innerK base placed)

/-! ### The file -/

/-- The counts of a tree of slots are at most `n`, its elements are below `n`. -/
def LayIn (n : ℕ) : Lay → Prop
  | .leaf m xs => m ≤ n ∧ ∀ x ∈ xs, 0 ≤ x ∧ x < n
  | .node m l r => m ≤ n ∧ LayIn n l ∧ LayIn n r

theorem lay_in {n s : ℕ} : ∀ {j : ℕ} {t : Lay}, Good s j t → (elems t).length ≤ n → (∀ x ∈ elems t, 0 ≤ x ∧ x < (n : ℤ)) → LayIn n t
  | 0, .leaf m xs, h, a, b => ⟨h.1.trans_le a, b⟩
  | j + 1, .node m l r, h, a, b => by
    have c := Good.cnt_eq (s := s) (j := j + 1) (t := .node m l r) h
    simp only [elems, List.length_append, List.mem_append] at a b c
    exact ⟨by simp only [Lay.cnt] at c; omega, lay_in h.2.2.1 (by omega) fun x hx => b x (Or.inl hx), lay_in h.2.2.2 (by omega) fun x hx => b x (Or.inr hx)⟩
  | 0, .node .., h, _, _ => h.elim
  | j + 1, .leaf .., h, _, _ => h.elim

/-- **All numbers of the file.** `B` is the array at present. -/
structure FileSize (n : ℕ) (B : List ℤ) (F : File) : Prop where
  keys : F.keys = B.toArray
  size : F.own.size ≤ 12 * n
  own : ∀ (i : ℕ) p, F.own.getD i none = some p → p < n
  tree : LayIn n F.gap.lay
  params : F.gap.n = n ∧ F.gap.s ≤ 12 * n ∧ F.gap.H ≤ 12 * n ∧ F.gap.w ≤ 12 * n

theorem file_size {B : List ℤ} {F : File} (hB : 0 < B.length) (h : FileInv B F) : FileSize B.length B F := by
  have p := h.holds.proper
  have l := h.length_slots
  obtain ⟨ks, k, perm⟩ := h
  have len : ks.length = B.length := by rw [perm.length_eq, List.length_range]
  have N := slotN_le' (show 1 ≤ B.length from hB)
  have w1 : 1 ≤ 2 ^ slotH B.length := Nat.one_le_two_pow
  have s1 : 1 ≤ slotS B.length := by unfold slotS; have := two_le_lg B.length; omega
  have hw : 2 ^ slotH B.length ≤ 12 * B.length := (Nat.le_mul_of_pos_left _ s1).trans N
  refine ⟨k.keys, ?_, fun i q hq => ?_, lay_in k.gap.good (by rw [k.gap.elems_eq, List.length_map, len]) fun x hx => ?_, k.gap.n_eq, ?_, ?_, ?_⟩
  · have : F.own.size = F.slots.length := (Array.length_toList ..).symm
    omega
  · refine p.2 q (mem_owners.2 ⟨i, ?_⟩)
    rw [Array.getD_eq_getD_getElem?] at hq
    change F.own.toList[i]? = _
    rw [Array.getElem?_toList]
    cases c : F.own[i]? with
    | none => rw [c] at hq; simp at hq
    | some y => rw [c] at hq; exact congrArg some hq
  · rw [k.gap.elems_eq] at hx
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
    exact ⟨by positivity, by exact_mod_cast k.lt q hq⟩
  · rw [k.gap.s_eq]; exact (Nat.le_mul_of_pos_right _ w1).trans N
  · rw [k.gap.H_eq]; exact (Nat.lt_two_pow_self).le.trans hw
  · rw [k.gap.w_eq]; exact hw

/-! ### The frame -/

/-- The parameters of `startF` are large enough. -/
theorem std_large {n Y : ℕ} (hn : 1 ≤ n) (hY : Y ≤ 24 * n) (ws : List ℕ) : (Env.std n (side n) Y ws).Large :=
  ⟨std_wide hY ws, by have := (limits_size 1 0 hn).1 5 (by norm_num); change n + side n ^ 5 ≤ 2 * (2 ^ 10 * (n + 2)) + 1; omega⟩

/-- **All numbers of the frame**, for the slots `f`. -/
structure FrameSize (env : Env) (U : ℕ) (f : Slots) (F : Frame epochS.State) : Prop where
  tame : Tame epochS env U U F
  mirror : F.mirror.toList = f
  live : ∀ x, F.live = some x → EpochSize env F.age x

section Frame

variable {n Y : ℕ} {ws : List ℕ}

theorem renew_size (hn : 1 ≤ n) (hY : Y ≤ 24 * n) {M : Array (Option ℕ)} (hM : Proper n M.toList) (hl : 2 * M.toList.length = Y) :
    EpochSize (Env.std n (side n) Y ws) 0 (renewS epochS (Env.std n (side n) Y ws) M).val := by
  have R2 := Scale.two_le_side n
  have e : (renewS epochS (Env.std n (side n) Y ws) M).val = (epochS.opn (Env.std n (side n) Y ws) (gridOf M.toList)).val := by simp only [renewS, val_bind, (pointsS_spec M).1]
  rw [e]
  refine epoch_new (std_large hn hY ws) (by change 2 ≤ 256; norm_num) (by change 0 < W⟮side n⟯; positivity) (gridOf_sorted _) (fun z hz => ?_) ((length_gridOf _).trans_le hM.length_le)
  obtain ⟨⟨a1, a2, a3, a4⟩, -⟩ := gridOf_bounds hM z hz
  have w : wide M.toList = Y := by unfold wide; exact_mod_cast hl
  rw [w] at a2
  exact ⟨⟨by omega, a2⟩, by omega, a4⟩

/-- The point of a phase of the file is in the grid. -/
theorem on_grid {f : Slots} (hf : Proper n f) (hl : 2 * f.length = Y) {z : Phase} (hz : z.Ok n f) : OnGrid (Env.std n (side n) Y ws) z.head := by
  have a : z.slot < f.length ∧ z.idx < n := by
    unfold Phase.Ok at hz
    split_ifs at hz
    · exact ⟨(List.getElem?_eq_some_iff.1 hz.1).1, hz.2.1⟩
    · exact ⟨(List.getElem?_eq_some_iff.1 hz).1, hf.2 _ (mem_owners.2 ⟨_, hz⟩)⟩
  change (0 < 2 * (z.slot : ℤ) + 2 ∧ 2 * (z.slot : ℤ) + 2 ≤ Y) ∧ 0 < 2 * (z.idx : ℤ) + 2 ∧ 2 * (z.idx : ℤ) + 2 ≤ 2 * n
  omega

/-- **One phase of the frame**, whatever the tape is. -/
theorem frame_push (hn : 1 ≤ n) (hY : Y ≤ 24 * n) {U : ℕ} {f : Slots} (hf : Proper n f) (hl : 2 * f.length = Y) {F : Frame epochS.State} (h : FrameSize (Env.std n (side n) Y ws) U f F) {z : Phase}
    (hz : z.Ok n f) : FrameSize (Env.std n (side n) Y ws) U (Phase.act f z) (pushF epochS F z).val := by
  have L := std_large hn hY ws
  have m : (mirS F.mirror z).val.toList = Phase.act f z := by rw [(mirS_spec _ _).1, h.mirror]
  have fresh := renew_size (ws := ws) hn hY (M := (mirS F.mirror z).val) (by rw [m]; exact hf.act hz) (by rw [m]; simpa [Phase.act] using hl)
  refine ⟨h.tame.push z, ?_, ?_⟩
  · simp only [pushF, val_bind]
    cases F.live with
    | none => exact m
    | some x =>
      simp only [val_bind]
      cases (Guard.meterS (F.credit + F.U) (epochS.push F.env x z.head z.fill)).val with
      | none => exact m
      | some r => simp only [val_ite]; split_ifs <;> exact m
  · intro y hy
    cases hx : F.live with
    | none => simp [pushF, hx, Frame.off] at hy
    | some x =>
      have old := h.live x hx
      have grow := epoch_push L (h.tame.env_eq ▸ h.tame.age : F.age + 1 ≤ (Env.std n (side n) Y ws).E) (on_grid (ws := ws) hf hl hz) z.fill old
      simp only [pushF, hx, val_bind] at hy ⊢
      cases hr : (Guard.meterS (F.credit + F.U) (epochS.push F.env x z.head z.fill)).val with
      | none => simp [hr, Frame.off] at hy
      | some r =>
        obtain ⟨a, u⟩ := r
        have ha := (Guard.meterS_some hr).1
        simp only [hr] at hy ⊢
        by_cases c : F.age + 1 < F.env.E
        · simp only [c, if_true, val_pure] at hy ⊢
          obtain rfl : a = y := by simpa using hy
          rw [ha, h.tame.env_eq]; exact grow
        · simp only [c, if_false, val_bind, val_pure, Guard.stopS_val] at hy ⊢
          split_ifs at hy
          obtain rfl : _ = y := by simpa using hy
          rw [h.tame.env_eq]; exact fresh

/-- **After any legal phases.** -/
theorem frame_run {K e a c : ℕ} (hn : 1 ≤ n) (hY : Y ≤ 24 * n) {U : ℕ} : ∀ (zs : List Phase) {f : Slots} {F : Frame epochS.State}, Proper n f → 2 * f.length = Y → Legal n f zs →
    FrameSize (Env.std n (side n) Y ws) U f F → FrameSize (Env.std n (side n) Y ws) U (after f zs) ((index epochS K e a c).pushS F zs).val
  | [], f, F, _, _, _, h => h
  | z :: zs, f, F, hf, hl, hz, h => frame_run hn hY zs (hf.act hz.1) (by simpa [Phase.act] using hl) hz.2 (frame_push hn hY hf hl h hz.1)

/-- **Preprocessing**, on every tape. -/
theorem frame_new (K e a c : ℕ) (bits : List Bool) (hn : 1 ≤ n) {own : Array (Option ℕ)} (ho : own.size ≤ 12 * n) (hp : Proper n own.toList) :
    FrameSize (Env.std n (side n) (2 * own.size) (Odds.drawS a c n bits).val) (cap K e n) own.toList (startF epochS K e a c bits n own).val := by
  have t := start_tame epochS K e a c bits n own
  rw [start_val] at t ⊢
  refine ⟨t, rfl, fun x hx => ?_⟩
  simp only [Guard.stopS_val] at hx
  split_ifs at hx
  obtain rfl : _ = x := by simpa using hx
  exact renew_size hn (by omega) hp (by rw [Array.length_toList])

end Frame

/-! ### The theorem -/

/-- **All numbers that the service stores**, after `s` operations of any policy, on every tape. -/
theorem sizes (K e a c : ℕ) (A : List ℤ) (hA : 0 < A.length) (bits : List Bool) {π : Policy} (hπ : π.Valid A.length) (s : ℕ) :
    let S := rangeLisS K e a c
    let r := S.reach π s (S.start bits A).val []
    FileSize A.length (arrayRun A r.2) r.1.1 ∧
      FrameSize (Env.std A.length (side A.length) (2 * (buildS A).val.own.size) (Odds.drawS a c A.length bits).val) (cap K e A.length) r.1.1.slots r.1.2 := by
  intro S r
  have inv := (buildS_spec A).1
  have st : (S.start bits A).val = (fileRun (buildS A).val [], (index epochS K e a c).stateAt bits A []) := by
    simp only [S, rangeLisS, service, val_bind, val_pure, size_keys]; rfl
  obtain ⟨h1, h2⟩ := reach_spec (index epochS K e a c) bits A hπ s [] [] _ st (by simp) r rfl
  rw [List.nil_append] at h1 h2
  obtain ⟨f1, f2, f3⟩ := file_run A r.2 h2
  have la := length_arrayRun A r.2
  have own : (buildS A).val.own.size ≤ 12 * A.length := by
    have := inv.length_slots
    have : (buildS A).val.own.size = (buildS A).val.slots.length := (Array.length_toList ..).symm
    have := slotN_le' (show 1 ≤ A.length from hA); omega
  have fs := file_size (by rw [la]; exact hA) f1
  rw [la] at fs
  rw [h1]
  refine ⟨fs, ?_⟩
  have := frame_run (K := K) (e := e) (a := a) (c := c) hA (Y := 2 * (buildS A).val.own.size) (by omega) (filePhases (buildS A).val r.2) inv.holds.proper
    (by change 2 * (buildS A).val.own.toList.length = _; rw [Array.length_toList]) f2 (frame_new K e a c bits hA own inv.holds.proper)
  rw [f3] at this
  exact this

end RangeLIS.BelowHalf.Frame
