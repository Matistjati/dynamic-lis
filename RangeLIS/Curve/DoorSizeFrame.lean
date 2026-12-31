import RangeLIS.Curve.ETopEvery
import RangeLIS.PaperText.USizeMain

/-!
# The size of the stored numbers, part 1: the file and the outer frame, on every tape

**Paper:** `sec:formal`, "The size of the numbers".

As `trade_sized` for the older structure, with a list by the pattern of each constructor and **a name for every field**; names that begin with `_` are the fields without a condition.

| here | says |
|---|---|
| `seedN`, `capsN`, `frameN` | the lists for the random numbers, the limits, the frame.  The file has the list of paper 2, `All.Num.file` |
| `Within` | the condition that a single event keeps (`push_within`) |
| `Whole` | with the file; an assignment keeps it (`assign_in`), also between two events |

The theorems for the whole run are in `DoorSizeWhole.lean`.

**Covered**: all numbers of the file and of the frame: random numbers, limits, copy of the slots, date, age, used steps, credit.  The date is never set back and the credit grows with each assignment, so both bounds contain `t`.

**Not covered**: the group (`live`) — nothing at all is said about it here, `Maker` is arbitrary; the values of the array (`_keys`); the lengths of arrays; numbers that occur only inside of one operation.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Top

open Steps
open RangeLIS.BelowHalf (Phase Slots Policy Legal mirS mirS_spec File FileInv buildS assignS filePhases arrayRun)
open RangeLIS.BelowHalf.Frame (cellsS cellsS_spec FileSize file_size words_any)
open RangeLIS.BelowHalf.Guard (meterS meterS_some)
open RangeLIS.PaperText.Below (bits)
open RangeLIS.PaperText.Below.TextFile (FileT thin assignT)
open RangeLIS.PaperText.Below.Whole (toEv)
open RangeLIS.Curve.Ind

variable {A : Maker} {cap : Caps} {sd : Seed} {n d c : ℕ}

/-! ### The lists -/

/-- The size of the grid and the random integers. -/
def seedN (B : ℤ) : Seed → Prop
  | ⟨X, n, χ⟩ => (X : ℤ) ≤ B ∧ (n : ℤ) ≤ B ∧ ∀ w ∈ χ, (w : ℤ) ≤ B

/-- The limits that the program is given. -/
def capsN (C : ℕ) : Caps → Prop
  | ⟨E, U, V, Q⟩ => E ≤ C ∧ U ≤ C ∧ V ≤ C ∧ Q ≤ C

/-- The frame: `B` for slots and random integers, `C` for the limits, `D` for the date, `P` for the credit. -/
def frameN (B : ℤ) (C D P : ℕ) : Frame A → Prop
  | ⟨sd, cap, mirror, date, age, used, credit, _live⟩ => seedN B sd ∧ capsN C cap ∧ (∀ p, some p ∈ mirror → (p : ℤ) ≤ B) ∧ date ≤ D ∧ age ≤ C ∧ used ≤ C ∧ credit ≤ P

/-! ### One event -/

/-- What is kept by an event. -/
structure Within (cap : Caps) (sd : Seed) (n d c : ℕ) (F : Frame A) : Prop where
  seed : F.sd = sd
  caps : F.cap = cap
  mirror : ∀ p, some p ∈ F.mirror → p < n
  date : F.date ≤ d
  age : F.age ≤ cap.E
  used : F.used ≤ cap.V
  credit : F.credit ≤ c

theorem Within.mono {F : Frame A} (h : Within cap sd n d c F) {d' c' : ℕ} (hd : d ≤ d') (hc : c ≤ c') : Within cap sd n d' c' F :=
  ⟨h.seed, h.caps, h.mirror, h.date.trans hd, h.age, h.used, h.credit.trans hc⟩

theorem mir_in {M : Array (Option ℕ)} (h : ∀ p, some p ∈ M → p < n) {z : Phase} (hz : z.fill = true → z.idx < n) : ∀ p, some p ∈ (mirS M z).val → p < n := by
  intro p hp
  rw [← Array.mem_toList_iff, (mirS_spec M z).1] at hp
  rcases List.mem_or_eq_of_mem_set hp with q | q
  · exact h p (Array.mem_toList_iff.1 q)
  · split_ifs at q with f
    rw [Option.some.injEq] at q; rw [q]; exact hz f

/-- **One event**, on every tape. -/
theorem push_within {F : Frame A} (h : Within cap sd n d c F) {z : Phase} (hz : z.fill = true → z.idx < n) : Within cap sd n (d + 1) c (pushT F z).val := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have m := mir_in h3 hz
  have off : Within cap sd n (d + 1) c (F.off (mirS F.mirror z).val) := ⟨h1, h2, m, Nat.succ_le_succ h4, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  simp only [pushT, val_bind]
  cases F.live with
  | none => exact off
  | some s =>
    simp only [val_bind]
    cases e1 : (meterS (min F.credit (F.cap.V - F.used)) (A.act noLent s (F.date + 1) (.event (toEv (PaperText.E.ev z))))).val with
    | none => exact off
    | some r =>
      obtain ⟨s', u⟩ := r
      obtain ⟨-, -, k1, k2⟩ := meterS_some e1
      dsimp only
      split_ifs with q
      · exact ⟨h1, h2, m, Nat.succ_le_succ h4, by rw [h2] at q; exact q.le, by rw [h2] at k1; simp only [val_pure]; omega, (Nat.sub_le _ _).trans h7⟩
      · simp only [val_bind]
        cases e2 : (meterS (min (F.credit - u) F.cap.V) (openT A F.sd (mirS F.mirror z).val (F.date + 1))).val with
        | none => exact off
        | some r' =>
          obtain ⟨s'', u'⟩ := r'
          obtain ⟨-, -, k3, k4⟩ := meterS_some e2
          exact ⟨h1, h2, m, Nat.succ_le_succ h4, Nat.zero_le _, by rw [h2] at k3; simp only [val_pure]; omega, ((Nat.sub_le _ _).trans (Nat.sub_le _ _)).trans h7⟩

theorem pushes_in : ∀ (zs : List Phase) {d : ℕ} {F : Frame A}, Within cap sd n d c F → (∀ z ∈ zs, z.fill = true → z.idx < n) → Within cap sd n (d + zs.length) c (pushesT F zs).val
  | [], _, _, h, _ => h
  | z :: zs, d, F, h, hz => by
    have := pushes_in zs (push_within h (hz z List.mem_cons_self)) fun y hy => hz y (List.mem_cons_of_mem _ hy)
    rw [List.length_cons, Nat.add_comm zs.length, ← Nat.add_assoc]
    exact this

theorem pay_in {F : Frame A} (h : Within cap sd n d c F) : Within cap sd n d (c + cap.U) F.pay :=
  ⟨h.seed, h.caps, h.mirror, h.date, h.age, h.used, Nat.add_le_add h.credit (by rw [h.caps])⟩

/-! ### The random integers, and preprocessing -/

theorem draw_lt (B n : ℕ) (w : List Bool) : ∀ x ∈ (drawT B n w).val, x < 128 * (n + 2) := by
  intro x hx
  rw [drawT_val] at hx
  refine (words_any _ _ _ x hx).trans_le ?_
  have s := size_bits n
  have p : 0 < bits n := by rw [← s]; exact Nat.size_pos.2 (by omega)
  have q : 2 ^ (bits n - 1) ≤ 64 * n + 127 := Nat.lt_size.1 (by rw [s]; omega)
  have e : 2 ^ bits n = 2 * 2 ^ (bits n - 1) := by rw [← pow_succ']; exact congrArg _ (by omega)
  omega

theorem start_in (A : Maker) (B : ℕ) (cap : Caps) (w : List Bool) (n : ℕ) {own : Array (Option ℕ)} (ho : ∀ p, some p ∈ own → p < n) :
    Within cap ⟨own.size, n, (drawT B n w).val.toArray⟩ n 0 cap.V (startT A B cap w n own).val := by
  have v : (cellsS own own.size []).val = own.toList := by rw [(cellsS_spec own own.size [] le_rfl).1, List.append_nil, ← Array.length_toList, List.take_length]
  have m : ∀ p, some p ∈ (cellsS own own.size []).val.toArray → p < n := fun p hp => ho p (by rw [v] at hp; simpa using hp)
  simp only [startT, val_bind, toArrayL]
  cases e : (meterS cap.V (openT A ⟨own.size, n, (drawT B n w).val.toArray⟩ (cellsS own own.size []).val.toArray 0)).val with
  | none => exact ⟨rfl, rfl, m, le_rfl, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  | some r =>
    obtain ⟨s, u⟩ := r
    obtain ⟨-, -, k1, k2⟩ := meterS_some e
    exact ⟨rfl, rfl, m, le_rfl, Nat.zero_le _, k1, Nat.sub_le _ _⟩

/-! ### With the file -/

/-- **The state of the structure** when the array is `L`. -/
def Whole (cap : Caps) (sd : Seed) (L : List ℤ) (d c : ℕ) (σ : FileT × Frame A) : Prop := (∃ D : File, FileInv L D ∧ σ.1 = thin D) ∧ Within cap sd L.length d c σ.2

theorem legal_in : ∀ (zs : List Phase) {f : Slots}, Legal n f zs → ∀ z ∈ zs, z.fill = true → z.idx < n
  | [], _, _, _, h => by cases h
  | y :: zs, f, h, z, hz => by
    rcases List.mem_cons.1 hz with rfl | hz
    · intro q; have := h.1; simp only [Phase.Ok, q, ite_true] at this; exact this.2.1
    · exact legal_in zs h.2 z hz

/-- The events of one assignment. -/
theorem events_in {L : List ℤ} {D : File} (h : FileInv L D) {p : ℕ} (hp : p < L.length) (v : ℤ) :
    ∃ D' : File, FileInv (L.set p v) D' ∧ (assignT (thin D) p v).val.1 = thin D' ∧ (∀ z ∈ (assignT (thin D) p v).val.2, z.fill = true → z.idx < L.length) ∧ (assignT (thin D) p v).val.2.length ≤ 4 * L.length := by
  obtain ⟨a1, a2, -⟩ := BelowHalf.assignS_spec h hp v
  have e := (PaperText.Below.TextFile.assignT_eq h hp v).1
  refine ⟨_, a1, by rw [e], by rw [e]; exact legal_in _ a2, ?_⟩
  have := (BelowHalf.run_all [(p, v)] h (by simpa using hp)).2.2.2.1
  rw [e]
  simpa [filePhases] using this

end RangeLIS.Curve.Top
