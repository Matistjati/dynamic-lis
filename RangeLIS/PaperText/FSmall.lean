import RangeLIS.PaperText.FSmallClose

/-!
# The numbers that the program of the text stores are small

**`text_stored_small`**: "Space" of a section of an earlier version of the text, for the size of a number.  It is the theorem `stored_small` of the library (`BelowHalf/SizeClosed.lean`) for `textS` in the place of `rangeLisS`, with the same hypotheses and the same bounds.  `small_exponent`: both bounds are at most `(n+2)^c'`, for fixed `K` and `e`.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below
open RangeLIS.Steps RangeLIS.BelowHalf RangeLIS.BelowHalf.Frame Gap
open RangeLIS.PivotAlg (lg)
open RangeLIS.BelowHalf.Scale (side)
open RangeLIS.BelowHalf.Words (Room getD_of term_of part_of leaf_of)

section Epoch
variable {env : Env} {k : ℕ} {B : ℤ} (r : Enough env env.E B)
include r

theorem tri_of (hk : k ≤ env.E) : ∀ s : (joinT leafTerms lowW highW).State, TermT env k s → Small.tri B s
  | .leaf _, ⟨_, a, h⟩ => leaf_of r.room (a.trans hk) h
  | .low _, ⟨_, a, h⟩ => low_of r (a.trans hk) h
  | .high _, ⟨_, a, h⟩ => high_of r (a.trans hk) h

theorem epoch_of (hk : k ≤ env.E) {G : epochW.State} (h : EpochK (O := joinT leafTerms lowW highW) env (TermT env) k G) : Small.epoch B G := by
  have g := r.big.grid; have x := r.room.X; have t := grid_two env.n; have p := h.part; have c := r.room.part
  refine ⟨part_of _ (fun e he => ?_) fun d hd => by have := p.divs d hd; rw [abs_le]; omega, fun s hs => by obtain ⟨i, e⟩ := getD_of hs; exact tri_of r hk s (h.terms i s e)⟩
  have s := p.entries e he
  have id : e.id < G.part.entries.length := by
    have m : e.id ∈ List.range' 0 G.part.entries.length := p.nums ▸ List.mem_map_of_mem he
    simpa using m
  have cnt : ((G.part.entries.length : ℕ) : ℤ) ≤ 1 + 6 * (2 * env.n + 1) * env.n ^ 2 := by exact_mod_cast p.count
  obtain ⟨s1, s2, s3⟩ := s.within.span
  obtain ⟨⟨m1, m2⟩, m3, m4⟩ := s.mid
  refine ⟨by omega, term_of (Y := 2 * env.n) ⟨by rw [abs_le]; omega, by rw [abs_le]; omega, by rw [abs_le]; omega, by rw [abs_le]; omega⟩ (by omega), fun z hz => ?_⟩
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := s.within.cols z hz
  exact ⟨by rw [abs_le]; omega, by rw [abs_le]; omega⟩

end Epoch

theorem slots_le {A : List ℤ} (hA : 0 < A.length) : 2 * (buildS A).val.own.size ≤ 24 * A.length := by
  have := (buildS_spec A).1.length_slots
  have : (buildS A).val.own.size = (buildS A).val.slots.length := (Array.length_toList ..).symm
  have := slotN_le' (show 1 ≤ A.length from hA); omega

/-- **From the sizes of a file and a frame to the list `Small`.**  `f` are the slots that the frame knows; between two events of an assignment they are not those of the file. -/
theorem state_of (K e a c : ℕ) {A : List ℤ} (hA : 0 < A.length) (bits : List Bool) {A' : List ℤ} {D : File} {f : Slots} {fr : Frame epochW.State} (F : FileSize A.length A' D) (hf : ∀ p, some p ∈ f → p < A.length)
    (G : let env := Env.std A.length (side A.length) (2 * (buildS A).val.own.size) (Odds.drawS a c A.length bits).val
      FrameK (O := joinT leafTerms lowW highW) env (TermT env) (cap K e A.length) f fr) :
    Small.state (2 ^ 64 * ((A.length : ℤ) + 2) ^ 5) (2 ^ 9 * (K * lg A.length ^ e * A.length)) (D, fr) := by
  set n := A.length with hn
  have Y24 : 2 * (buildS A).val.own.size ≤ 24 * n := slots_le hA
  dsimp only at G
  have R := room (ws := (Odds.drawS a c n bits).val) hA Y24 (words_size a c n bits)
  have R' : Enough (Env.std n (side n) (2 * (buildS A).val.own.size) (Odds.drawS a c n bits).val) (Env.std n (side n) (2 * (buildS A).val.own.size) (Odds.drawS a c n bits).val).E (2 ^ 64 * ((n : ℤ) + 2) ^ 5) :=
    ⟨big_text hA Y24 _, R, le_rfl⟩
  obtain ⟨p1, p2, -⟩ := limits_size K e (n := n) hA
  have E1 : 1 ≤ side n ^ 5 := Nat.one_le_pow _ _ (by have := Scale.two_le_side n; omega)
  generalize (2 : ℤ) ^ 64 * ((n : ℤ) + 2) ^ 5 = B at R R' ⊢
  generalize 2 ^ 9 * (K * lg n ^ e * n) = C at p2 ⊢
  have hU : cap K e n ≤ C := (Nat.le_mul_of_pos_left _ E1).trans p2
  have X12 : (12 * n : ℤ) ≤ B := by
    have := R.leaf.1; change 2 * (leafH n : ℤ) + 4 ≤ B at this; unfold leafH at this; push_cast at this; omega
  have side' : ∀ j ≤ 9, ((side n ^ j : ℕ) : ℤ) ≤ B := fun j hj => by
    have h : ((side n ^ j : ℕ) : ℤ) ≤ 2 ^ 9 * n := by exact_mod_cast p1 j hj
    have := R.leaf.1; change 2 * (leafH n : ℤ) + 4 ≤ B at this; unfold leafH at this; push_cast at this; exact h.trans (by omega)
  obtain ⟨T, M, L⟩ := G
  obtain ⟨t1, t2, t3, t4⟩ := F.params
  have g1 : (D.gap.n : ℤ) ≤ B := by omega
  have g2 : (D.gap.s : ℤ) ≤ B := by omega
  have g3 : (D.gap.H : ℤ) ≤ B := by omega
  have g4 : (D.gap.w : ℤ) ≤ B := by omega
  refine ⟨⟨g1, g2, g3, g4, lay_of (by omega) _ F.tree, fun p hp => ?_⟩, ?_⟩
  · obtain ⟨i, h⟩ := getD_of hp
    have := F.own i p h; omega
  · have cr := T.credit_le
    have ag := T.age
    refine ⟨?_, T.U_eq.trans_le hU, T.Q_eq.trans_le hU, fun p hp => ?_, ?_, cr.trans p2, fun x hx => epoch_of R' ag.le (L x hx)⟩
    · refine T.env_eq.symm ▸ ?_
      exact ⟨by change (n : ℤ) ≤ B; omega, by simpa using side' 1 (by norm_num), R.X, R.ws, R.bins, side' 6 (by norm_num), by have := side' 8 (by norm_num); rw [show side n ^ 8 = (side n ^ 4) ^ 2 by ring] at this; exact this,
        side' 5 (by norm_num)⟩
    · have := hf p (by rw [← M]; simpa using hp); omega
    · have := side' 5 (by norm_num); change fr.age < side n ^ 5 at ag
      exact (show (fr.age : ℤ) ≤ B by omega)

/-- `Φ` holds for the state and the history after `s` operations.  Only for the proof: with this definition other kernels can compare `textS` with `service …` before they unfold one of them. -/
def AfterOps (S : Service (List Bool)) (π : Policy) (s : ℕ) (bits : List Bool) (A : List ℤ) (Φ : S.State → List (ℕ × ℤ) → Prop) : Prop :=
  Φ (S.reach π s (S.start bits A).val []).1 (S.reach π s (S.start bits A).val []).2

theorem small_after (K e a c : ℕ) (A : List ℤ) (hA : 0 < A.length) (bits : List Bool) {π : Policy} (hπ : π.Valid A.length) (s : ℕ) :
    AfterOps (service (index (epochOps (joinT leafTerms lowW highW)) K e a c)) π s bits A fun σ h =>
      Small.state (2 ^ 64 * ((A.length : ℤ) + 2) ^ 5) (2 ^ 9 * (K * lg A.length ^ e * A.length)) σ ∧ σ.1.keys = (arrayRun A h).toArray := by
  obtain ⟨F, G⟩ := frame_all K e a c A hA bits hπ s (termT_ok (std_large hA (slots_le hA) (Odds.drawS a c A.length bits).val))
  refine ⟨state_of K e a c hA bits F (fun p hp => ?_) G, F.keys⟩
  obtain ⟨i, h⟩ := getD_of (a := File.own _) (by simpa [File.slots] using hp)
  exact F.own i p h

theorem of_after {K e a c : ℕ} {A : List ℤ} (B : ℤ) (C : ℕ) {bits : List Bool} {π : Policy} {s : ℕ} (h : AfterOps (textS K e a c) π s bits A fun σ h => Small.state B C σ ∧ σ.1.keys = (arrayRun A h).toArray) :
    let S := textS K e a c
    let r := S.reach π s (S.start bits A).val []
    Small.state B C r.1 ∧ r.1.1.keys = (arrayRun A r.2).toArray := h

/-- **All numbers that `textS` stores are small** ("Space" of a section of an earlier version of the text: every number has `O(1)` words), on every tape, against every policy, after any number `s` of operations, for an array of `n ≥ 1` values: they are between `-2^64 (n+2)^5` and `2^64 (n+2)^5`,
so a number has at most `5 log₂ (n+2) + 66` bits, sign included.  The limits for an event and for a query, and the credit, are at most `2^9 K (lg n)^e n`.  The array of the values is the present array, so the values are only copied.

**"All numbers" is the definition `Small.state`** (`FSmallWords.lean`): it takes every type of the state apart by its constructor, with the random numbers, the dates of the pieces, the saved states with their numbers, the log with its intervals, slots, tickets and both versions, the
counters, and the insides of the small pieces.  Without a condition are the values of the array, Boolean values and the kind of a term.  Nothing is asked of the random numbers (`bits` is any list), of the answers or of the number of operations: an epoch ends after `E` events, and then
everything but the file is built again.

**During an assignment** the state has changed after every single event, and there can be many (if a large part of the file is spread again), with several epochs: for all these states see `text_stored_small_events` (`FSmallEvents.lean`).

**Not in the statement**: numbers that exist only inside of one event, inside of one query (so also the private copy of a saved state in `LowQuery`), or while the file is changed.  The lengths of lists and arrays: they are bounded by part (b) of `thm_below_program` (`FWhole.lean`), which counts the space in steps, for every outcome. -/
theorem text_stored_small (K e a c : ℕ) (A : List ℤ) (hA : 0 < A.length) (bits : List Bool) {π : Policy} (hπ : π.Valid A.length) (s : ℕ) :
    let n := A.length
    let S := textS K e a c
    let r := S.reach π s (S.start bits A).val []
    Small.state (2 ^ 64 * ((n : ℤ) + 2) ^ 5) (2 ^ 9 * (K * lg n ^ e * n)) r.1 ∧ r.1.1.keys = (arrayRun A r.2).toArray := by
  intro n; exact of_after _ _ (small_after K e a c A hA bits hπ s)

/-- **One exponent for both bounds**, for fixed `K` and `e`: with `text_stored_small` (or `stored_small` for the program of the library, which has the same two bounds) every stored number is at most `(n+2)^c'`, so it has `O(log n)` bits. -/
theorem small_exponent (K e : ℕ) : ∃ c' : ℕ, ∀ n : ℕ, (2 : ℤ) ^ 64 * ((n : ℤ) + 2) ^ 5 ≤ ((n : ℤ) + 2) ^ c' ∧ 2 ^ 9 * (K * lg n ^ e * n) ≤ (n + 2) ^ c' := by
  refine ⟨69 + K + e, fun n => ⟨?_, ?_⟩⟩
  · have h : 2 ^ 64 * (n + 2) ^ 5 ≤ (n + 2) ^ (69 + K + e) :=
      calc 2 ^ 64 * (n + 2) ^ 5 ≤ (n + 2) ^ 64 * (n + 2) ^ 5 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 64)
        _ = (n + 2) ^ 69 := by rw [← pow_add]
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
    exact_mod_cast h
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have k : K ≤ (n + 2) ^ K := (Nat.lt_pow_self (by omega)).le
      have l : lg n ^ e ≤ (n + 2) ^ e := Nat.pow_le_pow_left (Nat.succ_le_of_lt (Nat.log_lt_self 2 (by omega : n + 2 ≠ 0))) e
      calc 2 ^ 9 * (K * lg n ^ e * n) ≤ (n + 2) ^ 9 * ((n + 2) ^ K * (n + 2) ^ e * (n + 2) ^ 1) :=
            Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 9) (Nat.mul_le_mul (Nat.mul_le_mul k l) (by rw [pow_one]; omega))
        _ = (n + 2) ^ (10 + K + e) := by rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

end RangeLIS.PaperText.Below
