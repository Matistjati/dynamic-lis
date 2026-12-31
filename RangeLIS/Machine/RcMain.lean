import RangeLIS.Machine.HeapShare
import RangeLIS.Machine.RcPlay
import RangeLIS.Machine.RcSize
import RangeLIS.Machine.RamCells

/-!
# The theorem about the word RAM

`ram_play`: let the heap `T` hold the programs `init`, `prog` of the heap machine (`Table`, `RcTable.lean`); equal parts may be stored once. Then there is a constant `C` such that each run of the heap machine
(`Final.Play`) with at most `S` pairs in use at every moment is a run of the RAM program `ram T c p two` (`Ram.Play`) with the same operations and the same answers, where

* `t` steps are at most `C (t + 1)` instructions, for each single operation; preprocessing takes at most `C (n + t₀ + 1)`, for an array of length `n`;
* `C (tape + n + S + 1)` cells are enough, **for any number of operations**, and the input is in these cells too;
* the words of the RAM have any number `w` of bits such that numbers of `L` bits and all addresses are words. (`L`: the word size of the heap machine.)

The input of the RAM has no pairs and no pointers. `S` counts the pairs of the unshared trees (while `init` runs, those of `init` only); the RAM program has the table instead, and `C` counts it. The word
size `w` is given with the hypothesis that the memory has less than `2 ^ w` cells; `RamMain.lean` shows that this is so for the word size of the first theorem.
-/

set_option autoImplicit false

namespace RangeLIS.Ram.Rc

open RangeLIS.Final (Word Heap Op Tree listOf cell Event)
open RangeLIS.Machine.Sim

variable {R : Size} {r r' : Reg → ℕ} {m m' : ℕ → ℕ} {M : Final.Machine} {b N K x y S t L : ℕ} {h h' T : Heap} {c d p : Word} {two : Bool}
  {init prog : Tree} {A : List (Option ℤ)} {policy : List ℤ → Op}

theorem sign_le (z : ℤ) : sign z ≤ 1 := by unfold sign; split_ifs <;> omega

/-- An operation whose numbers are words. -/
theorem op_words (hw : 4 ≤ R.w) (hL : L ≤ R.w) (q : Op) (fit : q.tree.Fits L) (o : State.Words R ⟨0, r, m⟩) : State.Words R ⟨0, opRegs q r, m⟩ := by
  have l : ∀ n < 16, n < 2 ^ R.w := fun n hn => lt_of_lt_of_le hn (by have := Nat.pow_le_pow_right (n := 2) (by norm_num) hw; omega)
  have le : 2 ^ L ≤ 2 ^ R.w := Nat.pow_le_pow_right (by norm_num) hL
  have st : ∀ {r : Reg → ℕ} {i : Reg} {v : ℕ}, (∀ j, r j < 2 ^ R.w) → v < 2 ^ R.w → ∀ j, set r i v j < 2 ^ R.w := fun h hv j => by unfold set; split_ifs; exacts [hv, h j]
  refine ⟨?_, o.2⟩
  cases q with
  | query a c =>
    have f1 : a < 2 ^ L := by simpa [Tree.Fits] using fit.2.1
    have f2 : c < 2 ^ L := by simpa [Tree.Fits] using fit.2.2
    exact st (st (st (st o.1 (l 2 (by norm_num))) (by omega)) (l 0 (by norm_num))) (by omega)
  | assign a v =>
    have f1 : a < 2 ^ L := by simpa [Tree.Fits] using fit.2.1
    cases v with
    | none => exact st (st o.1 (l 0 (by norm_num))) (by omega)
    | some v =>
      have f2 : v.natAbs < 2 ^ L := fit.2.2.1
      exact st (st (st (st o.1 (l 1 (by norm_num))) (by omega)) (lt_of_le_of_lt (sign_le v) (l 1 (by norm_num)))) (by omega)

theorem input_words {tape : List ℕ} (hw : 4 ≤ R.w) (hL : L ≤ R.w) (hc : R.cells < 2 ^ R.w) (room : tape.length + A.length ≤ R.cells) (ft : ∀ z ∈ tape, z < 2 ^ R.w)
    (fA : ∀ v, some v ∈ A → v.natAbs < 2 ^ L) (fx : x < 2 ^ R.w) (fy : y < 2 ^ R.w) : (input L tape A x y).Words R := by
  have l : ∀ n < 16, n < 2 ^ R.w := fun n hn => lt_of_lt_of_le hn (by have := Nat.pow_le_pow_right (n := 2) (by norm_num) hw; omega)
  have le : 2 ^ L ≤ 2 ^ R.w := Nat.pow_le_pow_right (by norm_num) hL
  have hL' : L < 2 ^ L := Nat.lt_two_pow_self
  refine ⟨fun i => ?_, fun a => ?_⟩
  · simp only [input]
    split_ifs <;> omega
  · simp only [input]
    rw [List.getD_eq_getElem?_getD]
    cases e : (tape ++ A.flatMap entry)[a]? with
    | none => exact l 0 (by norm_num)
    | some z =>
      have hz := List.mem_of_getElem? e
      rw [Option.getD_some]
      obtain hz | hz := List.mem_append.1 hz
      · exact ft z hz
      · obtain ⟨c, hc, hz⟩ := List.mem_flatMap.1 hz
        cases c with
        | none =>
          simp only [entry, List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl
          exacts [l 2 (by norm_num), l 0 (by norm_num)]
        | some v =>
          simp only [entry, List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl
          exacts [lt_of_le_of_lt (sign_le v) (l 1 (by norm_num)), (fA v hc).trans_le le]

/-- All operations. -/
theorem run_ram {C₀ : Cmd} (F : Fit R M b N) (hS : S + 4 ≤ N) (ok : ∀ seen, (policy seen).tree.Fits M.L) {j : ℕ} {f : ℕ → ℕ} (hf : ∀ t, size (whole C₀ two) * (t + 2) ≤ f t) :
    ∀ (s : ℕ) {K pc : ℕ} {h : Heap} {d : Word} {seen : List ℤ} {es : List Event} {r : Reg → ℕ}
    {m : ℕ → ℕ} {g : Place}, K + 4 ≤ N → Own M b N K (fun _ => 0) h (3, 1, j) (idle d p) r m g → State.Words R ⟨pc, r, m⟩ → Final.Run M p policy S s h d seen es →
      Run R (loop (whole C₀ two)) policy s ⟨pc, r, m⟩ seen (es.map fun e => { e with time := f e.time })
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, run => by cases show _ = [] from run; exact rfl
  | s + 1, K, pc, h, d, seen, es, r, m, g, hK, o, hw, run => by
    obtain ⟨t, h', v, d', z, es', h1, h2, rfl, h3⟩ := run
    have ow := op_words (r := r) (m := m) F.four F.word (policy seen) (ok seen) ⟨hw.1, hw.2⟩
    obtain ⟨⟨pc', r', m'⟩, ⟨i, hi, h4, h5⟩, a1, a2, g', o'⟩ := turn_rc (boot := isC 6 0 C₀ <| isC 6 4 passC (backC two)) F hK (by omega) (policy seen) o
      (fun _ => rfl) h1 h2
    refine ⟨_, ⟨pc', r', m'⟩, z, _, ow, ⟨i, hi.trans (hf t), h4, h5⟩, a1.trans (tag_num z), a2, rfl, ?_⟩
    exact run_ram F hS ok hf s (by omega) o' (steps_words i ow h4) h3

/-- With all constants. -/
theorem play_ram {tape₀ tape : List ℕ} {t₀ s : ℕ} {es : List Event} (tb : Table T c p init prog) (play : Final.Play L tape₀ tape init prog (param two x y) A policy t₀ S s es) (pre : tape <+: tape₀)
    (hw : 4 ≤ R.w) (hL : L ≤ R.w) (hc : R.cells < 2 ^ R.w) (room : tape₀.length + 2 * A.length + 1 + 5 * (S + T.size + 2 * A.length + 6) + 18 ≤ R.cells)
    (ft : ∀ z ∈ tape₀, z < 2 ^ R.w) (fA : ∀ v, some v ∈ A → v.natAbs < 2 ^ L) (fx : x < 2 ^ R.w) (fy : y < 2 ^ R.w) (ok : ∀ seen, (policy seen).tree.Fits L) {C : ℕ}
    (hC : 4 * size (whole (coldC T c p) two) ≤ C) :
    Play R (loop (whole (coldC T c p) two)) L tape₀ A x y policy (C * (A.length + t₀ + 1)) s (es.map fun e => { e with time := C * (e.time + 1) }) := by
  have hC : ∀ i j, i ≤ 4 * j → size (whole (coldC T c p) two) * i ≤ C * j := fun i j h => by
    have := Nat.mul_le_mul_right j hC
    have := Nat.mul_le_mul_left (size (whole (coldC T c p) two)) h
    rw [show size (whole (coldC T c p) two) * (4 * j) = 4 * size (whole (coldC T c p) two) * j by ring] at this
    omega
  obtain ⟨h', d, run, runs⟩ := play.share tb.code tb.rest
  obtain ⟨f1, f2, -⟩ := play
  have F : Fit R ⟨L, tape₀⟩ (tape₀.length + 2 * A.length + 1) (S + T.size + 2 * A.length + 6) := ⟨hw, hL, hc, by omega⟩
  have F' : Fit R ⟨L, tape⟩ (tape₀.length + 2 * A.length + 1) (S + T.size + 2 * A.length + 6) := ⟨hw, hL, hc, by omega⟩
  have start := boot_rc (x := x) (y := y) (two := two) (A := A) tb F f1 f2 (by omega)
  have near := near_init tb run (load_spec (Tree.pair (listOf (A.map cell)) (param two x y)) T).2.1
  obtain ⟨c', z, st⟩ := run.1
  obtain ⟨⟨pc, r, m⟩, ⟨i, hi, h1, h2⟩, g, o⟩ := start.stops (k' := t₀ + 1) (H := fun r m => ∃ g, Own ⟨L, tape₀⟩ (tape₀.length + 2 * A.length + 1)
      (S + T.size + 2 * A.length + 6) (S + T.size) (fun _ => 0) h' (3, 1, tape₀.length) (idle d p) r m g) fun r m ⟨g, o⟩ =>
    steps_rc (boot := boot (coldC T c p) two) F (K := S + T.size) (by omega) (j := (0, tape₀.length)) (s := ⟨(first T A (param two x y)).1, true, c, (first T A (param two x y)).2, .num 0⟩)
      ⟨g, Own.near_to (s := ⟨(first T A (param two x y)).1, true, c, (first T A (param two x y)).2, .num 0⟩) o (near 0 (Nat.zero_le _) _ rfl)⟩ st near
      fun r m g o => wp_end₀ F o ⟨z, rfl⟩
  have iw := input_words (x := x) (y := y) (A := A) hw hL hc (by omega) ft fA fx fy
  refine ⟨⟨pc, r, m⟩, iw, ⟨i, hi.trans (hC _ _ (by omega)), h1, h2⟩, ?_⟩
  exact run_ram F' (by omega) ok (f := fun t => C * (t + 1)) (fun t => hC _ _ (by omega)) s (by omega) (Own.tape o pre) (steps_words i iw h1) runs

/-- **The RAM program** for the programs in the table `T`. -/
def ram (T : Heap) (c p : Word) (two : Bool) : Program := loop (whole (coldC T c p) two)

/-- **The theorem.** The constant `C` is at most `113` times the number of pairs of the table plus `13000`. -/
theorem ram_play (tb : Table T c p init prog) (two : Bool) : ∃ C ≤ 113 * T.size + 13000, ∀ (R : Size) (L S t₀ s x y : ℕ) (tape₀ tape : List ℕ) (A : List (Option ℤ)) (policy : List ℤ → Op) (es : List Event),
    Final.Play L tape₀ tape init prog (param two x y) A policy t₀ S s es → tape <+: tape₀ →
    4 ≤ R.w → L ≤ R.w → R.cells < 2 ^ R.w → C * (tape₀.length + A.length + S + 1) ≤ R.cells →
    (∀ z ∈ tape₀, z < 2 ^ R.w) → (∀ v, some v ∈ A → v.natAbs < 2 ^ L) → x < 2 ^ R.w → y < 2 ^ R.w → (∀ seen, (policy seen).tree.Fits L) →
    Play R (ram T c p two) L tape₀ A x y policy (C * (A.length + t₀ + 1)) s (es.map fun e => { e with time := C * (e.time + 1) }) := by
  let k := 5 * T.size + 61
  have b1 := whole_len T c p two
  refine ⟨4 * size (whole (coldC T c p) two) + k, by unfold size; omega, fun R L S t₀ s x y tape₀ tape A policy es play pre hw hL hc room ft fA fx fy ok =>
    play_ram tb play pre hw hL hc ?_ ft fA fx fy ok (Nat.le_add_right _ _)⟩
  have h1 := Nat.mul_le_mul_right (tape₀.length + A.length + S + 1) (show k ≤ 4 * size (whole (coldC T c p) two) + k by omega)
  have h2 := Nat.mul_le_mul_right (tape₀.length + A.length + S) (show 12 ≤ k by omega)
  rw [Nat.mul_succ] at h1
  omega

end RangeLIS.Ram.Rc
