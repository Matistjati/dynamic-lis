module

public import RangeLIS.BelowHalf.Service
public import RangeLIS.SqrtIndelComp
public import RangeLIS.PivotAlgRateDefs

/-!
# Range LIS with both operations below `√n`: the tape

Fair bits are read once, before anything else, and packed into `d` words of `b` bits. The same list of words is used everywhere: the word `w` draws the rank
`1 + w mod H` (`layersS` in `CertDefs.lean`).

* `gridN n = 64 (n + 2)`, `wordBits n = ⌈log₂ (gridN n)⌉`, `numDraws a c n = 8 (2 a + c + 12) (wordBits n)`: the numbers `N`, `b`, `d`.
* `drawS a c n`: the counted program. It makes one step for every bit. **`drawS_cost`**, `numDraws_le`: polylogarithmic.
* `tapes k`: all lists of `k` bits; a tape is one of them, all equally likely. So one program, for all `n`, reads a `List Bool`.
* **`card_words`**: the tapes on which the words have a property are as many as the functions `Fin d → Fin (2 ^ b)` with it. So the words are independent and
  uniform.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Odds

open Steps
open PivotAlg (lg)
open SqrtIndel (digitsS digitsS_spec)

/-! ### Sizes -/

/-- `N`: more than any coordinate of the grid, and than any number of points. -/
def gridN (n : ℕ) : ℕ := 64 * (n + 2)

/-- `b`: the bits of a word. -/
def wordBits (n : ℕ) : ℕ := Nat.clog 2 (gridN n)

/-- `d`: the number of words. `n ^ a` bounds the number of operations, `n ^ (-c)` the error. -/
def numDraws (a c n : ℕ) : ℕ := 8 * ((2 * a + c + 12) * wordBits n)

/-- The number of fair bits. -/
def numBits (a c n : ℕ) : ℕ := numDraws a c n * wordBits n

/-! ### Programs -/

/-- The next `b` bits as a number, the lowest first, and the bits that are left. -/
def wordS : ℕ → List Bool → Steps (ℕ × List Bool)
  | 0, l => do tick; return (0, l)
  | _ + 1, [] => do tick; return (0, [])
  | b + 1, x :: l => do
    tick
    let r ← wordS b l
    return (2 * r.1 + if x then 1 else 0, r.2)

/-- `d` words of `b` bits. -/
def wordsS (b : ℕ) : ℕ → List Bool → Steps (List ℕ)
  | 0, _ => do tick; return []
  | d + 1, l => do
    tick
    let r ← wordS b l
    let ws ← wordsS b d r.2
    return r.1 :: ws

/-- **The words of the tape** for an array of `n` cells. -/
def drawS (a c n : ℕ) (l : List Bool) : Steps (List ℕ) := do
  tick
  let b ← digitsS (64 * n + 127)
  wordsS b (8 * ((2 * a + c + 12) * b)) l

/-- All tapes of `k` bits. -/
def tapes (k : ℕ) : Finset (List Bool) := (Finset.univ : Finset (Fin k → Bool)).map ⟨List.ofFn, List.ofFn_injective⟩

/-! ### Lemmas about the sizes -/

theorem size_eq (n : ℕ) : Nat.size (64 * n + 127) = wordBits n := by
  refine le_antisymm (Nat.size_le.2 ?_) (Nat.clog_le_of_le_pow ?_)
  · have := Nat.le_pow_clog (b := 2) (by norm_num) (gridN n)
    unfold wordBits; unfold gridN at this ⊢; omega
  · have := Nat.size_le.1 (le_refl (Nat.size (64 * n + 127)))
    unfold gridN; omega

/-- A word is large enough to reach every rank. -/
theorem le_word (n : ℕ) : gridN n ≤ 2 ^ wordBits n := Nat.le_pow_clog (by norm_num) _

theorem wordBits_le (n : ℕ) : wordBits n ≤ lg n + 6 := by
  refine Nat.clog_le_of_le_pow ?_
  have h : n + 2 < 2 ^ lg n := Nat.lt_pow_succ_log_self (by norm_num) _
  unfold gridN
  rw [pow_add]; omega

theorem numDraws_le (a c n : ℕ) : numDraws a c n ≤ 8 * (2 * a + c + 12) * (lg n + 6) := by
  unfold numDraws
  calc _ = 8 * (2 * a + c + 12) * wordBits n := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (wordBits_le n)

theorem numDraws_pos (a c n : ℕ) : 0 < numDraws a c n := by
  have : 0 < wordBits n := Nat.clog_pos (by norm_num) (by unfold gridN; omega)
  unfold numDraws; positivity

/-! ### Lemmas about the programs -/

/-- A number from its bits, the lowest first. -/
def num : List Bool → ℕ
  | [] => 0
  | x :: l => 2 * num l + x.toNat

theorem wordS_val (l r : List Bool) : (wordS l.length (l ++ r)).val = (num l, r) := by
  induction l with
  | nil => rfl
  | cons x l ih => cases x <;> simp only [List.length_cons, List.cons_append, wordS, val_bind, val_pure, ih, num] <;> rfl

theorem wordS_cost (b : ℕ) (l : List Bool) : (wordS b l).cost ≤ b + 1 := by
  induction b generalizing l with
  | zero => exact le_rfl
  | succ b ih =>
    cases l with
    | nil => simp [wordS]
    | cons x l =>
      have := ih l
      simp only [wordS, cost_bind, cost_tick, cost_pure]; omega

theorem wordsS_val {b : ℕ} (Ls : List (List Bool)) (h : ∀ l ∈ Ls, l.length = b) : (wordsS b Ls.length Ls.flatten).val = Ls.map num := by
  induction Ls with
  | nil => rfl
  | cons l Ls ih =>
    have e := wordS_val l Ls.flatten
    rw [h l (by simp)] at e
    simp only [List.length_cons, wordsS, List.flatten_cons, val_bind, val_pure, e, ih fun x hx => h x (by simp [hx]), List.map_cons]

theorem wordsS_cost (b d : ℕ) (l : List Bool) : (wordsS b d l).cost ≤ d * (b + 2) + 1 := by
  induction d generalizing l with
  | zero => simp [wordsS]
  | succ d ih =>
    have h1 := wordS_cost b l
    have h2 := ih (wordS b l).val.2
    simp only [wordsS, cost_bind, cost_tick, cost_pure, Nat.add_mul, Nat.one_mul]
    omega

theorem drawS_val (a c n : ℕ) (l : List Bool) : (drawS a c n l).val = (wordsS (wordBits n) (numDraws a c n) l).val := by
  simp only [drawS, val_bind, (digitsS_spec _).1, size_eq]; rfl

/-- **The steps to make the words**, one for every bit included. -/
theorem drawS_cost (a c n : ℕ) (l : List Bool) : (drawS a c n l).cost ≤ numDraws a c n * (wordBits n + 2) + wordBits n + 3 := by
  have := wordsS_cost (wordBits n) (numDraws a c n) l
  simp only [drawS, cost_bind, cost_tick, (digitsS_spec _).1, (digitsS_spec _).2, size_eq]
  change 1 + (wordBits n + 1 + (wordsS (wordBits n) (numDraws a c n) l).cost) ≤ _
  omega

/-! ### Uniform and independent words -/

theorem mem_tapes {k : ℕ} {l : List Bool} : l ∈ tapes k ↔ l.length = k := by
  constructor
  · intro h
    obtain ⟨f, -, rfl⟩ := Finset.mem_map.1 h
    exact List.length_ofFn
  · rintro rfl
    exact Finset.mem_map.2 ⟨l.get, Finset.mem_univ _, List.ofFn_get l⟩

theorem card_tapes (k : ℕ) : (tapes k).card = 2 ^ k := by
  rw [tapes, Finset.card_map, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- `b` bits are a number below `2 ^ b`. -/
def wordE (b : ℕ) : (Fin b → Bool) ≃ Fin (2 ^ b) := (Equiv.arrowCongr (Equiv.refl _) finTwoEquiv.symm).trans finFunctionFinEquiv

theorem num_ofFn {b : ℕ} (g : Fin b → Bool) : num (List.ofFn g) = (wordE b g : ℕ) := by
  have e : (wordE b g : ℕ) = ∑ i : Fin b, (g i).toNat * 2 ^ (i : ℕ) := by
    rw [wordE, Equiv.trans_apply, finFunctionFinEquiv_apply]
    refine Finset.sum_congr rfl fun i _ => congrArg (· * _) ?_
    change ((finTwoEquiv.symm (g i) : Fin 2) : ℕ) = _
    cases g i <;> rfl
  rw [e]
  clear e
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [List.ofFn_succ, num, ih, Fin.sum_univ_succ, Finset.mul_sum, add_comm]
    refine congrArg₂ (· + ·) (by simp) (Finset.sum_congr rfl fun i _ => ?_)
    rw [Fin.val_succ, pow_succ]; ring

/-- `d b` bits are `d` words. -/
def wordsE (d b : ℕ) : (Fin (d * b) → Bool) ≃ (Fin d → Fin (2 ^ b)) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans ((Equiv.curry (Fin d) (Fin b) Bool).trans (Equiv.arrowCongr (Equiv.refl _) (wordE b)))

theorem words_ofFn {d b : ℕ} (f : Fin (d * b) → Bool) : (wordsS b d (List.ofFn f)).val = List.ofFn fun r => (wordsE d b f r : ℕ) := by
  have h := wordsS_val (b := b) (List.ofFn fun i : Fin d => List.ofFn fun j : Fin b => f (finProdFinEquiv (i, j))) fun l hl => by
    obtain ⟨i, rfl⟩ := (List.mem_ofFn ..).1 hl; exact List.length_ofFn
  rw [List.length_ofFn] at h
  have e : List.ofFn f = (List.ofFn fun i : Fin d => List.ofFn fun j : Fin b => f (finProdFinEquiv (i, j))).flatten := by
    rw [List.ofFn_mul]
    refine congrArg List.flatten (congrArg List.ofFn (funext fun i => congrArg List.ofFn (funext fun j => congrArg f (Fin.ext ?_))))
    simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]
  rw [e, h, List.map_ofFn]
  refine congrArg List.ofFn (funext fun i => ?_)
  rw [Function.comp_apply, num_ofFn]
  rfl

open Classical in
/-- **The words are independent and uniform.** -/
theorem card_words (d b : ℕ) (q : List ℕ → Prop) : ((tapes (d * b)).filter fun l => q (wordsS b d l).val).card =
    ((Finset.univ : Finset (Fin d → Fin (2 ^ b))).filter fun w => q (List.ofFn fun r => (w r : ℕ))).card := by
  rw [tapes, Finset.filter_map, Finset.card_map]
  refine Finset.card_equiv (wordsE d b) fun f => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply, Function.Embedding.coeFn_mk, words_ofFn]

theorem length_words (b d : ℕ) (l : List Bool) : (wordsS b d l).val.length = d := by
  induction d generalizing l with
  | zero => rfl
  | succ d ih => simp only [wordsS, val_bind, val_pure, List.length_cons, ih]

end RangeLIS.BelowHalf.Odds
