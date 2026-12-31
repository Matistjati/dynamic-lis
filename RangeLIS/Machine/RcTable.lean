import RangeLIS.Machine.RcInput
import RangeLIS.Machine.RcImage

/-!
# The programs of the heap machine, as a heap

`Table T c p init prog`: the words `c`, `p` of the heap `T` stand for the programs `init`, `prog`. Equal parts of the programs may be stored only once; so `T` can be much smaller than the trees.
`coldC`: the first round of the RAM program. It writes `T` behind the array, and `c`, `p` into registers.
-/

set_option autoImplicit false

namespace RangeLIS.Ram.Rc

open RangeLIS.Final (Word Heap Tree)
open RangeLIS.Machine.Sim
open RangeLIS.Machine (V)

/-- The heap `T` holds two programs. Pairs refer to older pairs only, and there is a reference to each pair. -/
structure Table (T : Heap) (c p : Word) (init prog : Tree) : Prop where
  code : Rep T c init.val
  rest : Rep T p prog.val
  older : Older T
  used : ∀ a < T.size, c = .ptr a ∨ p = .ptr a ∨ ∃ i, 0 < kids T i a

variable {R : Size} {Q H : Post} {r : Reg → ℕ} {m : ℕ → ℕ} {b L : ℕ} {T h : Heap} {c p w : Word} {init prog : Tree}

theorem rep_lt {x : V} {a : ℕ} (r : Rep T w x) (e : w = .ptr a) : a < T.size := by
  subst e
  cases x with
  | int z => cases r
  | pair x y => obtain ⟨a', u, v, e, h, -⟩ := r; cases e; exact (Array.getElem?_eq_some_iff.1 h).1

theorem rep_tree {q : Tree} {i : ℕ} (r : Rep T (.ptr i) q.val) : ∃ q₁ q₂ u v, q = .pair q₁ q₂ ∧ T[i]? = some (u, v) ∧ Rep T u q₁.val ∧ Rep T v q₂.val := by
  cases q with
  | num z => cases r
  | pair q₁ q₂ => obtain ⟨a, u, v, e, h, r1, r2⟩ := r; cases e; exact ⟨q₁, q₂, u, v, rfl, h, r1, r2⟩

theorem small_of {q : Tree} (r : Rep T w q.val) (f : q.Fits L) (hL : L ≤ R.w) (hc : R.cells < 2 ^ R.w) (room : b + 5 * T.size ≤ R.cells) : Small R b w := by
  cases w with
  | num z =>
    cases q with
    | num z' => cases r; exact lt_of_lt_of_le f (Nat.pow_le_pow_right (by norm_num) hL)
    | pair _ _ => obtain ⟨_, _, _, e, -⟩ := r; cases e
  | ptr k =>
    have := rep_lt r rfl
    simp only [Small, payOf, adr, id]; omega

namespace Table

/-- Each pair is a part of one of the programs. -/
theorem part (t : Table T c p init prog) (f1 : init.Fits L) (f2 : prog.Fits L) : ∀ k a, T.size ≤ a + k → a < T.size → ∃ q : Tree, q.Fits L ∧ Rep T (.ptr a) q.val
  | 0, a, h, h' => by omega
  | k + 1, a, h, h' => by
    obtain e | e | ⟨i, hi⟩ := t.used a h'
    · exact ⟨init, f1, e ▸ t.code⟩
    · exact ⟨prog, f2, e ▸ t.rest⟩
    · have lt := t.older.kids hi
      have hs : i < T.size := by
        unfold kids at hi
        split at hi
        · rename_i e; exact (Array.getElem?_eq_some_iff.1 e).1
        · omega
      obtain ⟨q, fq, rq⟩ := t.part f1 f2 k i (by omega) hs
      obtain ⟨q₁, q₂, u, v, rfl, e, r1, r2⟩ := rep_tree rq
      unfold kids at hi
      rw [e] at hi
      by_cases k : 0 < one u a
      · exact ⟨q₁, fq.1, one_pos.1 k ▸ r1⟩
      · exact ⟨q₂, fq.2, one_pos.1 (show 0 < one v a by dsimp only at hi; omega) ▸ r2⟩

/-- The numbers of the table are not larger than those of the programs. -/
theorem small (t : Table T c p init prog) (f1 : init.Fits L) (f2 : prog.Fits L) (hL : L ≤ R.w) (hc : R.cells < 2 ^ R.w) (room : b + 5 * T.size ≤ R.cells) :
    (∀ (a : ℕ) (u v : Word), T[a]? = some (u, v) → Small R b u ∧ Small R b v) ∧ Small R b c ∧ Small R b p := by
  refine ⟨fun a u v e => ?_, small_of t.code f1 hL hc room, small_of t.rest f2 hL hc room⟩
  obtain ⟨q, fq, rq⟩ := t.part f1 f2 T.size a (by omega) (Array.getElem?_eq_some_iff.1 e).1
  obtain ⟨q₁, q₂, u', v', rfl, e', r1, r2⟩ := rep_tree rq
  cases e.symm.trans e'
  exact ⟨small_of r1 fq.1 hL hc room, small_of r2 fq.2 hL hc room⟩

theorem closed (t : Table T c p init prog) (e : Ext T h) : Closed (Finset.range T.size) h := fun a ha q hq b hb => by
  have lt := Finset.mem_range.1 ha
  have e' : T[a]? = some T[a] := Array.getElem?_eq_getElem lt
  cases hq.symm.trans (e a _ e')
  obtain ⟨o1, o2⟩ := t.older a _ _ e'
  exact Finset.mem_range.2 ((hb.elim (o1 b) (o2 b)).trans lt)

theorem roots_in (t : Table T c p init prog) : In (Finset.range T.size) c ∧ In (Finset.range T.size) p :=
  ⟨fun _ e => Finset.mem_range.2 (rep_lt t.code e), fun _ e => Finset.mem_range.2 (rep_lt t.rest e)⟩

end Table

/-! ### The program -/

/-- The registers `d₀ d₁` get the word `w`, with a reference. -/
def rootC (d₀ d₁ : Reg) (w : Word) : Cmd := .op (.const d₀ (tag w)) ;; payC w ;; .op (.move d₁ 24) ;; refC w

/-- First round. Register `20`: the end of the array; `21`: the entry that is next. -/
def coldC (T : Heap) (c p : Word) : Cmd :=
  .op (.add 20 5 5) ;; .op (.add 20 20 3) ;; .op (.move 21 3) ;; .op (.const 23 1) ;; .op (.add 7 20 23) ;; .op (.move 22 7) ;; imageC T.toList ;; rootC 0 1 c ;; rootC 28 29 p ;;
  .op (.move 7 22) ;; .op (.const 6 4)

theorem wp_root {d₀ d₁ : Reg} (h4 : 4 ≤ R.w) (hc : R.cells < 2 ^ R.w) (h23 : r 23 = 1) (h7 : r 7 = b) (s : Small R b w)
    (h : ∀ k, w = .ptr k → adr b id k + 5 ≤ R.cells ∧ m (adr b id k + 4) + 1 < 2 ^ R.w)
    (q : ∀ r', (∀ k ∉ [d₀, d₁, 24, 25], r' k = r k) → r' d₀ = tag w → r' d₁ = payOf (adr b id) w → Q r' (bump b w m))
    (hd : [(7 : Reg), 22, 23, 24, 25, d₀, d₁].Nodup := by decide) : wp R (rootC d₀ d₁ w) Q H r m := by
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true, and_true] at hd
  obtain ⟨⟨-, -, -, -, a5, a6⟩, ⟨-, -, -, b5, b6⟩, ⟨-, -, c5, c6⟩, ⟨-, d5, d6⟩, ⟨e5, e6⟩, f6, -⟩ := hd
  have t := tag_le2 w
  have l := lits h4 2 (by norm_num)
  have fin : ∀ r', r' 23 = 1 → r' 7 = b → r' d₀ = tag w → r' d₁ = payOf (adr b id) w → (∀ k ∉ [d₀, d₁, 24, 25], r' k = r k) → wp R (refC w) Q H r' m := fun r' g1 g2 g3 g4 g5 => by
    refine wp_ref hc g1 g2 h fun r2 a2 e2 => q r2 (fun k hk => ?_) ?_ ?_
    · by_cases k22 : k = 22
      · subst k22; rw [e2, g5 _ hk]
      · refine (a2 k ?_).trans (g5 k hk)
        simp only [List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true, and_true] at hk ⊢
        exact ⟨k22, hk.2.2⟩
    · refine (a2 _ ?_).trans g3
      simp only [List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true, and_true]
      exact ⟨Ne.symm b5, Ne.symm d5, Ne.symm e5⟩
    · refine (a2 _ ?_).trans g4
      simp only [List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true, and_true]
      exact ⟨Ne.symm b6, Ne.symm d6, Ne.symm e6⟩
  have keep : ∀ (x y z : ℕ) (k : Reg), k ∉ [d₀, d₁, 24, 25] → set (set (set r d₀ x) 24 y) d₁ z k = r k := fun x y z k hk => by
    simp only [List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true, and_true] at hk
    simp only [reg_set, hk, ite_false]
  cases w with
  | num z =>
    have s : z.natAbs < 2 ^ R.w := s
    simp only [rootC, payC, wp]
    refine ⟨by omega, s, fin _ ?_ ?_ ?_ ?_ (keep _ _ _)⟩
    · simp only [reg_set, c5, c6, Fin.isValue, Fin.reduceEq, ite_false, h23]
    · simp only [reg_set, a5, a6, Fin.isValue, Fin.reduceEq, ite_false, h7]
    · simp only [reg_set, f6, d5, Ne.symm d5, ite_true, ite_false]
    · simp only [reg_set, ite_true]; rfl
  | ptr k =>
    have s : b + 5 * k < 2 ^ R.w := s
    have e : 5 * k + b = payOf (adr b id) (.ptr k) := by simp only [payOf, adr, id]; omega
    simp only [rootC, payC, wp]
    have e' : set (set r d₀ (tag (Word.ptr k))) 24 (5 * k) 24 + set (set r d₀ (tag (Word.ptr k))) 24 (5 * k) 7 = payOf (adr b id) (.ptr k) := by
      simp only [reg_set, a5, Fin.isValue, Fin.reduceEq, ite_true, ite_false, h7, e]
    have s2 : ∀ x y z, set (set (set r d₀ x) 24 y) 24 z = set (set r d₀ x) 24 z := fun x y z => funext fun k => by simp only [set]; split_ifs <;> rfl
    rw [e', s2]
    refine ⟨by omega, by omega, by rw [← e]; omega, fin _ ?_ ?_ ?_ ?_ (keep _ _ _)⟩
    · simp only [reg_set, c5, c6, Fin.isValue, Fin.reduceEq, ite_false, h23]
    · simp only [reg_set, a5, a6, Fin.isValue, Fin.reduceEq, ite_false, h7]
    · simp only [reg_set, f6, d5, Ne.symm d5, ite_true, ite_false]
    · simp only [reg_set, ite_true]

end RangeLIS.Ram.Rc
