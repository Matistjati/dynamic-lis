import RangeLIS.Machine.RcProg

/-!
# A program that writes a constant heap

`imageC l`: the pairs of the list `l` are written one after the other, five cells each, as `RcCount.lean` wants them. The numbers of references are not constants of the program: when a pair is written, the
fifth cells of its two parts are counted up. Pairs refer to older pairs only, so these cells are there already. `Img … j`: the first `j` pairs are written.
-/

set_option autoImplicit false

namespace RangeLIS.Ram.Rc

open RangeLIS.Final (Word Heap)
open RangeLIS.Machine.Sim

/-- `24` gets the number of `w`, or its address. Register `7` has the address of the first pair. -/
def payC : Word → Cmd
  | .num z => .op (.const 24 z.natAbs)
  | .ptr k => .op (.const 24 (5 * k)) ;; .op (.add 24 24 7)

/-- The two words of `w` go to the cells from register `22` on. -/
def wordC (w : Word) : Cmd :=
  .op (.const 24 (tag w)) ;; .op (.store 22 24) ;; .op (.add 22 22 23) ;; payC w ;; .op (.store 22 24) ;; .op (.add 22 22 23)

/-- One reference more to `w`. -/
def refC : Word → Cmd
  | .num _ => .skip
  | .ptr k => .op (.const 24 (5 * k + 4)) ;; .op (.add 24 24 7) ;; .op (.load 25 24) ;; .op (.add 25 25 23) ;; .op (.store 24 25)

def pairC (u v : Word) : Cmd := wordC u ;; wordC v ;; .op (.const 24 0) ;; .op (.store 22 24) ;; .op (.add 22 22 23) ;; refC u ;; refC v

def imageC : List (Word × Word) → Cmd
  | [] => .skip
  | (u, v) :: l => pairC u v ;; imageC l

variable {R : Size} {Q H : Post} {r : Reg → ℕ} {m m₀ : ℕ → ℕ} {b p j : ℕ} {T : Heap} {E : ℕ → ℕ} {u v w : Word}

theorem reg_set (f : Reg → ℕ) (i k : Reg) (n : ℕ) : set f i n k = if k = i then n else f k := rfl

/-- The memory after `refC w`. -/
def bump (b : ℕ) : Word → (ℕ → ℕ) → ℕ → ℕ
  | .num _, m => m
  | .ptr k, m => set m (adr b id k + 4) (m (adr b id k + 4) + 1)

theorem bump_count (b : ℕ) (w : Word) (m : ℕ → ℕ) (i : ℕ) : bump b w m (adr b id i + 4) = m (adr b id i + 4) + one w i := by
  cases w with
  | num z => simp [bump, one]
  | ptr k =>
    by_cases e : i = k
    · subst e; simp [bump, one, set]
    · have : adr b id i + 4 ≠ adr b id k + 4 := by unfold adr; simp only [id]; omega
      change set m _ _ _ = _
      rw [set_ne this]
      simp [one, Ne.symm e]

theorem bump_other {x : ℕ} (h : ∀ k, x ≠ adr b id k + 4) (w : Word) (m : ℕ → ℕ) : bump b w m x = m x := by
  cases w with
  | num z => rfl
  | ptr k => exact set_ne (h k)

/-- All numbers are words of the RAM. -/
def Small (R : Size) (b : ℕ) (w : Word) : Prop := payOf (adr b id) w < 2 ^ R.w

theorem tag_le2 (w : Word) : tag w ≤ 2 := by
  cases w with
  | num z => rw [tag_num]; split_ifs <;> omega
  | ptr a => exact le_rfl

theorem wp_word (h4 : 4 ≤ R.w) (hc : R.cells < 2 ^ R.w) (h22 : r 22 = p) (h23 : r 23 = 1) (h7 : r 7 = b) (hp : p + 2 ≤ R.cells) (s : Small R b w)
    (q : ∀ r', (∀ k ∉ [(22 : Reg), 24, 25], r' k = r k) → r' 22 = p + 2 → Q r' (set (set m p (tag w)) (p + 1) (payOf (adr b id) w))) : wp R (wordC w) Q H r m := by
  have t := tag_le2 w
  have l := lits h4 2 (by norm_num)
  cases w with
  | num z =>
    have s : z.natAbs < 2 ^ R.w := s
    simp only [wordC, payC, wp, reg_set, Fin.isValue, Fin.reduceEq, ite_true, ite_false, h22, h23]
    refine ⟨by omega, by omega, by omega, s, by omega, by omega, q _ (fun k hk => ?_) (by simp only [reg_set, ite_true])⟩
    simp only [List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true, and_true] at hk
    simp only [reg_set, hk, ite_false]
  | ptr k =>
    have s : b + 5 * k < 2 ^ R.w := s
    have e : 5 * k + b = payOf (adr b id) (.ptr k) := by simp only [payOf, adr, id]; omega
    simp only [wordC, payC, wp, reg_set, Fin.isValue, Fin.reduceEq, ite_true, ite_false, h22, h23, h7, e]
    refine ⟨by omega, by omega, by omega, by omega, by rw [← e]; omega, by omega, by omega, q _ (fun k hk => ?_) (by simp only [reg_set, ite_true])⟩
    simp only [List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true, and_true] at hk
    simp only [reg_set, hk, ite_false]

theorem wp_ref (hc : R.cells < 2 ^ R.w) (h23 : r 23 = 1) (h7 : r 7 = b) (h : ∀ k, w = .ptr k → adr b id k + 5 ≤ R.cells ∧ m (adr b id k + 4) + 1 < 2 ^ R.w)
    (q : ∀ r', (∀ k ∉ [(22 : Reg), 24, 25], r' k = r k) → r' 22 = r 22 → Q r' (bump b w m)) : wp R (refC w) Q H r m := by
  cases w with
  | num z => exact q r (fun _ _ => rfl) rfl
  | ptr k =>
    obtain ⟨h1, h2⟩ := h k rfl
    have e : 5 * k + 4 + b = adr b id k + 4 := by simp only [adr, id]; omega
    simp only [refC, wp, reg_set, Fin.isValue, Fin.reduceEq, ite_true, ite_false, h23, h7, e]
    refine ⟨by omega, by omega, by omega, h2, by omega, q _ (fun k hk => ?_) (by simp only [reg_set, Fin.isValue, Fin.reduceEq, ite_false])⟩
    simp only [List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true, and_true] at hk
    simp only [reg_set, hk, ite_false]

/-! ### The heap in memory -/

/-- Pairs refer to older pairs only. -/
def Older (T : Heap) : Prop := ∀ (a : ℕ) (u v : Word), T[a]? = some (u, v) → (∀ k, u = .ptr k → k < a) ∧ ∀ k, v = .ptr k → k < a

theorem Older.kids (o : Older T) {a x : ℕ} (h : 0 < kids T a x) : x < a := by
  unfold Rc.kids at h
  split at h
  · rename_i u v e
    by_cases k : 0 < one u x
    · exact (o a u v e).1 x (one_pos.1 k)
    · exact (o a u v e).2 x (one_pos.1 (by omega))
  · omega

/-- The first `j` pairs of `T` are in the memory; besides the references from them there are those of `E`. Below `b` the memory is `m₀`. -/
structure Img (b : ℕ) (T : Heap) (E : ℕ → ℕ) (j : ℕ) (m₀ m : ℕ → ℕ) : Prop where
  low : ∀ x < b, m x = m₀ x
  cells : ∀ i < j, ∀ u v, T[i]? = some (u, v) → m (adr b id i) = tag u ∧ m (adr b id i + 1) = payOf (adr b id) u ∧ m (adr b id i + 2) = tag v ∧ m (adr b id i + 3) = payOf (adr b id) v
  count : ∀ i < j, m (adr b id i + 4) = refs T (Finset.range j) E i

theorem kids_le (T : Heap) (a x : ℕ) : kids T a x ≤ 2 := by
  unfold kids
  split
  · have := one_le ‹_› x; rename_i u v _; have := one_le u x; have := one_le v x; omega
  · omega

theorem refs_le (T : Heap) (E : ℕ → ℕ) (j x : ℕ) : refs T (Finset.range j) E x ≤ E x + 2 * j := by
  unfold refs
  have : ∑ a ∈ Finset.range j, kids T a x ≤ ∑ _a ∈ Finset.range j, 2 := Finset.sum_le_sum fun a _ => kids_le T a x
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at this
  omega

/-- One root more. -/
theorem Img.root (i : Img b T E j m₀ m) (w : Word) : Img b T (fun x => E x + one w x) j m₀ (bump b w m) := by
  refine ⟨fun x hx => (bump_other (fun k => by unfold adr; omega) _ _).trans (i.low x hx), fun a ha u v e => ?_, fun a ha => ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := i.cells a ha u v e
    refine ⟨(bump_other ?_ _ _).trans h1, (bump_other ?_ _ _).trans h2, (bump_other ?_ _ _).trans h3, (bump_other ?_ _ _).trans h4⟩ <;> intro k <;> unfold adr <;> simp only [id] <;> omega
  · rw [bump_count, i.count a ha]; unfold refs; dsimp only; omega

/-- The memory with one pair more. -/
def write (b j : ℕ) (u v : Word) (m : ℕ → ℕ) : ℕ → ℕ :=
  set (set (set (set (set m (adr b id j) (tag u)) (adr b id j + 1) (payOf (adr b id) u)) (adr b id j + 2) (tag v)) (adr b id j + 2 + 1) (payOf (adr b id) v)) (adr b id j + 4) 0

theorem write_other {x : ℕ} (h : ∀ k < 5, x ≠ adr b id j + k) : write b j u v m x = m x := by
  unfold write
  rw [set_ne (h 4 (by norm_num)), set_ne (h 3 (by norm_num)), set_ne (h 2 (by norm_num)), set_ne (h 1 (by norm_num)), set_ne (by simpa using h 0 (by norm_num))]

theorem Img.pair (i : Img b T (fun _ => 0) j m₀ m) (o : Older T) (e : T[j]? = some (u, v)) : Img b T (fun _ => 0) (j + 1) m₀ (bump b v (bump b u (write b j u v m))) := by
  have far : ∀ i < j, ∀ t < 5, ∀ k < 5, adr b id i + t ≠ adr b id j + k := fun i hi t ht k hk => by simp only [adr, id]; omega
  have no : ∀ a t, t < 4 → ∀ k, adr b id a + t ≠ adr b id k + 4 := fun a t ht k => by simp only [adr, id]; omega
  refine ⟨fun x hx => ?_, fun a ha u' v' e' => ?_, fun a ha => ?_⟩
  · rw [bump_other (fun k => by unfold adr; omega), bump_other (fun k => by unfold adr; omega), write_other fun k _ => by unfold adr; omega]
    exact i.low x hx
  · have n0 := fun k => no a 0 (by norm_num) k
    rw [Nat.add_zero] at n0
    rw [bump_other n0, bump_other n0, bump_other (no a 1 (by norm_num)), bump_other (no a 1 (by norm_num)), bump_other (no a 2 (by norm_num)), bump_other (no a 2 (by norm_num)),
      bump_other (no a 3 (by norm_num)), bump_other (no a 3 (by norm_num))]
    obtain h | rfl := Nat.lt_succ_iff_lt_or_eq.1 ha
    · have f0 := far a h 0 (by norm_num)
      rw [Nat.add_zero] at f0
      rw [write_other f0, write_other (far a h 1 (by norm_num)), write_other (far a h 2 (by norm_num)), write_other (far a h 3 (by norm_num))]
      exact i.cells a h u' v' e'
    · cases e.symm.trans e'
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [write, set, adr, id] <;> split_ifs <;> first | rfl | omega
  · rw [bump_count, bump_count]
    have k : kids T j a = one u a + one v a := by unfold kids; rw [e]
    unfold refs
    rw [Finset.sum_range_succ, k]
    obtain h | rfl := Nat.lt_succ_iff_lt_or_eq.1 ha
    · rw [write_other (far a h 4 (by norm_num)), i.count a h]; unfold refs; omega
    · have z : ∑ x ∈ Finset.range a, kids T x a = 0 := Finset.sum_eq_zero fun x hx => by
        by_contra c
        have := o.kids (Nat.pos_of_ne_zero c)
        have := Finset.mem_range.1 hx
        omega
      rw [z]
      simp [write, set]

theorem wp_image (h4 : 4 ≤ R.w) (hc : R.cells < 2 ^ R.w) (o : Older T) (s : ∀ (a : ℕ) (u v : Word), T[a]? = some (u, v) → Small R b u ∧ Small R b v) (room : b + 5 * T.size + 5 ≤ R.cells) :
    ∀ (l : List (Word × Word)) {j : ℕ} {r : Reg → ℕ} {m : ℕ → ℕ}, T.toList.drop j = l → j ≤ T.size → Img b T (fun _ => 0) j m₀ m → r 22 = adr b id j → r 23 = 1 → r 7 = b →
      (∀ r' m', (∀ k ∉ [(22 : Reg), 24, 25], r' k = r k) → r' 22 = adr b id T.size → Img b T (fun _ => 0) T.size m₀ m' → Q r' m') → wp R (imageC l) Q H r m
  | [], j, r, m, hl, le, i, h22, h23, h7, q => by
    have : j = T.size := by
      have := List.drop_eq_nil_iff.1 hl
      rw [Array.length_toList] at this
      omega
    subst this
    exact q r m (fun _ _ => rfl) h22 i
  | (u, v) :: l, j, r, m, hl, le, i, h22, h23, h7, q => by
    have e : T[j]? = some (u, v) := by
      rw [← Array.getElem?_toList, ← List.head?_drop, hl]; rfl
    have lt : j < T.size := (Array.getElem?_eq_some_iff.1 e).1
    have hl' : T.toList.drop (j + 1) = l := by rw [← List.tail_drop, hl]; rfl
    obtain ⟨s1, s2⟩ := s j u v e
    obtain ⟨o1, o2⟩ := o j u v e
    have hj : adr b id j + 5 ≤ R.cells := by simp only [adr, id]; omega
    have b1 : ∀ k < j, adr b id k + 5 ≤ R.cells ∧ bump b u (write b j u v m) (adr b id k + 4) + 1 < 2 ^ R.w ∧ write b j u v m (adr b id k + 4) + 1 < 2 ^ R.w := fun k hk => by
      have c := i.count k hk
      have := refs_le T (fun _ => 0) j k
      have := one_le u k
      rw [bump_count, write_other (fun t ht => by simp only [adr, id]; omega), c]
      refine ⟨by simp only [adr, id]; omega, ?_, ?_⟩ <;> omega
    simp only [imageC, pairC, wp]
    refine wp_word h4 hc h22 h23 h7 (by omega) s1 fun r1 a1 e1 => ?_
    refine wp_word h4 hc e1 ((a1 _ (by decide)).trans h23) ((a1 _ (by decide)).trans h7) (by omega) s2 fun r2 a2 e2 => ?_
    have h23' : r2 23 = 1 := (a2 _ (by decide)).trans ((a1 _ (by decide)).trans h23)
    have h7' : r2 7 = b := (a2 _ (by decide)).trans ((a1 _ (by decide)).trans h7)
    refine ⟨lits h4 0 (by norm_num), ?_⟩
    simp only [reg_set, Fin.isValue, Fin.reduceEq, ite_true, ite_false, e2, h23']
    refine ⟨by omega, by omega, ?_⟩
    change wp R (refC u) _ H _ (write b j u v m)
    refine wp_ref hc (by simp only [reg_set, Fin.isValue, Fin.reduceEq, ite_false, h23']) (by simp only [reg_set, Fin.isValue, Fin.reduceEq, ite_false, h7'])
      (fun k hk => ⟨(b1 k (o1 k hk)).1, (b1 k (o1 k hk)).2.2⟩) fun r3 a3 e3 => ?_
    refine wp_ref hc ((a3 _ (by decide)).trans (by simp only [reg_set, Fin.isValue, Fin.reduceEq, ite_false, h23']))
      ((a3 _ (by decide)).trans (by simp only [reg_set, Fin.isValue, Fin.reduceEq, ite_false, h7'])) (fun k hk => ⟨(b1 k (o2 k hk)).1, (b1 k (o2 k hk)).2.1⟩) fun r4 a4 e4 => ?_
    have all : ∀ k ∉ [(22 : Reg), 24, 25], r4 k = r k := fun k hk => by
      have hk' := hk
      simp only [List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true, and_true] at hk'
      rw [a4 k hk, a3 k hk]
      simp only [reg_set, hk', ite_false]
      rw [a2 k hk, a1 k hk]
    refine wp_image h4 hc o s room l hl' lt (i.pair o e) (e4.trans (e3.trans ?_)) ((all _ (by decide)).trans h23) ((all _ (by decide)).trans h7) fun r' m' a h22 im => q r' m' (fun k hk => (a k hk).trans (all k hk)) h22 im
    simp only [reg_set, ite_true, adr, id]; omega

end RangeLIS.Ram.Rc
