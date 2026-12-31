import RangeLIS.Machine.RcOwn

/-!
# `keepC` and `dropC` are right
-/

set_option autoImplicit false

namespace RangeLIS.Ram.Rc

open RangeLIS.Final (Word Heap)

variable {R : Size} {Q H : Post} {r : Reg → ℕ} {m : ℕ → ℕ} {M : Final.Machine} {b N : ℕ} {X : ℕ → ℕ} {h : Heap} {O : Slot → Option Word} {g : Place} {i : Slot} {w : Word}

theorem ne_iff (i : Slot) (k : Reg) : (lo i ≠ k ↔ 2 * i.val ≠ k.val) ∧ (hi i ≠ k ↔ 2 * i.val + 1 ≠ k.val) := by
  constructor <;> rw [Ne, Fin.ext_iff] <;> rfl

theorem small (F : Fit R M b N) : ∀ n, n < 16 → n < 2 ^ R.w := lits F.four

/-- Room for the counters. -/
theorem Counted.room {E : ℕ → ℕ} {f : ℕ} (k : Counted M b h E g f m) (F : Fit R M b N) (le : g.n ≤ N) (few : ∀ x, E x ≤ b + 16) (x : ℕ) :
    refs h g.A E x + 1 < 2 ^ R.w ∧ ∀ a ∈ g.A, adr b g.ψ a + 5 ≤ R.cells := by
  have h1 := k.refs_le x
  have h2 := few x
  have h3 := F.room
  have h4 := F.cells
  refine ⟨by omega, fun a ha => ?_⟩
  have := k.slot a ha
  unfold adr
  omega

theorem wp_isC {a : Reg} {n : ℕ} {c d : Cmd} (hn : n < 2 ^ R.w) (ha : a ≠ 23) (q1 : r a = n → wp R c Q H (set r 23 n) m) (q2 : r a ≠ n → wp R d Q H (set r 23 n) m) :
    wp R (isC a n c d) Q H r m := by
  simp only [isC, wp, set, ha, ite_true, ite_false]
  refine ⟨hn, ?_⟩
  split_ifs with k
  · exact q1 k
  · exact q2 k

/-- One more reference to a word that is in use. -/
theorem wp_keepC {f : ℕ} (F : Fit R M b N) (k : Counted M b h (roots X O) g f m) (le : g.n ≤ N) (few : ∀ x, X x ≤ b) (h0 : r (lo i) = tag w) (h1 : r (hi i) = payOf (adr b g.ψ) w)
    (sys : i ≠ 11 ∧ i ≠ 15) (live : ∀ x, w = .ptr x → 0 < refs h g.A (roots X O) x) (no : O i = none)
    (q : ∀ r' m', Counted M b h (roots X (put O i (some w))) g f m' → (∀ j ∉ [(22 : Reg), 23, 31], r' j = r j) → Q r' m') : wp R (keepC i) Q H r m := by
  have l := small F
  have n1 : i.val ≠ 11 := fun e => sys.1 (Fin.ext e)
  have n2 : i.val ≠ 15 := fun e => sys.2 (Fin.ext e)
  have ro := roots_put X O i (some w)
  rw [no] at ro
  simp only [one', Nat.add_zero] at ro
  refine wp_isC (l 2 (by norm_num)) ((ne_iff i _).1.2 (by simp; omega)) (fun t => ?_) fun t => ?_
  · cases w with
    | num z => rw [h0] at t; have := tag_le z; omega
    | ptr x =>
      have a22 := (ne_iff i 22).2.2 (by simp; omega)
      have a23 := (ne_iff i 23).2.2 (by simp; omega)
      have pos := live x rfl
      have mem := k.refs_pos pos
      obtain ⟨big, inside⟩ := k.room F le (fun x => (roots_le X O x).trans (by have := few x; omega)) x
      have inside := inside x mem
      have hc := F.cells
      have h1 : r (hi i) = adr b g.ψ x := h1
      have cx := k.count x mem (k.alive pos)
      ev l [a22, a23, h1]
      refine ⟨by omega, by omega, by omega, by omega, q _ _ (k.inc pos ro) fun j hj => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
      simp only [set, hj, ite_false]
  · cases w with
    | ptr x => exact absurd h0 t
    | num z =>
      have same : roots X (put O i (some (.num z))) = roots X O := funext fun x => by have := ro x; rw [one_num] at this; omega
      refine q _ _ (by rw [same]; exact k) fun j hj => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
      simp only [set, hj, ite_false]

/-- One reference less. -/
theorem wp_dropC (F : Fit R M b N) (k : Counted M b h (roots X O) g (r 9) m) (le : g.n ≤ N) (few : ∀ x, X x ≤ b) (h0 : r (lo i) = tag w) (h1 : r (hi i) = payOf (adr b g.ψ) w)
    (sys : i ≠ 4 ∧ i ≠ 11 ∧ i ≠ 15) (own : O i = some w)
    (q : ∀ r' m' l, Counted M b h (roots X (put O i none)) { g with dead := l } (r' 9) m' → (∀ j ∉ [(9 : Reg), 22, 23, 31], r' j = r j) → (∀ t < b, m' t = m t) → Q r' m') : wp R (dropC i) Q H r m := by
  have l := small F
  have n0 : i.val ≠ 4 := fun e => sys.1 (Fin.ext e)
  have n1 : i.val ≠ 11 := fun e => sys.2.1 (Fin.ext e)
  have n2 : i.val ≠ 15 := fun e => sys.2.2 (Fin.ext e)
  have ro := roots_put X O i none
  rw [own] at ro
  simp only [one', Nat.add_zero] at ro
  refine wp_isC (l 2 (by norm_num)) ((ne_iff i _).1.2 (by simp; omega)) (fun t => ?_) fun t => ?_
  · cases w with
    | num z => rw [h0] at t; have := tag_le z; omega
    | ptr x =>
      have a22 := (ne_iff i 22).2.2 (by simp; omega)
      have a23 := (ne_iff i 23).2.2 (by simp; omega)
      have a31 := (ne_iff i 31).2.2 (by simp; omega)
      have pos : 0 < refs h g.A (roots X O) x := by have := roots_ge (X := X) own; unfold refs; omega
      have mem := k.refs_pos pos
      obtain ⟨big, inside⟩ := k.room F le (fun x => (roots_le X O x).trans (by have := few x; omega)) x
      have inside := inside x mem
      have hc := F.cells
      have h1 : r (hi i) = adr b g.ψ x := h1
      have cx := k.count x mem (k.alive pos)
      ev l [a22, a23, a31, h1]
      refine ⟨by omega, by omega, ?_⟩
      split_ifs with last
      · refine ⟨by omega, q _ _ _ (k.die (fun y => (ro y).symm) last) (fun j hj => ?_) (k.apart mem _).2.2⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
        simp only [set, hj, ite_false]
      · refine ⟨by omega, by omega, q _ _ g.dead (k.dec (fun y => (ro y).symm) last) (fun j hj => ?_) (k.apart mem _).2.2⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
        simp only [set, hj, ite_false]
  · cases w with
    | ptr x => exact absurd h0 t
    | num z =>
      have same : roots X (put O i none) = roots X O := funext fun x => by have := ro x; rw [one_num] at this; omega
      refine q _ _ g.dead (by rw [same]; exact k) (fun j hj => ?_) fun _ _ => rfl
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
      simp only [set, hj, ite_false]

end RangeLIS.Ram.Rc
