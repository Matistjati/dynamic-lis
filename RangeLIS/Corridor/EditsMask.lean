module

public import RangeLIS.Corridor.Contracts

/-!
# One edit of a word: the zero-one mask

For the word `u ++ h :: v` against `u ++ v` write `A = T u`, `B = T v`. The new value at `(x, z)` is the larger of the old
one and of `A x (h − 1) + 1 + B h z`, the best chain through the new letter. The difference is `0` or `1`. It is `1` exactly
if every split `t` of the old word loses: `A x t + B t z < A x (h − 1) + 1 + B h z`.

**One argument gives both convexity statements.** If the split `t` does not lose at `(p, q)` and `t < h`, then by anti-Monge
in `A` and in `B` the same `t` does not lose at any pair to the lower left; if `h ≤ t`, at no pair to the upper right. So two
ordered ones enclose only ones (`Ins.mask`; with weights at the end: `Ins.gain_convex` in `EditsGain`).
-/

@[expose] public section

namespace RangeLIS.Corridor.EditsAux

/-! ### Maxima and transfers -/

theorem opt_ge {f : ℕ → ℤ} {lo hi t : ℕ} (h1 : lo ≤ t) (h2 : t ≤ hi) : f t ≤ opt f lo hi := by
  have hm : t ∈ Finset.Icc lo hi := Finset.mem_Icc.2 ⟨h1, h2⟩
  unfold opt
  rw [dite_eq_left ⟨t, hm⟩]
  exact Finset.le_sup' f hm

theorem opt_attained (f : ℕ → ℤ) {lo hi : ℕ} (h : lo ≤ hi) : ∃ t, lo ≤ t ∧ t ≤ hi ∧ opt f lo hi = f t := by
  have hn : (Finset.Icc lo hi).Nonempty := Finset.nonempty_Icc.2 h
  obtain ⟨t, ht, e⟩ := Finset.exists_mem_eq_sup' hn f
  rw [Finset.mem_Icc] at ht
  exact ⟨t, ht.1, ht.2, by unfold opt; rw [dite_eq_left hn, e]⟩

theorem right_mono {A : ℕ → ℕ → ℤ} (hA : IsTransfer A) (x : ℕ) {z z' : ℕ} (h : z ≤ z') : A x z ≤ A x z' :=
  monotone_nat_of_le_succ (fun n => (hA.right x n).1) h

theorem left_anti {A : ℕ → ℕ → ℤ} (hA : IsTransfer A) (z : ℕ) {x x' : ℕ} (h : x ≤ x') : A x' z ≤ A x z :=
  antitone_nat_of_succ_le (f := fun n => A n z) (fun n => (hA.left n z).1) h

theorem T_single (h x z : ℕ) : T [h] x z = if x < h ∧ h ≤ z then 1 else 0 := by
  unfold T
  by_cases c : x < h ∧ h ≤ z
  · simp [c, lis]
  · simp [c, lis]

/-! ### The insertion of one letter -/

/-- `O` is the composition of `A` and `B`, and `N` the same with a letter of height `h` between them. -/
structure Ins (A B O N : ℕ → ℕ → ℤ) (h : ℕ) : Prop where
  tA : IsTransfer A
  tB : IsTransfer B
  lo : ∀ x t z, x ≤ t → t ≤ z → A x t + B t z ≤ O x z
  att : ∀ x z, x ≤ z → ∃ t, x ≤ t ∧ t ≤ z ∧ O x z = A x t + B t z
  new : ∀ x z, x < h → h ≤ z → N x z = max (O x z) (A x (h - 1) + 1 + B h z)
  old : ∀ x z, ¬ (x < h ∧ h ≤ z) → N x z = O x z

theorem ins_word (ht : TransferStmt) (hc : ConcatStmt) (u v : Word) (h : ℕ) (nd : (u ++ h :: v).Nodup) :
    Ins (T u) (T v) (T (u ++ v)) (T (u ++ h :: v)) h := by
  have nu : u.Nodup := nd.of_append_left
  have nhv : (h :: v).Nodup := nd.of_append_right
  have nv : v.Nodup := (List.nodup_cons.1 nhv).2
  have nuv : (u ++ v).Nodup := nd.sublist ((List.Sublist.refl u).append (List.sublist_cons_self h v))
  have tA := ht u nu
  have tB := ht v nv
  have lo : ∀ x t z, x ≤ t → t ≤ z → T u x t + T v t z ≤ T (u ++ v) x z := by
    intro x t z h1 h2
    rw [hc u v x z (h1.trans h2)]
    exact opt_ge (f := fun t => T u x t + T v t z) h1 h2
  have up : ∀ x t s z, x ≤ t → t ≤ s → s ≤ z → T u x t + (T [h] t s + T v s z) ≤ T (u ++ h :: v) x z := by
    intro x t s z h1 h2 h3
    have e1 : T [h] t s + T v s z ≤ T (h :: v) t z := by
      have e := hc [h] v t z (h2.trans h3)
      rw [List.singleton_append] at e
      rw [e]
      exact opt_ge (f := fun s => T [h] t s + T v s z) h2 h3
    have e2 : T u x t + T (h :: v) t z ≤ T (u ++ h :: v) x z := by
      rw [hc u (h :: v) x z (h1.trans (h2.trans h3))]
      exact opt_ge (f := fun t => T u x t + T (h :: v) t z) h1 (h2.trans h3)
    omega
  have down : ∀ x z, x ≤ z → ∃ t s, x ≤ t ∧ t ≤ s ∧ s ≤ z ∧
      T (u ++ h :: v) x z = T u x t + (T [h] t s + T v s z) := by
    intro x z hxz
    obtain ⟨t, h1, h2, e⟩ := opt_attained (fun t => T u x t + T (h :: v) t z) hxz
    obtain ⟨s, h3, h4, e'⟩ := opt_attained (fun s => T [h] t s + T v s z) h2
    refine ⟨t, s, h1, h3, h4, ?_⟩
    have a := hc u (h :: v) x z hxz
    have b := hc [h] v t z h2
    rw [List.singleton_append] at b
    rw [a, e, ← e', ← b]
  have keep : ∀ x z, x ≤ z → T (u ++ v) x z ≤ T (u ++ h :: v) x z := by
    intro x z hxz
    obtain ⟨t, h1, h2, e⟩ := opt_attained (fun t => T u x t + T v t z) hxz
    have a := up x t t z h1 le_rfl h2
    rw [T_single, ite_eq_right (by omega)] at a
    rw [hc u v x z hxz, e]
    omega
  refine ⟨tA, tB, lo, ?_, ?_, ?_⟩
  · intro x z hxz
    obtain ⟨t, h1, h2, e⟩ := opt_attained (fun t => T u x t + T v t z) hxz
    exact ⟨t, h1, h2, by rw [hc u v x z hxz, e]⟩
  · intro x z h1 h2
    apply le_antisymm
    · obtain ⟨t, s, a, b, c, e⟩ := down x z (by omega)
      rw [e, T_single]
      split_ifs with hs
      · have p := right_mono tA x (show t ≤ h - 1 by omega)
        have q := left_anti tB z hs.2
        exact le_max_of_le_right (by omega)
      · have p := left_anti tB z b
        have q := lo x t z a (b.trans c)
        exact le_max_of_le_left (by omega)
    · refine max_le (keep x z (by omega)) ?_
      have a := up x (h - 1) h z (by omega) (by omega) h2
      rw [T_single, ite_eq_left (by omega)] at a
      omega
  · intro x z hn
    rcases le_or_gt x z with hxz | hxz
    · refine le_antisymm ?_ (keep x z hxz)
      obtain ⟨t, s, a, b, c, e⟩ := down x z hxz
      rw [e, T_single, ite_eq_right (by omega)]
      have p := left_anti tB z b
      have q := lo x t z a (b.trans c)
      omega
    · rw [(ht _ nd).diag x z hxz.le, (ht _ nuv).diag x z hxz.le]

/-- An edit is an insertion, read forwards or backwards. -/
theorem edit_ins (ht : TransferStmt) (hc : ConcatStmt) {w w' : Word} (e : Edit w w') :
    ∃ A B h, Ins A B (T w) (T w') h ∨ Ins A B (T w') (T w) h := by
  cases e with
  | ins u v h nd => exact ⟨_, _, h, Or.inl (ins_word ht hc u v h nd)⟩
  | del u v h nd => exact ⟨_, _, h, Or.inr (ins_word ht hc u v h nd)⟩

/-! ### The mask -/

/-- Zeros and ones; two ordered ones enclose only ones. -/
structure IsMask (M : ℕ → ℕ → ℤ) : Prop where
  bit : ∀ x z, M x z = 0 ∨ M x z = 1
  box : ∀ x z x' z' p q, M x z = 1 → M x' z' = 1 → x ≤ p → p ≤ x' → z ≤ q → q ≤ z' → M p q = 1

variable {A B O N : ℕ → ℕ → ℤ} {h : ℕ}

theorem Ins.bit (I : Ins A B O N h) (x z : ℕ) : N x z - O x z = 0 ∨ N x z - O x z = 1 := by
  by_cases c : x < h ∧ h ≤ z
  · have a := I.new x z c.1 c.2
    have b := I.lo x (h - 1) z (by omega) (by omega)
    have d := left_anti I.tB z (show h - 1 ≤ h by omega)
    omega
  · have a := I.old x z c
    omega

/-- Where the difference is one, the new letter is used and every old split loses. -/
theorem Ins.one (I : Ins A B O N h) {x z : ℕ} (e : N x z - O x z = 1) :
    x < h ∧ h ≤ z ∧ N x z = A x (h - 1) + 1 + B h z ∧ O x z = A x (h - 1) + B h z := by
  by_cases c : x < h ∧ h ≤ z
  · have a := I.new x z c.1 c.2
    have b := I.lo x (h - 1) z (by omega) (by omega)
    have d := left_anti I.tB z (show h - 1 ≤ h by omega)
    refine ⟨c.1, c.2, ?_, ?_⟩ <;> omega
  · have a := I.old x z c
    omega

/-- Two ordered ones enclose only ones. -/
theorem Ins.mask (I : Ins A B O N h) : IsMask fun x z => N x z - O x z := by
  refine ⟨I.bit, ?_⟩
  intro x z x' z' p q e e' hp hp' hq hq'
  obtain ⟨a1, a2, -, a4⟩ := I.one e
  obtain ⟨b1, b2, -, b4⟩ := I.one e'
  rcases I.bit p q with c | c
  swap
  · exact c
  exfalso
  have n := I.new p q (by omega) (by omega)
  obtain ⟨t, t1, t2, t3⟩ := I.att p q (by omega)
  rcases lt_or_ge t h with k | k
  · have m1 := I.tA.monge x p t (h - 1) hp t1 (by omega)
    have m2 := I.tB.monge t h z q k.le a2 hq
    have m3 := I.lo x t z (by omega) (by omega)
    omega
  · have m1 := I.tA.monge p x' (h - 1) t hp' (by omega) (by omega)
    have m2 := I.tB.monge h t q z' k t2 hq'
    have m3 := I.lo x' t z' (by omega) (by omega)
    omega

end RangeLIS.Corridor.EditsAux
