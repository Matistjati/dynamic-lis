import RangeLIS.Machine.Locality
import RangeLIS.Machine.Addresses
import RangeLIS.Machine.Problem

/-!
# Nothing is for free: the array has to be read

`must_read`: let **any** two programs, of any size and with any constants, answer the one query `LIS(A[0 .. n-1])` correctly for the arrays that are `0`
everywhere, or `0` with a single `1`. Then `n ≤ 3 t₀ + 3 q + 2`, where `t₀` and `q` are the steps of preprocessing and of the query. So the machine has no
way to know the array without steps that pay for it: not by the choice of `t₀`, `q`, `S` after the input, not by the word size, the
tape, the parameter `i`, or programs that depend on `n`.
`no_free_preprocessing`: a statement that promises too much is false: words of `C bits` bits, and preprocessing and the query in `C bits^C` steps. (`must_read` holds for every word size, so by
reading the same is true if the word size has a constant of its own, as in the first statement.)
-/

set_option autoImplicit false

namespace RangeLIS.Final

open Word

/-- What `load` adds, and the word that it returns, depend on the size of the heap only. -/
theorem load_same (T : Tree) : ∀ {h g : Heap}, h.size = g.size → ∃ ps : List (Word × Word), (T.load h).1 = h ++ ps.toArray ∧
    (T.load g).1 = g ++ ps.toArray ∧ (T.load h).2 = (T.load g).2 := by
  induction T with
  | num z => exact fun _ => ⟨[], by simp [Tree.load], by simp [Tree.load], rfl⟩
  | pair a b iha ihb =>
    intro h g e
    obtain ⟨ps, h1, g1, w1⟩ := iha e
    have e1 : (a.load h).1.size = (a.load g).1.size := by rw [h1, g1]; simp [e]
    obtain ⟨qs, h2, g2, w2⟩ := ihb e1
    have e2 : (b.load (a.load h).1).1.size = (b.load (a.load g).1).1.size := by rw [h2, g2]; simp [e1]
    refine ⟨ps ++ qs ++ [((a.load h).2, (b.load (a.load h).1).2)], ?_, ?_, congrArg ptr e2⟩
    · change (b.load (a.load h).1).1.push _ = _
      rw [h2, h1]; simp
    · change (b.load (a.load g).1).1.push _ = _
      rw [← w1, ← w2, g2, g1]; simp

/-- Two arrays that differ in cell `k` only give heaps that differ in one pair only. -/
theorem load_cell (u v : ℤ) : ∀ (k m : ℕ) (h g : Heap) (F : Finset ℕ), Agree F h g → h.size + k ∉ F →
    let l := fun y : ℤ => listOf ((List.replicate k (some 0) ++ some y :: List.replicate m (some 0)).map cell)
    Agree F ((l u).load h).1 ((l v).load g).1 ∧ ((l u).load h).2 = ((l v).load g).2
  | 0, m, h, g, F, a, no => by
    intro l
    have a1 : Agree F (h.push (num u, num 0)) (g.push (num v, num 0)) := by
      refine ⟨by simp [a.1], fun b hb => ?_⟩
      rw [Array.getElem?_push, Array.getElem?_push, ← a.1, ite_eq_right (fun e => no (by rw [Nat.add_zero, ← e]; exact hb)),
        ite_eq_right (fun e => no (by rw [Nat.add_zero, ← e]; exact hb))]
      exact a.2 b hb
    obtain ⟨ps, h1, g1, w⟩ := load_same (listOf ((List.replicate m (some 0)).map cell)) a1.1
    have a2 := a1.append ps (G := F) fun _ hb _ => hb
    refine ⟨?_, congrArg ptr (by rw [h1, g1]; exact a2.1)⟩
    have := a2.append [(ptr h.size, ((listOf ((List.replicate m (some 0)).map cell)).load (h.push (num u, num 0))).2)] (G := F) fun _ hb _ => hb
    rw [← h1, ← g1] at this
    convert this using 1
    · simp only [l, List.replicate_zero, List.nil_append, List.map_cons, listOf, cell, Tree.load, cons]
      simp
    · simp only [l, List.replicate_zero, List.nil_append, List.map_cons, listOf, cell, Tree.load, cons, w, a.1]
      simp
  | k + 1, m, h, g, F, a, no => by
    intro l
    have a1 : Agree F (h.push (num 0, num 0)) (g.push (num 0, num 0)) := by
      have := a.append [(num 0, num 0)] (G := F) fun _ hb _ => hb
      simpa using this
    obtain ⟨a2, w⟩ := load_cell u v k m _ _ F a1 (by rw [Array.size_push]; rwa [Nat.add_assoc, Nat.add_comm 1 k])
    refine ⟨?_, congrArg ptr a2.1⟩
    have := a2.append [(ptr h.size, ((listOf ((List.replicate k (some 0) ++ some u :: List.replicate m (some 0)).map cell)).load
      (h.push (num 0, num 0))).2)] (G := F) fun _ hb _ => hb
    convert this using 1
    · simp only [l, List.replicate_succ, List.cons_append, List.map_cons, listOf, cell, Tree.load, cons]
      simp
    · simp only [l, List.replicate_succ, List.cons_append, List.map_cons, listOf, cell, Tree.load, cons, w, a.1]
      simp

/-- The array with `y` in cell `k` and `0` in the `m` cells behind it and in the `k` before. -/
def single (k m : ℕ) (y : ℤ) : List (Option ℤ) := List.replicate k (some 0) ++ some y :: List.replicate m (some 0)

theorem lis_single_zero (k m : ℕ) : lis (single k m 0) = 1 := by
  refine (lis_isGreatest _).unique ⟨⟨{k}, ⟨?_, ?_⟩, by simp⟩, ?_⟩
  · simp [single]
  · intro i hi j hj lt; simp at hi hj; omega
  · rintro _ ⟨I, hI, rfl⟩
    refine Finset.card_le_one.2 fun i hi j hj => ?_
    have zero : ∀ i ∈ I, (single k m 0)[i]? = some (some 0) := fun i hi => by
      obtain ⟨x, hx⟩ := hI.1 i hi
      have : some x ∈ single k m 0 := List.mem_of_getElem? hx
      simp [single] at this
      rw [hx]; rcases this with h | h | h <;> simp [h]
    by_contra ne
    rcases lt_or_gt_of_ne ne with lt | lt
    · exact absurd (hI.2 i hi j hj lt 0 0 (zero i hi) (zero j hj)) (by simp)
    · exact absurd (hI.2 j hj i hi lt 0 0 (zero j hj) (zero i hi)) (by simp)

theorem first (k m : ℕ) (hk : 1 ≤ k) : (single k m 1)[0]? = some (some 0) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

theorem two_le_lis_single {k : ℕ} (hk : 1 ≤ k) (m : ℕ) : 2 ≤ lis (single k m 1) := by
  refine (lis_isGreatest _).2 ⟨{0, k}, ⟨?_, ?_⟩, Finset.card_pair (by omega)⟩
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact ⟨0, first k m hk⟩
    · exact ⟨1, by simp [single]⟩
  · intro i hi j hj lt x y hx hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = k := by omega
    have e0 := first j m hk
    have e1 : (single j m 1)[j]? = some (some 1) := by simp [single]
    rw [e0] at hx; rw [e1] at hy; cases hx; cases hy; norm_num

/-- The heap and the argument of `init`, from the heap `h₀` with the programs. -/
def begin' (h₀ : Heap) (i : Tree) (A : List (Option ℤ)) : Heap × Word := (Tree.pair (listOf (A.map cell)) i).load h₀

theorem begin_cell (h₀ : Heap) (i : Tree) (k m : ℕ) {F : Finset ℕ} (no : h₀.size + k ∉ F) :
    Agree F (begin' h₀ i (single k m 0)).1 (begin' h₀ i (single k m 1)).1 ∧ (begin' h₀ i (single k m 0)).2 = (begin' h₀ i (single k m 1)).2 := by
  obtain ⟨a1, w⟩ := load_cell 0 1 k m h₀ h₀ F ⟨rfl, fun _ _ => rfl⟩ no
  obtain ⟨qs, q1, q2, w'⟩ := load_same i a1.1
  have a2 := a1.append qs (G := F) fun _ hb _ => hb
  rw [← q1, ← q2] at a2
  have a3 := a2.append [(((listOf ((single k m 0).map cell)).load h₀).2, (i.load ((listOf ((single k m 0).map cell)).load h₀).1).2)]
    (G := F) fun _ hb _ => hb
  refine ⟨?_, congrArg ptr a2.1⟩
  have e0 : (begin' h₀ i (single k m 0)).1 = (i.load ((listOf ((single k m 0).map cell)).load h₀).1).1 ++
      [(((listOf ((single k m 0).map cell)).load h₀).2, (i.load ((listOf ((single k m 0).map cell)).load h₀).1).2)].toArray :=
    Array.push_eq_append
  have e1 : (begin' h₀ i (single k m 1)).1 = (i.load ((listOf ((single k m 1).map cell)).load h₀).1).1 ++
      [(((listOf ((single k m 1).map cell)).load h₀).2, (i.load ((listOf ((single k m 1).map cell)).load h₀).1).2)].toArray :=
    Array.push_eq_append
  have w1 : ((listOf ((single k m 0).map cell)).load h₀).2 = ((listOf ((single k m 1).map cell)).load h₀).2 := w
  have w2 : (i.load ((listOf ((single k m 0).map cell)).load h₀).1).2 = (i.load ((listOf ((single k m 1).map cell)).load h₀).1).2 := w'
  rw [e0, e1, ← w1, ← w2]
  exact a3

/-- **Preprocessing and one operation look at few pairs of the first heap**, and in every heap that agrees there the output is the same. -/
theorem one_local {M₀ M : Machine} {S t₀ t : ℕ} {H h' : Heap} {c x p d : Word} {o : List ℤ → Op} {z : ℤ} (r₀ : Runs M₀ S t₀ H c x h' d)
    (r₁ : Run M p o S 1 h' d [] [⟨o [], z, t⟩]) : ∃ F : Finset ℕ, F.card ≤ 3 * t₀ + 3 * t + 1 ∧ ∀ (G g' : Heap) (S' t' : ℕ) (d₂ : Word)
      (e : Event), Agree F H G → Runs M₀ S' t' G c x g' d₂ → Run M p o S' 1 g' d₂ [] [e] → e.out = z := by
  obtain ⟨t, h₂, v, d', z, es', r₁, out, e, -⟩ := r₁
  cases e
  obtain ⟨F₀, ps₀, c₀, rfl, l₀⟩ := run_local r₀
  obtain ⟨F₁, ps₁, c₁, rfl, l₁⟩ := run_local r₁
  obtain ⟨a, rfl, out', -⟩ := at_some out
  refine ⟨F₀ ∪ F₁ ∪ {a}, ?_, fun G g' S' t' d₂ e a0 s₀ s₁ => ?_⟩
  · exact (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans (by omega)) (by simp))
  obtain ⟨rfl, rfl⟩ := l₀ _ _ _ _ _ ⟨a0.1, fun b m => a0.2 b (by simp [m])⟩ s₀
  obtain ⟨t₂, g₂, v', d₂', z', es₂, s₁, outg, e', -⟩ := s₁
  cases e'
  have a1 := a0.append ps₀ (G := F₀ ∪ F₁ ∪ {a}) fun _ hb _ => hb
  obtain ⟨qs, q1, q2, w⟩ := load_same (o []).tree a1.1
  have a2 := a1.append qs (G := F₀ ∪ F₁ ∪ {a}) fun _ hb _ => hb
  rw [← q1, ← q2] at a2
  have a3 := a2.append [(d₂, ((o []).tree.load (H ++ ps₀.toArray)).2)] (G := F₀ ∪ F₁ ∪ {a}) fun _ hb _ => hb
  have a4 : Agree (F₀ ∪ F₁ ∪ {a}) (((o []).tree.load (H ++ ps₀.toArray)).1.push (d₂, ((o []).tree.load (H ++ ps₀.toArray)).2))
      (((o []).tree.load (G ++ ps₀.toArray)).1.push (d₂, ((o []).tree.load (G ++ ps₀.toArray)).2)) := by
    rw [← w, Array.push_eq_append, Array.push_eq_append]; exact a3
  have wx : ptr ((o []).tree.load (H ++ ps₀.toArray)).1.size = ptr ((o []).tree.load (G ++ ps₀.toArray)).1.size := congrArg ptr a2.1
  rw [← wx] at s₁
  obtain ⟨rfl, rfl⟩ := l₁ _ _ _ _ _ ⟨a4.1, fun b m => a4.2 b (by simp [m])⟩ s₁
  have a5 := a4.append ps₁ (G := F₀ ∪ F₁ ∪ {a}) fun _ hb _ => hb
  have := a5.at (w := ptr a) (by simp [Word.adr]) out
  rw [this] at outg; cases outg; rfl

variable {L : ℕ} {tape₀ tape : List ℕ} {init prog i : Tree} {t₀ q S n : ℕ}

/-- The programs answer the single query for the whole array correctly. -/
def OneQuery (L : ℕ) (tape₀ tape : List ℕ) (init prog i : Tree) (t₀ q S : ℕ) (A : List (Option ℤ)) : Prop :=
  ∃ es, Play L tape₀ tape init prog i A (fun _ => .query 0 (A.length - 1)) t₀ S 1 es ∧ Each 0 q es ∧ Correct answer A es

theorem OneQuery.run {A : List (Option ℤ)} (h : OneQuery L tape₀ tape init prog i t₀ q S A) (hn : A.length = n) :
    let h₀ := (prog.load (init.load #[]).1).1
    ∃ h' d z t, Runs ⟨L, tape₀⟩ S t₀ (begin' h₀ i A).1 (init.load #[]).2 (begin' h₀ i A).2 h' d ∧
      Run ⟨L, tape⟩ (prog.load (init.load #[]).1).2 (fun _ => .query 0 (n - 1)) S 1 h' d [] [⟨.query 0 (n - 1), z, t⟩] ∧ t ≤ q ∧ z = lis A := by
  intro h₀
  subst hn
  obtain ⟨es, ⟨-, -, -, h', d, r₀, r₁⟩, time, right⟩ := h
  have len := r₁.length
  obtain ⟨e, rfl⟩ := List.length_eq_one_iff.1 len
  have : e.op = .query 0 (A.length - 1) := by
    obtain ⟨_, _, _, _, _, _, -, -, e', -⟩ := r₁
    cases e'; rfl
  obtain ⟨o, z, t⟩ := e
  subst this
  refine ⟨h', d, z, t, r₀, r₁, time _ List.mem_cons_self, right.1.trans (congrArg _ ?_)⟩
  change lis ((A.take (A.length - 1 + 1)).drop 0) = _
  rw [List.drop_zero, List.take_of_length_le (by omega)]

/-- **The array has to be read**, whatever the programs are. -/
theorem must_read (h : ∀ A : List (Option ℤ), A.length = n → (∀ y, some y ∈ A → |y| ≤ 1) → ∃ S, OneQuery L tape₀ tape init prog i t₀ q S A) :
    n ≤ 3 * t₀ + 3 * q + 2 := by
  by_contra! big
  have len : ∀ y k m, k + m + 1 = n → (single k m y).length = n := fun y k m e => by simp [single]; omega
  have hA : ∀ y : ℤ, |y| ≤ 1 → ∀ k m, k + m + 1 = n → ∃ S, OneQuery L tape₀ tape init prog i t₀ q S (single k m y) := fun y hy k m e =>
    h _ (len y k m e) fun z hz => by
      simp [single] at hz; rcases hz with ⟨-, rfl⟩ | rfl | ⟨-, rfl⟩ <;> simp [hy]
  -- the run for the array of zeros, and what it reads
  obtain ⟨S, h₀⟩ := hA 0 (by simp) 0 (n - 1) (by omega)
  obtain ⟨h', d, z, t, r₀, r₁, ht, hz⟩ := h₀.run (len _ _ _ (by omega))
  rw [lis_single_zero] at hz
  obtain ⟨F, cF, same⟩ := one_local r₀ r₁
  -- a cell that was not read, not the first one
  obtain ⟨b, hb, no⟩ : ∃ b ∈ (Finset.Icc 1 (n - 1)).image ((prog.load (init.load #[]).1).1.size + ·), b ∉ F := by
    refine Finset.exists_mem_notMem_of_card_lt_card ?_
    rw [Finset.card_image_of_injective _ (add_right_injective _), Nat.card_Icc]; omega
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hb
  obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.1 hk
  -- the run for the array with a 1 there
  obtain ⟨S', h₁⟩ := hA 1 (by simp) k (n - 1 - k) (by omega)
  obtain ⟨g', d₂, z', t', s₀, s₁, -, hz'⟩ := h₁.run (len _ _ _ (by omega))
  have two := two_le_lis_single hk1 (n - 1 - k)
  have zeros : single 0 (n - 1) 0 = single k (n - 1 - k) 0 := by
    have : ∀ k m, single k m 0 = List.replicate (k + (m + 1)) (some 0) := fun k m => by
      rw [List.replicate_add]; rfl
    rw [this, this]; congr 1; omega
  rw [zeros] at same
  obtain ⟨a, w⟩ := begin_cell (prog.load (init.load #[]).1).1 i k (n - 1 - k) no
  rw [← w] at s₀
  have : z' = z := same _ _ _ _ _ _ a s₀ s₁
  rw [this, hz] at hz'
  norm_num at hz'; omega

/-- **A statement that promises too much is false**: preprocessing and a query in a power of the logarithm, with `S` chosen after the input. -/
theorem no_free_preprocessing : ¬ ∃ (init prog : Tree) (C : ℕ), ∀ (n : ℕ) (A : List (Option ℤ)), A.length = n → 1 ≤ n → (∀ y, some y ∈ A → |y| ≤ 1) →
    ∃ S, OneQuery (C * bits n 1) [] [] init prog (.num 1) (C * bits n 1 ^ C) (C * bits n 1 ^ C) S A := by
  rintro ⟨init, prog, C, h⟩
  -- a number `n` that is larger than all that can be read
  obtain ⟨m, hm, big⟩ : ∃ m : ℕ, 3 ≤ m ∧ (24 * C + 9) * m ^ C < 2 ^ m := by
    have lim := tendsto_pow_const_div_const_pow_of_one_lt C (show (1 : ℝ) < 2 by norm_num)
    have ev := (lim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (24 * C + 9) by positivity))).and (Filter.eventually_ge_atTop 3)
    obtain ⟨m, h1, h2⟩ := ev.exists
    refine ⟨m, h2, ?_⟩
    rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h1
    have : (((24 * C + 9) * m ^ C : ℕ) : ℝ) < ((2 ^ m : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ m by omega)
  have p0 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hb : bits (2 ^ m) 1 ≤ m + 2 := by
    have : Nat.log2 (2 ^ m + 1 + 1) < m + 2 := (Nat.log2_lt (by omega)).2 (by rw [pow_add]; omega)
    unfold bits; omega
  have hb' : bits (2 ^ m) 1 ^ C ≤ (m + 2) ^ C := Nat.pow_le_pow_left hb C
  have := must_read fun A hA hy => h _ A hA p0 hy
  have q : (m + 2) ^ C ≥ 1 := Nat.one_le_pow _ _ (by omega)
  have : 2 ^ m ≤ 6 * (C * (m + 2) ^ C) + 2 := by have := Nat.mul_le_mul_left C hb'; omega
  have : 4 * 2 ^ m ≤ 24 * C * (m + 2) ^ C + 8 * (m + 2) ^ C := by
    calc _ ≤ 4 * (6 * (C * (m + 2) ^ C) + 2) := Nat.mul_le_mul_left _ this
      _ = 24 * C * (m + 2) ^ C + 8 * 1 := by ring
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ q) _
  have e : 2 ^ (m + 2) = 4 * 2 ^ m := by rw [pow_add]; ring
  rw [e, Nat.add_mul] at big
  omega

end RangeLIS.Final
