module

public import RangeLIS.CubeBlock.SelProg

/-!
# The shared selector: value and steps in one statement, and the programs on tables

`Does m c Q`: the value of `m` satisfies `Q`, and `m` takes at most `c` steps. The rules follow the program text, so value and steps are
proved in one pass.

A **test** `W i t` (source `i`, column `t`) that stays true for later columns is described by a table `F`: `F i ≤ t ↔ W i t`. Here, without any
geometry: `sweep_does` (many sources at once, from the list of columns where a test can begin), `anew_does` (source by source),
`patch_does` (the tests changed only in the columns `c₁ … c₂`).
-/

@[expose] public section

set_option autoImplicit false
-- `step` leaves the cost of the rest open as a second goal, which is found by unification
set_option linter.style.multiGoal false

namespace DynLIS.CubeBlock.K5

open WaveLIS CubeOuter RangeLIS RangeLIS.Steps K3

variable {μ α β : Type}

/-! ### Value and steps -/

def Does (m : Run α) (c : ℕ) (Q : α → Prop) : Prop := Q m.val ∧ m.cost ≤ c

namespace Does

variable {m : Run α} {f : α → Run β} {c d : ℕ} {Q Q' : α → Prop} {R : β → Prop}

theorem le (h : Does m c Q) (hc : c ≤ d) : Does m d Q := ⟨h.1, h.2.trans hc⟩

theorem imp (h : Does m c Q) (hQ : ∀ a, Q a → Q' a) : Does m c Q' := ⟨hQ _ h.1, h.2⟩

theorem bind (h : Does m c Q) (h' : ∀ a, Q a → Does (f a) d R) : Does (m >>= f) (c + d) R :=
  ⟨(h' _ h.1).1, Nat.add_le_add h.2 (h' _ h.1).2⟩

theorem ret {a : α} (h : Q a) : Does (pure a) 0 Q := ⟨h, le_rfl⟩

theorem tick {f : Unit → Run β} (h : Does (f ()) d R) : Does (Steps.tick >>= f) (1 + d) R := ⟨h.1, Nat.add_le_add_left h.2 1⟩

/-- The last line of a program: a reading and a free operation. -/
theorem out {g : α → β} (h : Does m c fun a => R (g a)) : Does (m >>= fun a => pure (g a)) c R := ⟨h.1, h.2⟩

theorem ite {p : Prop} [Decidable p] {m m' : Run α} (h : p → Does m c Q) (h' : ¬ p → Does m' d Q) : Does (if p then m else m') (max c d) Q := by
  split_ifs with hp
  · exact (h hp).le (le_max_left _ _)
  · exact (h' hp).le (le_max_right _ _)

theorem yes {p : Prop} [Decidable p] {m : p → Run α} {m' : ¬ p → Run α} (hp : p) (h : Does (m hp) c Q) :
    Does (if hp : p then m hp else m' hp) c Q := by
  rw [dite_eq_left_of_eq_true (eq_true hp)]; exact h

theorem no {p : Prop} [Decidable p] {m : p → Run α} {m' : ¬ p → Run α} (hp : ¬ p) (h : Does (m' hp) c Q) :
    Does (if hp : p then m hp else m' hp) c Q := by
  rw [dite_eq_right_of_eq_false (eq_false hp)]; exact h

/-- `step h with x hx`: the first line of the program does `h`; go on with its value `x`. The cost of the rest stays open. -/
macro "step " h:term " with " p:(ppSpace colGt rintroPat)+ : tactic => `(tactic| (apply Does.bind $h; rintro $p*))

theorem filter (p : α → Bool) (l : List α) : Does (filterL p l) (l.length + 1) (· = l.filter p) := ⟨rfl, le_rfl⟩

theorem map (g : α → β) (l : List α) : Does (mapL g l) (l.length + 1) (· = l.map g) := ⟨rfl, le_rfl⟩

end Does

/-! ### Searches and tables -/

theorem first_does {p : ℤ → Run Bool} {lo hi : ℤ} {κ N : ℕ} {G : ℤ → Prop} (hN : hi - lo ≤ N) (hl : lo ≤ hi + 1)
    (h : ∀ i, lo ≤ i → i ≤ hi → Does (p i) κ fun b => b = true ↔ G i) (up : ∀ i j, lo ≤ i → i ≤ j → j ≤ hi → G i → G j) :
    Does (first lo hi p) (lg N * (κ + 1) + 1) fun r => lo ≤ r ∧ r ≤ hi + 1 ∧ ∀ i, lo ≤ i → i ≤ hi → (r ≤ i ↔ G i) := by
  have hu : Up lo hi p := fun i j a b c hi => (h j (by omega) c).1.2 (up i j a b c ((h i a (by omega)).1.1 hi))
  obtain ⟨a, b⟩ := first_range p hl
  exact ⟨⟨a, b, fun i h1 h2 => (first_iff hu h1 h2).symm.trans (h i h1 h2).1⟩, first_cost_le hN fun i h1 h2 => (h i h1 h2).2⟩

theorem last_does {p : ℤ → Run Bool} {lo hi : ℤ} {κ N : ℕ} {G : ℤ → Prop} (hN : hi - lo ≤ N) (hl : lo ≤ hi + 1)
    (h : ∀ i, lo ≤ i → i ≤ hi → Does (p i) κ fun b => b = true ↔ G i) (down : ∀ i j, lo ≤ i → i ≤ j → j ≤ hi → G j → G i) :
    Does (last lo hi p) (lg N * (κ + 1) + 1) fun r => lo ≤ r + 1 ∧ r ≤ hi ∧ ∀ i, lo ≤ i → i ≤ hi → (i ≤ r ↔ G i) := by
  have hu : Down lo hi p := fun i j a b c hj => (h i a (by omega)).1.2 (down i j a b c ((h j (by omega) c).1.1 hj))
  obtain ⟨a, b⟩ := last_range p hl
  exact ⟨⟨by omega, b, fun i h1 h2 => (last_iff hu h1 h2).symm.trans (h i h1 h2).1⟩, last_cost_le hN fun i h1 h2 => (h i h1 h2).2⟩

variable {M : MapOps μ} {invM : ℕ → μ → (ℤ → ℤ) → Prop} {PM : Price}

theorem const_does (hM : MapGood M invM PM) (n : ℕ) (v : ℤ) : Does (M.const n v) (PM.unit n 0) fun θ => invM n θ fun _ => v := (hM n).1 v

/-- The table after one change. -/
def put (F : ℤ → ℤ) (lo hi v : ℤ) : ℤ → ℤ := fun i => if lo ≤ i ∧ i ≤ hi then v else F i

theorem put_in {F : ℤ → ℤ} {lo hi v i : ℤ} (h1 : lo ≤ i) (h2 : i ≤ hi) : put F lo hi v i = v := by simp [put, h1, h2]

theorem put_out {F : ℤ → ℤ} {lo hi v i : ℤ} (h : i < lo ∨ hi < i) : put F lo hi v i = F i := by
  simp only [put, ite_eq_right_iff]; omega

theorem set_does (hM : MapGood M invM PM) {n : ℕ} {θ : μ} {F : ℤ → ℤ} (h : invM n θ F) {lo hi : ℤ} (v : ℤ) (h1 : Fit n lo) (h2 : Fit n hi) :
    Does (M.set θ lo hi v) (PM.unit n 0) fun θ' => invM n θ' (put F lo hi v) := ((hM n).2 θ F h).1 lo hi v h1 h2

theorem get_does (hM : MapGood M invM PM) {n : ℕ} {θ : μ} {F : ℤ → ℤ} (h : invM n θ F) {i : ℤ} (h1 : Fit n i) :
    Does (M.get θ i) (PM.unit n 0) (· = F i) := ((hM n).2 θ F h).2 i h1

/-- `q` decides the tests `W` of the sources `i₁ … i₂` and the columns `c₁ … c₂`. -/
def Decides (q : ℤ → ℤ → Run Bool) (W : ℤ → ℤ → Prop) (κ : ℕ) (i₁ i₂ c₁ c₂ : ℤ) : Prop :=
  ∀ i t, i₁ ≤ i → i ≤ i₂ → c₁ ≤ t → t ≤ c₂ → Does (q i t) κ fun b => b = true ↔ W i t

/-- True tests stay true for later columns. -/
def UpCol (W : ℤ → ℤ → Prop) (i₁ i₂ c₁ c₂ : ℤ) : Prop := ∀ i t t', i₁ ≤ i → i ≤ i₂ → c₁ ≤ t → t ≤ t' → t' ≤ c₂ → W i t → W i t'

/-- True tests stay true for later sources. -/
def UpSrc (W : ℤ → ℤ → Prop) (i₁ i₂ c₁ c₂ : ℤ) : Prop := ∀ i i' t, i₁ ≤ i → i ≤ i' → i' ≤ i₂ → c₁ ≤ t → t ≤ c₂ → W i t → W i' t

/-- `F` describes the tests. -/
def Tells (F : ℤ → ℤ) (W : ℤ → ℤ → Prop) (i₁ i₂ c₁ c₂ : ℤ) : Prop := ∀ i t, i₁ ≤ i → i ≤ i₂ → c₁ ≤ t → t ≤ c₂ → (F i ≤ t ↔ W i t)

/-- A search, one change of a table, and a step. -/
def turn (PM : Price) (n κ : ℕ) : ℕ := lg n * (κ + 1) + PM.unit n 0 + 2

/-- A test can begin only in the columns `E`. -/
theorem begins {W : ℤ → Prop} {E : List ℤ} {c₁ c₂ : ℤ} (h1 : c₁ ∈ E) (h : ∀ t, c₁ ≤ t → t < c₂ → t + 1 ∉ E → W (t + 1) → W t) :
    ∀ t, c₁ ≤ t → t ≤ c₂ → W t → ∃ c ∈ E, c ≤ t ∧ W c := by
  intro t ht
  induction t, ht using Int.leInduction with
  | base => exact fun _ hw => ⟨c₁, h1, le_rfl, hw⟩
  | succ t ht ih =>
    intro h2 hw
    by_cases he : t + 1 ∈ E
    · exact ⟨_, he, le_rfl, hw⟩
    · obtain ⟨c, a, b, d⟩ := ih (by omega) (h t ht (by omega) he hw)
      exact ⟨c, a, by omega, d⟩

theorem sweep_does (hM : MapGood M invM PM) {n κ : ℕ} {q : ℤ → ℤ → Run Bool} {W : ℤ → ℤ → Prop} {i₁ i₂ c₁ c₂ : ℤ} (hq : Decides q W κ i₁ i₂ c₁ c₂)
    (hc : UpCol W i₁ i₂ c₁ c₂) (hs : UpSrc W i₁ i₂ c₁ c₂) (h0 : 0 ≤ i₁) (h1n : 1 ≤ n) (hn : i₂ < n) (hcc : c₁ ≤ c₂ + 1) :
    ∀ (E : List ℤ) (cur : ℤ) (θ : μ) (F : ℤ → ℤ), E.Pairwise (· ≤ ·) → (∀ c ∈ E, c₁ ≤ c ∧ c ≤ c₂) → i₁ ≤ cur + 1 → cur ≤ i₂ → invM n θ F →
      (∀ i t, i₁ ≤ i → i ≤ cur → c₁ ≤ t → t ≤ c₂ → W i t → ∃ c ∈ E, c ≤ t ∧ W i c) →
      Does (sweep M q i₁ (c₂ + 1) E cur θ) ((E.length + 1) * turn PM n κ) fun θ' => ∃ F', invM n θ' F' ∧ Tells F' W i₁ cur c₁ c₂ ∧
        (∀ i, i₁ ≤ i → i ≤ cur → c₁ ≤ F' i ∧ F' i ≤ c₂ + 1) ∧ ∀ i, i < i₁ ∨ cur < i → F' i = F i := by
  intro E
  induction E with
  | nil =>
    intro cur θ F _ _ hl hr hθ hE
    apply Does.le
    · apply Does.tick
      refine (set_does hM hθ (lo := i₁) (hi := cur) (c₂ + 1) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩).imp fun θ' h => ⟨_, h, ?_, ?_, ?_⟩
      · intro i t a b c d
        rw [put_in a b]
        exact ⟨fun h => by omega, fun h => by obtain ⟨c, hc, _⟩ := hE i t a b c d h; simp at hc⟩
      · intro i a b; rw [put_in a b]; omega
      · intro i h; exact put_out h
    · simp only [turn, List.length_nil]; omega
  | cons c E ih =>
    intro cur θ F hp hE hl hr hθ hW
    obtain ⟨hp1, hp2⟩ := List.pairwise_cons.1 hp
    obtain ⟨c1, c2⟩ := hE c (by simp)
    apply Does.le
    · have hf := first_does (N := n) (G := fun i => W i c) (by omega) hl (fun i a b => hq i c a (by omega) c1 c2)
        fun i j a b d => hs i j c a b (by omega) c1 c2
      apply Does.tick
      step hf with i ⟨a, b, hi⟩
      step set_does hM hθ (lo := i) (hi := cur) c ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ with θ' h
      refine (ih (i - 1) θ' _ hp2 (fun c hc => hE c (by simp [hc])) (by omega) (by omega) h ?_).imp
        fun θ'' ⟨F', h1, h2, h3, h4⟩ => ⟨F', h1, ?_, ?_, ?_⟩
      · intro j t j1 j2 t1 t2 hw
        obtain ⟨c', hc', h5, h6⟩ := hW j t j1 (by omega) t1 t2 hw
        rcases List.mem_cons.1 hc' with rfl | hc'
        · have := (hi j j1 (by omega)).2 h6; omega
        · exact ⟨c', hc', h5, h6⟩
      · intro j t j1 j2 t1 t2
        by_cases hj : j < i
        · exact h2 j t j1 (by omega) t1 t2
        · have hj' : i ≤ j := by omega
          rw [h4 j (by omega), put_in hj' j2]
          refine ⟨fun h => hc j c t j1 (by omega) c1 h t2 ((hi j j1 j2).1 hj'), fun h => ?_⟩
          obtain ⟨c', hc', h5, h6⟩ := hW j t j1 j2 t1 t2 h
          rcases List.mem_cons.1 hc' with rfl | hc'
          · exact h5
          · exact (hp1 c' hc').trans h5
      · intro j j1 j2
        by_cases hj : j < i
        · exact h3 j j1 (by omega)
        · rw [h4 j (by omega), put_in (by omega) j2]; omega
      · intro j hj
        rw [h4 j (by omega), put_out (by omega)]
    · simp only [turn, List.length_cons, Nat.add_mul, Nat.one_mul]; omega

theorem anew_does (hM : MapGood M invM PM) {n κ : ℕ} {q : ℤ → ℤ → Run Bool} {W : ℤ → ℤ → Prop} {i₁ i₂ c₁ c₂ : ℤ} (hq : Decides q W κ i₁ i₂ c₁ c₂)
    (hc : UpCol W i₁ i₂ c₁ c₂) (h0 : 0 ≤ i₁) (h1n : 1 ≤ n) (hn : i₂ < n) (hN : c₂ - c₁ ≤ n) (hcc : c₁ ≤ c₂ + 1) :
    ∀ (k : ℕ) (i : ℤ) (θ : μ) (F : ℤ → ℤ), i₁ ≤ i → i + k ≤ i₂ + 1 → invM n θ F →
      Does (anew M q c₁ c₂ k i θ) ((k + 1) * turn PM n κ) fun θ' => ∃ F', invM n θ' F' ∧ Tells F' W i (i + k - 1) c₁ c₂ ∧
        ∀ j, j < i ∨ i + k ≤ j → F' j = F j := by
  intro k
  induction k with
  | zero =>
    intro i θ F _ _ hθ
    refine Does.le (c := 1 + 0) (Does.tick (Does.ret ⟨F, hθ, fun j t a b => ?_, fun _ _ => rfl⟩)) (by simp only [turn]; omega)
    simp only [Nat.cast_zero] at b; omega
  | succ k ih =>
    intro i θ F h1 h2 hθ
    push_cast at h2
    apply Does.le
    · have hf := first_does (N := n) (G := fun t => W i t) hN hcc (fun t a b => hq i t h1 (by omega) a b)
        fun t t' a b d => hc i t t' h1 (by omega) a b d
      apply Does.tick
      step hf with t ⟨a, b, ht⟩
      step set_does hM hθ (lo := i) (hi := i) t ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ with θ' h
      refine (ih (i + 1) θ' _ (by omega) (by omega) h).imp fun θ'' ⟨F', h1, h2, h3⟩ => ⟨F', h1, ?_, ?_⟩
      · intro j t' j1 j2 t1 t2
        push_cast at j2
        rcases eq_or_lt_of_le j1 with rfl | j1
        · rw [h3 _ (by omega), put_in le_rfl le_rfl]; exact ht t' t1 t2
        · exact h2 j t' (by omega) (by omega) t1 t2
      · intro j hj
        push_cast at hj
        rw [h3 j (by omega), put_out (by omega)]
    · simp only [turn, Nat.add_mul, Nat.one_mul]; omega

/-- The tests `W'` became `W`, with changes only in the columns `c₁ … c₂`, where a test can begin only at the columns `E`. -/
theorem patch_does (hM : MapGood M invM PM) {n κ : ℕ} {q : ℤ → ℤ → Run Bool} {W W' : ℤ → ℤ → Prop} {I J : ℤ × ℤ} {c₁ c₂ : ℤ} {E : List ℤ}
    (hq : Decides q W κ I.1 I.2 J.1 J.2) (hc : UpCol W I.1 I.2 J.1 J.2) (hs : UpSrc W I.1 I.2 J.1 J.2) (h0 : 0 ≤ I.1) (hI : I.1 ≤ I.2) (hn : I.2 < n)
    (hc1 : J.1 ≤ c₁) (hc2 : c₂ ≤ J.2) (hcc : c₁ ≤ c₂) (hW : ∀ i t, I.1 ≤ i → i ≤ I.2 → J.1 ≤ t → t ≤ J.2 → t < c₁ ∨ c₂ < t → (W i t ↔ W' i t))
    (hE : E.Pairwise (· ≤ ·)) (hE1 : c₁ ∈ E) (hE2 : ∀ c ∈ E, c₁ ≤ c ∧ c ≤ c₂)
    (hE3 : ∀ i t, I.1 ≤ i → i ≤ I.2 → c₁ ≤ t → t < c₂ → t + 1 ∉ E → W i (t + 1) → W i t)
    {θ : μ} {F : ℤ → ℤ} (hθ : invM n θ F) (hF : Tells F W' I.1 I.2 J.1 J.2) :
    Does (patch M q E c₁ c₂ I J θ) ((E.length + 3) * turn PM n κ) fun θ' => ∃ F', invM n θ' F' ∧ Tells F' W I.1 I.2 J.1 J.2 := by
  have hu : Does (if c₂ < J.2 then first I.1 I.2 (fun i => q i (c₂ + 1)) else pure I.1) (turn PM n κ) fun u => I.1 ≤ u ∧ u ≤ I.2 + 1 ∧
      ∀ i, I.1 ≤ i → i ≤ I.2 → ((c₂ < J.2 → W i (c₂ + 1)) ↔ u ≤ i) := by
    refine (Does.ite (c := lg n * (κ + 1) + 1) (fun h => ?_) fun h =>
      Does.ret ⟨le_rfl, by omega, fun i a b => ⟨fun _ => a, fun _ h' => absurd h' h⟩⟩).le (d := turn PM n κ) ?_
    · exact (first_does (N := n) (G := fun i => W i (c₂ + 1)) (by omega) (by omega) (fun i a b => hq i _ a b (by omega) (by omega))
        fun i j a b d => hs i j _ a b d (by omega) (by omega)).imp fun u ⟨a, b, hu⟩ => ⟨a, b, fun i i1 i2 => by rw [hu i i1 i2]; simp [h]⟩
    · simp only [turn]; omega
  have hv : Does (if J.1 < c₁ then first I.1 I.2 (fun i => q i (c₁ - 1)) else pure (I.2 + 1)) (turn PM n κ) fun v => I.1 ≤ v ∧ v ≤ I.2 + 1 ∧
      ∀ i, I.1 ≤ i → i ≤ I.2 → ((J.1 < c₁ ∧ W i (c₁ - 1)) ↔ v ≤ i) := by
    refine (Does.ite (c := lg n * (κ + 1) + 1) (fun h => ?_) fun h =>
      Does.ret ⟨by omega, le_rfl, fun i a b => ⟨fun h' => absurd h'.1 h, fun _ => by omega⟩⟩).le (d := turn PM n κ) ?_
    · exact (first_does (N := n) (G := fun i => W i (c₁ - 1)) (by omega) (by omega) (fun i a b => hq i _ a b (by omega) (by omega))
        fun i j a b d => hs i j _ a b d (by omega) (by omega)).imp fun u ⟨a, b, hu⟩ => ⟨a, b, fun i i1 i2 => by rw [hu i i1 i2]; simp [h]⟩
    · simp only [turn]; omega
  apply Does.le
  · step hu with u ⟨u1, u2, hu⟩
    step hv with v ⟨v1, v2, hv⟩
    have huv : u ≤ v := by
      by_contra h
      have h1 := (hv v v1 (by omega)).2 le_rfl
      exact h ((hu v v1 (by omega)).1 fun h2 => hc v _ _ v1 (by omega) (by omega) (by omega) (by omega) h1.2)
    refine (sweep_does hM (n := n) (κ := κ) (q := q) (W := W) (i₁ := u) (i₂ := v - 1) (c₁ := c₁) (c₂ := c₂)
      (fun i t a b c d => hq i t (by omega) (by omega) (by omega) (by omega))
      (fun i t t' a b c d e => hc i t t' (by omega) (by omega) (by omega) d (by omega))
      (fun i i' t a b c d e => hs i i' t (by omega) b (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega)
      E (v - 1) θ F hE hE2 (by omega) le_rfl hθ
      fun i t a b c d => begins hE1 (fun t t1 t2 => hE3 i t (by omega) (by omega) t1 t2) t c d).imp fun θ' ⟨F', h1, h2, h3, h4⟩ => ⟨F', h1, ?_⟩
    intro i t i1 i2 t1 t2
    have old := hF i t i1 i2 t1 t2
    by_cases ht : t < c₁ ∨ c₂ < t
    · by_cases hi : u ≤ i ∧ i ≤ v - 1
      · obtain ⟨h5, h6⟩ := h3 i hi.1 hi.2
        rcases ht with ht | ht
        · refine ⟨fun h => by omega, fun h => ?_⟩
          have := (hv i i1 i2).1 ⟨by omega, hc i t _ i1 i2 t1 (by omega) (by omega) h⟩; omega
        · exact ⟨fun _ => hc i (c₂ + 1) t i1 i2 (by omega) (by omega) t2 ((hu i i1 i2).2 hi.1 (by omega)), fun _ => by omega⟩
      · rw [h4 i (by omega), old, hW i t i1 i2 t1 t2 ht]
    · by_cases hi : u ≤ i ∧ i ≤ v - 1
      · exact h2 i t hi.1 hi.2 (by omega) (by omega)
      · rw [h4 i (by omega)]
        rcases (by omega : i < u ∨ v ≤ i) with h | h
        · have h5 : ¬ (c₂ < J.2 → W i (c₂ + 1)) := fun h' => by have := (hu i i1 i2).1 h'; omega
          push Not at h5
          have h6 := (not_congr ((hF i (c₂ + 1) i1 i2 (by omega) (by omega)).trans (hW i _ i1 i2 (by omega) (by omega) (by omega)).symm)).2 h5.2
          exact ⟨fun h => by omega, fun h => absurd (hc i t _ i1 i2 t1 (by omega) (by omega) h) h5.2⟩
        · obtain ⟨h5, h6⟩ := (hv i i1 i2).2 h
          have h7 := (hF i (c₁ - 1) i1 i2 (by omega) (by omega)).2 ((hW i _ i1 i2 (by omega) (by omega) (by omega)).1 h6)
          exact ⟨fun _ => hc i _ t i1 i2 (by omega) (by omega) t2 h6, fun _ => by omega⟩
  · simp only [Nat.add_mul]; omega

end DynLIS.CubeBlock.K5
