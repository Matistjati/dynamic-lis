import RangeLIS.PaperText.ASwitchRepair

set_option linter.style.longLine false
set_option linter.unusedVariables false

/-!
# Section 2 of paper 1, "Switch trees": the steps of the procedures

`arg_cost` to `repair_cost`, from the depth of the tree.
-/

namespace RangeLIS.PaperText.Switch

open Steps

variable {m N : ℕ} {J : ℕ → ℕ} {σ σ' : ℕ → ℕ → ℤ} {ω ω' : ℕ → ℤ} {ev ev' : ℕ → ℕ → Steps ℤ} {τ τ' : ℕ} {st : Bool}

/-! ### Steps -/

theorem arg_cost (st : Bool) : ∀ (t : SwT) (a b j : ℕ), (arg st t a b j).cost ≤ t.depth + 1
  | .leaf, _, _, _ => by simp [arg, SwT.depth]
  | .node s s' l r, a, b, j => by
    have h1 := arg_cost st l a ((a + b) / 2) j
    have h2 := arg_cost st r ((a + b) / 2 + 1) b j
    simp only [arg, cost_bind, cost_tick, cost_ite, SwT.depth]
    split_ifs <;> omega

theorem ask_cost (D : Data m N J σ ω ev τ) (st : Bool) {t : SwT} {a b j : ℕ} (h : t.Good J N σ ω a b) (hb : b < m) (hj : J a ≤ j) (hN : j < N) :
    (ask ev st t a b j).cost ≤ t.depth + 2 + τ := by
  have g := (arg_win D st t a b j h hb hj hN).best
  have h1 := (D.value _ j (by have := g.1.1.2; omega) g.1.2 hN).2
  have h2 := arg_cost st t a b j
  simp only [ask, cost_bind, cost_tick, cost_pure]; omega

/-- The steps for one node whose halves have depth at most `h`. -/
def Lk (N τ h : ℕ) : ℕ := 2 * ((Nat.log 2 N + 1) * (2 * h + 2 * τ + 6) + 1) + 1

theorem link_cost (D : Data m N J σ ω ev τ) {l r : SwT} {a b h : ℕ} (hl : l.Good J N σ ω a ((a + b) / 2))
    (hr : r.Good J N σ ω ((a + b) / 2 + 1) b) (hab : a < b) (hb : b < m) (dl : l.depth ≤ h) (dr : r.depth ≤ h) :
    (link J N ev l r a b).cost ≤ Lk N τ h := by
  have key : ∀ st, (TreeAlg.searchS (ahead ev st l r a b) (J ((a + b) / 2 + 1)) N).cost ≤ (Nat.log 2 N + 1) * (2 * h + 2 * τ + 6) + 1 := fun st =>
    (TreeAlg.searchS_spec _ _ N (2 * h + 2 * τ + 5) N (fun j hj hN => by
      have h1 := ask_cost D st hl (by omega) ((D.mono _ _ (by omega) (by omega)).trans hj) hN
      have h2 := ask_cost D st hr hb hj hN
      simp only [ahead, cost_bind, cost_tick, cost_pure]; omega) (by omega)).2
  have h1 := key false
  have h2 := key true
  simp only [link, cost_bind, cost_tick, cost_pure]
  unfold Lk; omega

theorem Lk_mono {h h' : ℕ} (hh : h ≤ h') : Lk N τ h ≤ Lk N τ h' := by unfold Lk; gcongr

/-- "So the tree is built from the leaves upwards in the stated time": one node for every row but one. The tree is balanced. -/
theorem build_cost (D : Data m N J σ ω ev τ) {H : ℕ} : ∀ (h a b : ℕ), b - a < 2 ^ h → h ≤ H → a ≤ b → b < m →
    (build J N ev a b).cost ≤ (b - a) * (Lk N τ H + 2) + 1 ∧ (build J N ev a b).val.depth ≤ h := by
  intro h
  induction h with
  | zero =>
    intro a b h1 _ h2 _
    rw [pow_zero] at h1
    rw [build]
    simp only [show ¬ a < b by omega, ↓reduceIte, cost_bind, cost_tick, cost_pure, val_bind, val_pure, SwT.depth]
    omega
  | succ h ih =>
    intro a b h1 hH h2 h3
    rw [pow_succ] at h1
    rw [build]
    by_cases hab : a < b
    · obtain ⟨a1, a2⟩ := ih a ((a + b) / 2) (by omega) (by omega) (by omega) (by omega)
      obtain ⟨b1, b2⟩ := ih ((a + b) / 2 + 1) b (by omega) (by omega) (by omega) h3
      have h4 := link_cost D (build_good D _ a ((a + b) / 2) le_rfl (by omega) (by omega)) (build_good D _ ((a + b) / 2 + 1) b le_rfl (by omega) h3)
        hab h3 (a2.trans (by omega : h ≤ H)) (b2.trans (by omega : h ≤ H))
      simp only [hab, ↓reduceIte, cost_bind, cost_tick, val_bind]
      constructor
      · obtain ⟨p, hp⟩ : ∃ p, (a + b) / 2 - a = p := ⟨_, rfl⟩
        obtain ⟨q, hq⟩ : ∃ q, b - ((a + b) / 2 + 1) = q := ⟨_, rfl⟩
        rw [hp] at a1
        rw [hq] at b1
        rw [show b - a = p + q + 1 by omega, Nat.add_mul, Nat.add_mul, Nat.one_mul]
        omega
      · exact Nat.succ_le_succ (max_le a2 b2)
    · simp only [hab, ↓reduceIte, cost_bind, cost_tick, cost_pure, val_bind, val_pure, SwT.depth]
      omega

/-- "An interval of rows consists of `O(λ)` nodes": if the interval sticks out at one side, one node at each depth is entered further;
otherwise at most two. `E` bounds the steps at one node. -/
theorem visit_cost (D : Data m N J σ ω ev τ) (st : Bool) (p q j : ℕ) (hN : j < N) {H : ℕ} : ∀ (t : SwT) (a b : ℕ), t.Good J N σ ω a b → b < m →
    a ≤ b → t.depth ≤ H →
    (p ≤ a ∨ b ≤ q → (visit J ev st p q j t a b).cost ≤ (t.depth + 1) * (H + τ + 4)) ∧
      (visit J ev st p q j t a b).cost ≤ 2 * ((t.depth + 1) * (H + τ + 4)) := by
  intro t
  -- the three cases in which nothing below is entered
  have stop : ∀ (t : SwT) (a b : ℕ), t.Good J N σ ω a b → b < m → t.depth ≤ H → (b < p ∨ q < a) ∨ (p ≤ a ∧ b ≤ q) →
      (visit J ev st p q j t a b).cost ≤ H + τ + 3 := fun t a b h hb hd hc => by
    unfold visit
    by_cases h1 : b < p ∨ q < a
    · simp only [h1, ite_true, cost_bind, cost_tick, cost_pure]; omega
    · have h2 := hc.resolve_left h1
      simp only [h1, h2, ite_true, ite_false, cost_bind, cost_tick, cost_ite, cost_pure, and_self]
      split_ifs with h3
      · have := ask_cost D st h hb h3 hN; omega
      · omega
  induction t with
  | leaf =>
    intro a b h hb hab hd
    obtain rfl : a = b := h
    have := stop .leaf a a rfl hb hd (by omega)
    simp only [SwT.depth, Nat.zero_add, Nat.one_mul]
    exact ⟨fun _ => by omega, by omega⟩
  | node s s' l r ihl ihr =>
    intro a b h hb hab hd
    have hG := h
    obtain ⟨hab', -, -, hl, hr⟩ := h
    simp only [SwT.depth] at hd ⊢
    set E := H + τ + 4 with hE
    set d := max l.depth r.depth
    obtain ⟨l1, l2⟩ := ihl a ((a + b) / 2) hl (by omega) (by omega) (by omega)
    obtain ⟨r1, r2⟩ := ihr ((a + b) / 2 + 1) b hr hb (by omega) (by omega)
    have ml : (l.depth + 1) * E ≤ (d + 1) * E := Nat.mul_le_mul_right _ (by omega)
    have mr : (r.depth + 1) * E ≤ (d + 1) * E := Nat.mul_le_mul_right _ (by omega)
    have e : (d + 1 + 1) * E = (d + 1) * E + E := by ring
    by_cases hc : (b < p ∨ q < a) ∨ (p ≤ a ∧ b ≤ q)
    · have := stop _ a b hG hb hd hc
      rw [e]
      exact ⟨fun _ => by omega, by omega⟩
    · have hv : (visit J ev st p q j (.node s s' l r) a b).cost =
          1 + ((visit J ev st p q j l a ((a + b) / 2)).cost + (visit J ev st p q j r ((a + b) / 2 + 1) b).cost) := by
        rw [visit]
        simp only [show ¬ (b < p ∨ q < a) from fun h => hc (Or.inl h), show ¬ (p ≤ a ∧ b ≤ q) from fun h => hc (Or.inr h), ite_false,
          cost_bind, cost_tick, cost_pure, Nat.add_zero]
      have out : ∀ (t : SwT) (a b : ℕ), b < p ∨ q < a → (visit J ev st p q j t a b).cost = 1 := fun t a b h1 => by
        unfold visit; simp only [h1, ite_true, cost_bind, cost_tick, cost_pure]
      rw [hv, e]
      set c := (a + b) / 2 with hc'
      have hone : p ≤ a ∨ b ≤ q →
          1 + ((visit J ev st p q j l a c).cost + (visit J ev st p q j r (c + 1) b).cost) ≤ (d + 1) * E + E := by
        rintro (h1 | h1)
        · by_cases h2 : q ≤ c
          · have := l1 (Or.inl h1); rw [out r (c + 1) b (by omega)]; omega
          · have := stop l a c hl (by omega) (by omega) (by omega); have := r1 (Or.inl (by omega)); omega
        · by_cases h2 : c < p
          · have := r1 (Or.inr h1); rw [out l a c (by omega)]; omega
          · have := stop r (c + 1) b hr hb (by omega) (by omega); have := l1 (Or.inr (by omega)); omega
      refine ⟨hone, ?_⟩
      by_cases h1 : p ≤ a ∨ b ≤ q
      · have := hone h1; omega
      · by_cases h2 : q ≤ c
        · rw [out r (c + 1) b (by omega)]; omega
        · by_cases h3 : c < p
          · rw [out l a c (by omega)]; omega
          · have := l1 (Or.inr (by omega)); have := r1 (Or.inl (by omega)); omega

/-- "For every seam there is at most one node at each depth that contains both rows": every seam is handed to at most one half, and a
node is made anew only if a seam is handed to it. The depth stays the same. -/
theorem repair_cost (D : Data m N J σ ω ev τ) (D' : Data m N J σ' ω' ev' τ') {H : ℕ} : ∀ (t : SwT) (a b : ℕ) (S : List ℕ), t.Good J N σ ω a b →
    b < m → (∀ i, a ≤ i → i < b → Seam J N σ σ' ω ω' i → i ∈ S) → t.depth ≤ H →
    (repair J N ev' t a b S).cost ≤ S.length * t.depth * (Lk N τ' H + 6) + 1 ∧ (repair J N ev' t a b S).val.depth = t.depth
  | .leaf, _, _, _, _, _, _, _ => by simp [repair, SwT.depth]
  | .node s s' l r, a, b, S, h, hb, hs, hd => by
    simp only [SwT.depth] at hd
    simp only [repair, val_bind, val_ite, val_pure, cost_bind, cost_tick, cost_ite, cost_pure]
    split_ifs with hS
    · exact ⟨by omega, rfl⟩
    · obtain ⟨hab, -, -, hl, hr⟩ := h
      set S₁ := S.filter fun i => decide (i < (a + b) / 2) with hS₁
      set S₂ := S.filter fun i => decide ((a + b) / 2 < i) with hS₂
      have hs₁ : ∀ i, a ≤ i → i < (a + b) / 2 → Seam J N σ σ' ω ω' i → i ∈ S₁ := fun i h1 h2 h3 =>
        List.mem_filter.2 ⟨hs i h1 (by omega) h3, by simpa using h2⟩
      have hs₂ : ∀ i, (a + b) / 2 + 1 ≤ i → i < b → Seam J N σ σ' ω ω' i → i ∈ S₂ := fun i h1 h2 h3 =>
        List.mem_filter.2 ⟨hs i (by omega) h2 h3, by simp only [decide_eq_true_eq]; omega⟩
      obtain ⟨a1, a2⟩  := repair_cost D D' (H := H) l a ((a + b) / 2) S₁ hl (by omega) hs₁ (by omega)
      obtain ⟨b1, b2⟩  := repair_cost D D' (H := H) r ((a + b) / 2 + 1) b S₂ hr hb hs₂ (by omega)
      have h4 := link_cost D' (repair_good D D' l _ _ S₁ hl (by omega) hs₁) (repair_good D D' r _ _ S₂ hr hb hs₂) hab hb
        (a2.le.trans (by omega : l.depth ≤ H)) (b2.le.trans (by omega : r.depth ≤ H))
      have hlen : S₁.length + S₂.length ≤ S.length := by
        have h1 := List.length_eq_length_filter_add (l := S) fun i => decide (i < (a + b) / 2)
        rw [← hS₁] at h1
        have h2 : S₂.length ≤ (S.filter fun i => !decide (i < (a + b) / 2)).length := by
          rw [hS₂, ← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
          exact List.countP_mono_left fun i _ hi => by simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at *; omega
        omega
      have hn : 1 ≤ S.length := by
        rcases S with _ | ⟨x, S⟩
        · exact absurd rfl hS
        · simp
      refine ⟨?_, congrArg (· + 1) (congrArg₂ max a2 b2)⟩
      simp only [filterL, SwT.depth, ← hS₁, ← hS₂]
      set d := max l.depth r.depth
      set X := Lk N τ' H + 6 with hX
      have g1 : S₁.length * l.depth * X ≤ S₁.length * d * X := by gcongr; omega
      have g2 : S₂.length * r.depth * X ≤ S₂.length * d * X := by gcongr; omega
      have g3 : S₁.length * d * X + S₂.length * d * X ≤ S.length * d * X := by
        have : (S₁.length + S₂.length) * d * X ≤ S.length * d * X := by gcongr
        calc _ = (S₁.length + S₂.length) * d * X := by ring
          _ ≤ _ := this
      have g4 : S.length * (d + 1) * X = S.length * d * X + S.length * X := by ring
      have g5 : S.length * X = S.length * Lk N τ' H + 6 * S.length := by rw [hX]; ring
      have g6 : 1 * Lk N τ' H ≤ S.length * Lk N τ' H := Nat.mul_le_mul_right _ hn
      rw [g4, g5]
      rw [one_mul] at g6
      omega

end RangeLIS.PaperText.Switch
