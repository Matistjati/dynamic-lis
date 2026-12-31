import RangeLIS.PaperText.DSelPoint

/-!
# Section "Selecting the best row": reading the selector, and the number of the nodes
-/

namespace RangeLIS.PaperText

open Legs

variable {M Y r : ℕ} {p : Fin r → Pair} {P : Finset Pair} {ν s₁ m s₂ : ℕ} {Γ : ℕ → Staircase M Y}

/-- "Both are intervals": `I_κ`.  (For `J_κ` see `InJ.convex`.) -/
theorem selector_sources (hp : Pivots M Y p) {G : Staircase M Y} {i i' i'' : Fin r} (h : i ≤ i') (h' : i' ≤ i'')
    (h1 : InI p G s₁ s₂ i) (h2 : InI p G s₁ s₂ i'') : InI p G s₁ s₂ i' := by
  intro s a b
  have e1 := (h1 s a b).1; have e2 := (h2 s a b).2
  constructor
  · rcases h.lt_or_eq with hl | rfl
    · exact (hp.anti i i' hl).1.le.trans e1
    · exact e1
  · rcases h'.lt_or_eq with hl | rfl
    · exact (hp.anti i' i'' hl).2.le.trans e2
    · exact e2

/-- "By Lemma "Winners" `κ''` stays ahead from there on. … A best row in `κ` is found by going down the tree": at a
column `t ∈ J_κ`, if `θ_κ(i) ≤ t`, then the best value of `κ''` is the best value of `κ`, and otherwise that of `κ'`. -/
theorem selector_descend (hP : PointSet M Y P) (h1 : s₁ ≤ m) (h2 : m < s₂) (h3 : s₂ ≤ M + Y) (i : Fin r) {t : ℕ}
    (ht : InJ (Γ (ν - 1)) (Γ ν) s₁ s₂ t) :
    (th p Γ P ν s₁ m s₂ i ≤ t → ∀ s, s₁ ≤ s → s ≤ s₂ → ∃ s', m + 1 ≤ s' ∧ s' ≤ s₂ ∧ val p Γ P ν i t s ≤ val p Γ P ν i t s') ∧
    ((t : ℕ∞) < th p Γ P ν s₁ m s₂ i → ∀ s, s₁ ≤ s → s ≤ s₂ →
      ∃ s', s₁ ≤ s' ∧ s' ≤ m ∧ val p Γ P ν i t s ≤ val p Γ P ν i t s') := by
  have hc := theta_cases (Γ (ν - 1)) (Γ ν) (val p Γ P ν i) s₁ m s₂
  constructor
  · intro hle s a b
    rcases Nat.lt_or_ge m s with hl | hl
    · exact ⟨s, hl, b, le_rfl⟩
    · rcases hc with ⟨e, _⟩ | ⟨t', e, _, ha, _⟩
      · have e' : th p Γ P ν s₁ m s₂ i = ⊤ := e
        rw [e', top_le_iff] at hle
        exact absurd hle (ENat.coe_ne_top t)
      · have e' : th p Γ P ν s₁ m s₂ i = t' := e
        rw [e'] at hle
        exact ahead_col hP i h3 (by exact_mod_cast hle) ht.1 ha s a hl
  · intro hlt s a b
    have hno : ¬ Ahead (val p Γ P ν i t) s₁ m s₂ := by
      intro ha
      rcases hc with ⟨_, no⟩ | ⟨t', e, _, _, hmin⟩
      · exact no t ht ha
      · have e' : th p Γ P ν s₁ m s₂ i = t' := e
        rw [e'] at hlt
        have h4 : t < t' := by exact_mod_cast hlt
        have := hmin t ht ha; omega
    unfold Ahead at hno
    push Not at hno
    obtain ⟨s', a', b', h⟩ := hno
    rcases Nat.lt_or_ge m s with hl | hl
    · exact ⟨s', a', b', (h s hl b).le⟩
    · exact ⟨s, a, hl, le_rfl⟩

/-- "We store these nodes only, `Õ(m)` in number", and "Each is inside `O(log N)` nodes": if every node of the set `T`
(depth, first row, last row) has one of the steps `K` inside, then `T` has at most `|K|·(log₂N+1)` elements. -/
theorem selector_nodes {N : ℕ} (K : Finset ℕ) (T : Finset (ℕ × ℕ × ℕ)) (hT : ∀ x ∈ T, IsNode N x.1 x.2.1 x.2.2)
    (hK : ∀ x ∈ T, ∃ ξ ∈ K, x.2.1 < ξ ∧ ξ ≤ x.2.2) : T.card ≤ K.card * (Nat.log 2 N + 1) := by
  classical
  choose! f hf hin using hK
  have := Finset.card_le_card_of_injOn (s := T) (t := K ×ˢ Finset.range (Nat.log 2 N + 1)) (fun x => (f x, x.1))
    (fun x hx => by
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range]
      have := (lem_strip_selector_level (hT x hx) (hin x hx)).1
      exact ⟨hf x hx, by simp only; omega⟩)
    (fun x hx y hy e => by
      have e1 := congrArg Prod.fst e; have e2 := congrArg Prod.snd e
      simp only at e1 e2
      have hx' := hin x hx
      rw [e1] at hx'
      have := (lem_strip_selector_level (hT x hx) hx').2 y.2.1 y.2.2 (by rw [e2]; exact hT y hy) (hin y hy)
      exact Prod.ext e2 (Prod.ext this.1 this.2))
  rwa [Finset.card_product, Finset.card_range] at this

/-! ### "Any interval of feasible rows is a union of `O(log N)` such nodes" -/

/-- `L` is a list of nodes whose union is `[x,y]`. -/
def Legs.Covers (N x y : ℕ) (L : List (ℕ × ℕ)) : Prop :=
  (∀ q ∈ L, ∃ k, IsNode N k q.1 q.2) ∧ ∀ s, (x ≤ s ∧ s ≤ y) ↔ ∃ q ∈ L, q.1 ≤ s ∧ s ≤ q.2

theorem Legs.Covers.node {N k a b : ℕ} (h : IsNode N k a b) : Covers N a b [(a, b)] :=
  ⟨by intro q hq; rw [List.mem_singleton.mp hq]; exact ⟨k, h⟩, by simp⟩

theorem Legs.Covers.append {N x z y : ℕ} {L L' : List (ℕ × ℕ)} (h : Covers N x z L) (h' : Covers N (z + 1) y L')
    (h1 : x ≤ z + 1) (h2 : z ≤ y) : Covers N x y (L ++ L') := by
  refine ⟨fun q hq => ?_, fun s => ?_⟩
  · rcases List.mem_append.mp hq with hq | hq
    · exact h.1 q hq
    · exact h'.1 q hq
  · have a := h.2 s; have b := h'.2 s
    constructor
    · intro hs
      rcases Nat.lt_or_ge z s with hl | hl
      · obtain ⟨q, hq, e⟩ := b.mp ⟨hl, hs.2⟩; exact ⟨q, List.mem_append_right _ hq, e⟩
      · obtain ⟨q, hq, e⟩ := a.mp ⟨hs.1, hl⟩; exact ⟨q, List.mem_append_left _ hq, e⟩
    · rintro ⟨q, hq, e⟩
      rcases List.mem_append.mp hq with hq | hq
      · have := a.mpr ⟨q, hq, e⟩; omega
      · have := b.mpr ⟨q, hq, e⟩; omega

theorem cover_right {N : ℕ} (n : ℕ) : ∀ {k a b x : ℕ}, IsNode N k a b → b - a < 2 ^ n → a ≤ x → x ≤ b →
    ∃ L, Covers N x b L ∧ L.length ≤ n + 1 := by
  induction n with
  | zero =>
    intro k a b x h h1 h2 h3
    obtain rfl : x = a := by rw [pow_zero] at h1; omega
    exact ⟨_, Covers.node h, by simp⟩
  | succ n ih =>
    intro k a b x h h1 h2 h3
    rcases h2.eq_or_lt with rfl | hlt
    · exact ⟨_, Covers.node h, by simp⟩
    · have hab : a < b := by omega
      rw [pow_succ] at h1
      rcases Nat.lt_or_ge ((a + b) / 2) x with hx | hx
      · obtain ⟨L, c1, c2⟩ := ih (IsNode.right h hab) (by omega) hx h3
        exact ⟨L, c1, by omega⟩
      · obtain ⟨L, c1, c2⟩ := ih (IsNode.left h hab) (by omega) h2 hx
        exact ⟨L ++ [_], c1.append (Covers.node (IsNode.right h hab)) (by omega) (by omega), by simp; omega⟩

theorem cover_left {N : ℕ} (n : ℕ) : ∀ {k a b y : ℕ}, IsNode N k a b → b - a < 2 ^ n → a ≤ y → y ≤ b →
    ∃ L, Covers N a y L ∧ L.length ≤ n + 1 := by
  induction n with
  | zero =>
    intro k a b y h h1 h2 h3
    obtain rfl : y = b := by rw [pow_zero] at h1; omega
    exact ⟨_, Covers.node h, by simp⟩
  | succ n ih =>
    intro k a b y h h1 h2 h3
    rcases h3.eq_or_lt with rfl | hlt
    · exact ⟨_, Covers.node h, by simp⟩
    · have hab : a < b := by omega
      rw [pow_succ] at h1
      rcases Nat.lt_or_ge ((a + b) / 2) y with hy | hy
      · obtain ⟨L, c1, c2⟩ := ih (IsNode.right h hab) (by omega) hy h3
        exact ⟨[_] ++ L, (Covers.node (IsNode.left h hab)).append c1 (by omega) (by omega), by simp; omega⟩
      · obtain ⟨L, c1, c2⟩ := ih (IsNode.left h hab) (by omega) h2 hy
        exact ⟨L, c1, by omega⟩

/-- "Any interval of feasible rows is a union of `O(log N)` such nodes": at most `2log₂N+4`. -/
theorem selector_cover {N x y : ℕ} (hxy : x ≤ y) (hy : y ≤ N) : ∃ L, Covers N x y L ∧ L.length ≤ 2 * Nat.log 2 N + 4 := by
  have key : ∀ (n : ℕ) {k a b : ℕ}, IsNode N k a b → b - a < 2 ^ n → a ≤ x → y ≤ b →
      ∃ L, Covers N x y L ∧ L.length ≤ 2 * (n + 1) := by
    intro n
    induction n with
    | zero =>
      intro k a b h h1 h2 h3
      rw [pow_zero] at h1
      obtain ⟨rfl, rfl⟩ : x = a ∧ y = b := by omega
      exact ⟨_, Covers.node h, by simp⟩
    | succ n ih =>
      intro k a b h h1 h2 h3
      by_cases hab : a < b
      · rw [pow_succ] at h1
        by_cases h4 : y ≤ (a + b) / 2
        · obtain ⟨L, c1, c2⟩ := ih (IsNode.left h hab) (by omega) h2 h4; exact ⟨L, c1, by omega⟩
        · by_cases h5 : (a + b) / 2 < x
          · obtain ⟨L, c1, c2⟩ := ih (IsNode.right h hab) (by omega) h5 h3; exact ⟨L, c1, by omega⟩
          · obtain ⟨L, c1, c2⟩ := cover_right n (IsNode.left h hab) (by omega) h2 (by omega)
            obtain ⟨L', c3, c4⟩ := cover_left n (IsNode.right h hab) (by omega) (by omega) h3
            exact ⟨L ++ L', c1.append c3 (by omega) (by omega), by rw [List.length_append]; omega⟩
      · obtain ⟨rfl, rfl⟩ : x = a ∧ y = b := by omega
        exact ⟨_, Covers.node h, by simp; omega⟩
  obtain ⟨L, c1, c2⟩ := key (Nat.log 2 N + 1) IsNode.root (by simpa using Nat.lt_pow_succ_log_self (by norm_num) N)
    (Nat.zero_le x) hy
  exact ⟨L, c1, by omega⟩

end RangeLIS.PaperText
