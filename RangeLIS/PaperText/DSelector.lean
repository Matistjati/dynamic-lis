import RangeLIS.PaperText.DSwitchEvent
import RangeLIS.PaperText.DLayerStep

/-!
# `lem:strip-selector` (Section "Selecting the best row"): what is computed when the structure is built and repaired

The structure stores for every node `κ` with a marked step inside the function `θ_κ`.  For each of the three
operations the lemma's proof names the values that are tried and the nodes that are visited; both are proved here.
-/

namespace RangeLIS.PaperText

open Legs

variable {M Y r : ℕ} {p : Fin r → Pair} {P₀ P : Finset Pair} {S g ν s₁ m s₂ : ℕ} {Γ : ℕ → Staircase M Y} {c : Pair}

/-! ### Build -/

/-- `C` contains the *possible values* of `θ_κ`: the first element of `J_κ`, and `π(ξ)` for the marked steps `ξ`
inside `κ`, as far as they are in `J_κ`. -/
def Legs.Candidates (Γ Γ' : Staircase M Y) (A : Finset Pair) (π : ℕ → ℕ) (s₁ s₂ : ℕ) (C : List ℕ) : Prop :=
  (∀ t ∈ C, InJ Γ Γ' s₁ s₂ t) ∧
  (∀ t, InJ Γ Γ' s₁ s₂ t → (∀ t', InJ Γ Γ' s₁ s₂ t' → t ≤ t') → t ∈ C) ∧
  ∀ ξ, s₁ < ξ → ξ ≤ s₂ → Marked Γ A ξ → InJ Γ Γ' s₁ s₂ (π ξ) → π ξ ∈ C

/-- The sweep of the build: "In a node `κ` we go through the possible values `t` of `θ_κ` in increasing order.  At
each `t` we look for the first `i` for which `κ''` is at least as good as `κ'`. … Those of them that had it not before
get `θ_κ(i) = t`."  `ah i t` is the test, `I` the set of the sources of the node. -/
noncomputable def Legs.sweep (I : Fin r → Prop) (ah : Fin r → ℕ → Prop) : List ℕ → (Fin r → ℕ∞) → Fin r → ℕ∞
  | [], θ => θ
  | t :: l, θ => by
      classical exact sweep I ah l fun i => if (∃ j ≤ i, I j ∧ ah j t) ∧ θ i = ⊤ then (t : ℕ∞) else θ i

theorem sweep_fixed (I : Fin r → Prop) (ah : Fin r → ℕ → Prop) (l : List ℕ) : ∀ (θ : Fin r → ℕ∞) (i : Fin r),
    θ i ≠ ⊤ → sweep I ah l θ i = θ i := by
  induction l with
  | nil => intro θ i _; rfl
  | cons t l ih =>
    intro θ i h
    classical
    unfold sweep
    have e : (if (∃ j ≤ i, I j ∧ ah j t) ∧ θ i = ⊤ then (t : ℕ∞) else θ i) = θ i := by
      rw [ite_eq_right]; exact fun h' => h h'.2
    rw [ih _ i (by rw [e]; exact h), e]

/-- The sweep over the increasing list `C` finds the first `t ∈ C` with the answer yes. -/
theorem sweep_spec {I : Fin r → Prop} {ah : Fin r → ℕ → Prop} {i : Fin r} (hi : I i) (l : List ℕ)
    (hup : ∀ t ∈ l, ∀ j ≤ i, I j → ah j t → ah i t) (hl : l.Pairwise (· < ·)) :
    ∀ θ : Fin r → ℕ∞, θ i = ⊤ →
      (sweep I ah l θ i = ⊤ ∧ ∀ t ∈ l, ¬ ah i t) ∨
      ∃ t ∈ l, sweep I ah l θ i = (t : ℕ) ∧ ah i t ∧ ∀ t' ∈ l, ah i t' → t ≤ t' := by
  induction l with
  | nil => intro θ h; exact Or.inl ⟨h, by simp⟩
  | cons t l ih =>
    intro θ h
    classical
    obtain ⟨hl1, hl2⟩ := List.pairwise_cons.mp hl
    unfold sweep
    by_cases ha : ah i t
    · right
      refine ⟨t, List.mem_cons_self .., ?_, ha, fun t' ht' _ => ?_⟩
      · have e : (if (∃ j ≤ i, I j ∧ ah j t) ∧ θ i = ⊤ then (t : ℕ∞) else θ i) = t :=
          ite_eq_left ⟨⟨i, le_rfl, hi, ha⟩, h⟩
        rw [sweep_fixed _ _ _ _ _ (by rw [e]; exact ENat.coe_ne_top t), e]
      · rcases List.mem_cons.mp ht' with rfl | h'
        · exact le_rfl
        · exact (hl1 t' h').le
    · have hno : ¬ ((∃ j ≤ i, I j ∧ ah j t) ∧ θ i = ⊤) := by
        rintro ⟨⟨j, hj, hIj, haj⟩, _⟩
        exact ha (hup t (List.mem_cons_self ..) j hj hIj haj)
      rcases ih (fun t' ht' => hup t' (List.mem_cons_of_mem _ ht')) hl2
        (fun i => if (∃ j ≤ i, I j ∧ ah j t) ∧ θ i = ⊤ then (t : ℕ∞) else θ i) (by
          rw [ite_eq_right hno]; exact h) with ⟨e, h'⟩ | ⟨t', ht', e, h1, h2⟩
      · left
        refine ⟨e, fun t' ht' => ?_⟩
        rcases List.mem_cons.mp ht' with rfl | h''
        · exact ha
        · exact h' t' h''
      · right
        refine ⟨t', List.mem_cons_of_mem _ ht', e, h1, fun t'' ht'' ha'' => ?_⟩
        rcases List.mem_cons.mp ht'' with rfl | h''
        · exact absurd ha'' ha
        · exact h2 t'' h'' ha''

/-- **lem:strip-selector**, *Build*: the sweep over the possible values gives `θ_κ(i)` for every source of the node.
The number of values that are tried is the length of the list `C`: one for each marked step inside `κ`, and one. -/
theorem lem_strip_selector_build (hp : Pivots M Y p) (hP : PointSet M Y P) {π : ℕ → ℕ}
    (hπ : IsKernel (strip p Γ P ν) (Γ (ν - 1)) (Γ ν) π) (h1 : s₁ ≤ m) (h2 : m < s₂) (h3 : s₂ ≤ M + Y)
    {C : List ℕ} (hC : Candidates (Γ (ν - 1)) (Γ ν) (strip p Γ P ν) π s₁ s₂ C) (hs : C.Pairwise (· < ·))
    {i : Fin r} (hi : InI p (Γ (ν - 1)) s₁ s₂ i) :
    sweep (InI p (Γ (ν - 1)) s₁ s₂) (fun i t => Ahead (val p Γ P ν i t) s₁ m s₂) C (fun _ => ⊤) i =
      th p Γ P ν s₁ m s₂ i := by
  obtain ⟨c1, c2, c3⟩ := hC
  have hb := lem_switches_b hπ h1 h2 h3 i
  have ht := theta_cases (Γ (ν - 1)) (Γ ν) (val p Γ P ν i) s₁ m s₂
  have eth : theta (Γ (ν - 1)) (Γ ν) (val p Γ P ν i) s₁ m s₂ = th p Γ P ν s₁ m s₂ i := rfl
  rw [eth] at ht
  rcases sweep_spec (I := InI p (Γ (ν - 1)) s₁ s₂) (ah := fun i t => Ahead (val p Γ P ν i t) s₁ m s₂) hi C
      (fun t _ j hj _ h => ahead_source hp hP hj h3 h) hs (fun _ => ⊤) rfl with ⟨e, no⟩ | ⟨t, htC, e, ha, hmin⟩
  · rw [e]
    rcases ht with ⟨e', _⟩ | ⟨t, e', hJ, ha, _⟩
    · exact e'.symm
    · exfalso
      rw [e'] at hb
      rcases hb with h | ⟨t', h, hJ', hf⟩ | ⟨ξ, k1, k2, k3, h⟩
      · exact absurd h (ENat.coe_ne_top t)
      · obtain rfl : t = t' := by exact_mod_cast h
        exact no t (c2 t hJ' hf) ha
      · have h' : t = π ξ := by exact_mod_cast h
        exact no t (by rw [h']; exact c3 ξ k1 k2 k3 (h' ▸ hJ)) ha
  · rw [e]
    rcases ht with ⟨_, no⟩ | ⟨t₂, e', hJ, ha₂, hmin₂⟩
    · exact absurd ha (no t (c1 t htC))
    · rw [e']
      have l1 := hmin₂ t (c1 t htC) ha
      have hmem : t₂ ∈ C := by
        rw [e'] at hb
        rcases hb with h | ⟨t', h, hJ', hf⟩ | ⟨ξ, k1, k2, k3, h⟩
        · exact absurd h (ENat.coe_ne_top t₂)
        · obtain rfl : t₂ = t' := by exact_mod_cast h
          exact c2 t₂ hJ' hf
        · have h' : t₂ = π ξ := by exact_mod_cast h
          rw [h']; exact c3 ξ k1 k2 k3 (h' ▸ hJ)
      have l2 := hmin t₂ hmem ha₂
      rw [show t = t₂ by omega]

/-! ### One source -/

/-- **lem:strip-selector**, *One source*: "Let `d(i,·)` change on `[x₁,x₂]`.  Only nodes that contain both `x₁-1` and
`x₁`, or both `x₂` and `x₂+1`, have a seam": all other nodes keep their switch.  (`θ_κ(i')` for `i' ≠ i` does not
depend on `d(i,·)`, so "this changes the function `θ_κ` at one place".) -/
theorem lem_strip_selector_source (G G' : Staircase M Y) (d d' : ℕ → ℤ) (K : ℕ → ℕ → ℤ) (e : ℤ) (x₁ x₂ : ℕ)
    (hd : ∀ s, d' s = d s + if x₁ ≤ s ∧ s ≤ x₂ then e else 0)
    (hx1 : ¬ (s₁ < x₁ ∧ x₁ ≤ s₂)) (hx2 : ¬ (s₁ ≤ x₂ ∧ x₂ < s₂)) (h1 : s₁ ≤ m) (h2 : m < s₂) :
    theta G G' (fun t s => d' s + K s t) s₁ m s₂ = theta G G' (fun t s => d s + K s t) s₁ m s₂ := by
  apply theta_congr
  intro t _
  have key : ∀ s, s₁ < s → s ≤ s₂ →
      (d' s + K s t) - (d' (s - 1) + K (s - 1) t) = (d s + K s t) - (d (s - 1) + K (s - 1) t) := by
    intro s hs hs'
    rw [hd s, hd (s - 1)]
    split_ifs <;> omega
  exact ⟨ahead_congr key h1 h2, ahead_congr (fun s hs hs' => (key s hs hs').symm) h1 h2⟩

/-! ### The tree -/

theorem Legs.IsNode.basic {N k a b : ℕ} (h : IsNode N k a b) : a ≤ b ∧ b ≤ N ∧ 2 ^ k * (b - a) ≤ N := by
  induction h with
  | root => simp
  | @left k a b h hlt ih =>
    refine ⟨by omega, by omega, le_trans ?_ ih.2.2⟩
    rw [pow_succ, mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  | @right k a b h hlt ih =>
    refine ⟨by omega, by omega, le_trans ?_ ih.2.2⟩
    rw [pow_succ, mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)

/-- Two nodes of the same depth that have a common row are equal. -/
theorem Legs.IsNode.unique {N k a b : ℕ} (h : IsNode N k a b) : ∀ {a' b' x : ℕ}, IsNode N k a' b' → a ≤ x → x ≤ b →
    a' ≤ x → x ≤ b' → a = a' ∧ b = b' := by
  induction h with
  | root => intro a' b' x h' _ _ _ _; cases h'; exact ⟨rfl, rfl⟩
  | @left k a b h hlt ih =>
    intro a' b' x h' h1 h2 h3 h4
    cases h' with
    | @left _ a₂ b₂ h' hlt' => obtain ⟨rfl, rfl⟩ := ih h' h1 (by omega) h3 (by omega); exact ⟨rfl, rfl⟩
    | @right _ a₂ b₂ h' hlt' => obtain ⟨rfl, rfl⟩ := ih h' h1 (by omega) (by omega) h4; omega
  | @right k a b h hlt ih =>
    intro a' b' x h' h1 h2 h3 h4
    cases h' with
    | @left _ a₂ b₂ h' hlt' => obtain ⟨rfl, rfl⟩ := ih h' (by omega) h2 h3 (by omega); omega
    | @right _ a₂ b₂ h' hlt' => obtain ⟨rfl, rfl⟩ := ih h' (by omega) h2 (by omega) h4; exact ⟨rfl, rfl⟩

/-- "each marked step is inside `O(log N)` nodes": at each depth `k` at most one node has the step `ξ` inside (so "at
most two on each level" for the two ends of an interval), and then `k ≤ log₂ N`. -/
theorem lem_strip_selector_level {N k ξ a b : ℕ} (h : IsNode N k a b) (hx : a < ξ ∧ ξ ≤ b) :
    k ≤ Nat.log 2 N ∧ ∀ a' b', IsNode N k a' b' → a' < ξ ∧ ξ ≤ b' → a = a' ∧ b = b' := by
  refine ⟨?_, fun a' b' h' hx' => h.unique h' hx.1.le hx.2 hx'.1.le hx'.2⟩
  obtain ⟨_, _, h3⟩ := h.basic
  have h4 : 2 ^ k ≤ N := le_trans (Nat.le_mul_of_pos_right _ (by omega)) h3
  exact Nat.le_log_of_pow_le (by norm_num) h4

end RangeLIS.PaperText
