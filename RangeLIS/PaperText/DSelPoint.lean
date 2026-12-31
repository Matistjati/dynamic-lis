import RangeLIS.PaperText.DSelector

/-!
# `lem:strip-selector`, *One point*

The point `c` appears in strip `ν` or disappears; `P'` is the state after the change, so `P' = insert c P` or `P' = P`,
and `P''` the state before.  `[t₀,t₁] = {t : c ≤ Γ_ν(t)}`.
* first kind of nodes: the step through `j*` or the one through `k*` is inside: `θ_κ(i)` is computed again for all `i`
  (`lem_strip_selector_level` counts these nodes);
* second kind: other nodes with a step inside whose `π` changes: `selector_point_interval` and
  `lem_strip_selector_point`;
* all other nodes keep `θ_κ`: `lem_switches_c1`.
-/

namespace RangeLIS.PaperText

open Legs

variable {M Y r : ℕ} {p : Fin r → Pair} {P₀ P : Finset Pair} {S g ν s₁ m s₂ : ℕ} {Γ : ℕ → Staircase M Y} {c : Pair}

/-- The sources whose switch can change by Lemma "Switches" (c): `θ_κ(i) ∈ [t₀,t₁+1]`, or `θ_κ(i) = ∞` and `J_κ` ends
at `t₁`. -/
def Legs.CanChange (G G' : Staircase M Y) (s₁ s₂ t₀ t₁ : ℕ) (θ : ℕ∞) : Prop :=
  ((t₀ : ℕ∞) ≤ θ ∧ θ ≤ (t₁ + 1 : ℕ)) ∨ (θ = ⊤ ∧ ∀ t, InJ G G' s₁ s₂ t → t ≤ t₁)

/-- "In a node of the second kind, by (a) the `i` whose switch can change form an interval." -/
theorem selector_point_interval (hp : Pivots M Y p) (hP : PointSet M Y P) (h3 : s₂ ≤ M + Y) {t₀ t₁ : ℕ}
    {i i' i'' : Fin r} (h : i ≤ i') (h' : i' ≤ i'')
    (c1 : CanChange (Γ (ν - 1)) (Γ ν) s₁ s₂ t₀ t₁ (th p Γ P ν s₁ m s₂ i))
    (c2 : CanChange (Γ (ν - 1)) (Γ ν) s₁ s₂ t₀ t₁ (th p Γ P ν s₁ m s₂ i'')) :
    CanChange (Γ (ν - 1)) (Γ ν) s₁ s₂ t₀ t₁ (th p Γ P ν s₁ m s₂ i') := by
  have a1 := lem_switches_a (s₁ := s₁) (m := m) (ν := ν) (Γ := Γ) hp hP h3 h
  have a2 := lem_switches_a (s₁ := s₁) (m := m) (ν := ν) (Γ := Γ) hp hP h3 h'
  have l : (t₀ : ℕ∞) ≤ th p Γ P ν s₁ m s₂ i' := by
    rcases c2 with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact h1.trans a2
    · rw [h1, top_le_iff] at a2; rw [a2]; exact le_top
  rcases c1 with ⟨_, h2⟩ | ⟨_, h2⟩
  · exact Or.inl ⟨l, a1.trans h2⟩
  · rcases theta_cases (Γ (ν - 1)) (Γ ν) (val p Γ P ν i') s₁ m s₂ with ⟨e, _⟩ | ⟨t, e, hJ, _, _⟩
    · exact Or.inr ⟨e, h2⟩
    · have e' : th p Γ P ν s₁ m s₂ i' = t := e
      left
      refine ⟨l, ?_⟩
      rw [e']
      exact Nat.cast_le.mpr ((h2 t hJ).trans (Nat.le_succ _))

/-- **lem:strip-selector**, *One point*, a node of the second kind: "For them we repeat the sweep of the build, over
`t₀` and the new values `π(ξ) ∈ (t₀,t₁]` for marked `ξ` inside `κ`.  The remaining ones get `t₁+1` or `∞`."
`P'` is the state after the change and `π'` its kernel; `i` is a source whose switch can change.  If at some value of
the list `κ''` is ahead, then `θ_κ(i)` is the first such value; otherwise it is `t₁+1` if this is in `J_κ`, and `∞`
if it is not. -/
theorem lem_strip_selector_point (hc : c ∉ P) (hP : PointSet M Y (insert c P))
    (hcs : c ∈ strip p Γ (insert c P) ν) (h1 : s₁ ≤ m) (h2 : m < s₂) (h3 : s₂ ≤ M + Y) {t₀ t₁ : ℕ}
    (ht : ∀ t ≤ M + Y, c ≤ Γ ν t ↔ t₀ ≤ t ∧ t ≤ t₁) (htt : t₀ ≤ t₁)
    (hJ : ∀ t, t₀ ≤ t → t ≤ t₁ → InJ (Γ (ν - 1)) (Γ ν) s₁ s₂ t) {P' P'' : Finset Pair}
    (hP' : (P' = insert c P ∧ P'' = P) ∨ (P' = P ∧ P'' = insert c P)) {π' : ℕ → ℕ}
    (hπ : IsKernel (strip p Γ P' ν) (Γ (ν - 1)) (Γ ν) π') {i : Fin r}
    (hcan : CanChange (Γ (ν - 1)) (Γ ν) s₁ s₂ t₀ t₁ (th p Γ P'' ν s₁ m s₂ i)) {C : List ℕ}
    (hC : ∀ t, t ∈ C ↔ t = t₀ ∨ ∃ ξ, s₁ < ξ ∧ ξ ≤ s₂ ∧ Marked (Γ (ν - 1)) (strip p Γ P' ν) ξ ∧ π' ξ = t ∧
      t₀ < t ∧ t ≤ t₁) :
    (∃ t ∈ C, th p Γ P' ν s₁ m s₂ i = t ∧ Ahead (val p Γ P' ν i t) s₁ m s₂ ∧
      ∀ t' ∈ C, Ahead (val p Γ P' ν i t') s₁ m s₂ → t ≤ t') ∨
    ((∀ t ∈ C, ¬ Ahead (val p Γ P' ν i t) s₁ m s₂) ∧
      ((InJ (Γ (ν - 1)) (Γ ν) s₁ s₂ (t₁ + 1) ∧ th p Γ P' ν s₁ m s₂ i = (t₁ + 1 : ℕ)) ∨
        (¬ InJ (Γ (ν - 1)) (Γ ν) s₁ s₂ (t₁ + 1) ∧ th p Γ P' ν s₁ m s₂ i = ⊤))) := by
  have hJC : ∀ t ∈ C, InJ (Γ (ν - 1)) (Γ ν) s₁ s₂ t := by
    intro t htC
    rcases (hC t).mp htC with rfl | ⟨_, _, _, _, _, a, b⟩
    · exact hJ _ le_rfl htt
    · exact hJ t a.le b
  -- the new value is again one of those of Lemma "Switches" (c)
  have hnew : CanChange (Γ (ν - 1)) (Γ ν) s₁ s₂ t₀ t₁ (th p Γ P' ν s₁ m s₂ i) := by
    by_cases he : th p Γ (insert c P) ν s₁ m s₂ i = th p Γ P ν s₁ m s₂ i
    · rcases hP' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [he]; exact hcan
      · rw [← he]; exact hcan
    · exact lem_switches_c3 hc hP hcs ht htt h3 h1 h2 hJ i he P' (by rcases hP' with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h])
  have hb := lem_switches_b hπ h1 h2 h3 i
  rcases theta_cases (Γ (ν - 1)) (Γ ν) (val p Γ P' ν i) s₁ m s₂ with ⟨e, no⟩ | ⟨t, e, hJt, ha, hmin⟩
  · have e' : th p Γ P' ν s₁ m s₂ i = ⊤ := e
    right
    refine ⟨fun t htC => no t (hJC t htC), Or.inr ⟨fun hJ1 => ?_, e'⟩⟩
    rw [e'] at hnew
    rcases hnew with ⟨_, h⟩ | ⟨_, h⟩
    · exact absurd (top_le_iff.mp h) (ENat.coe_ne_top _)
    · have := h _ hJ1; omega
  · have e' : th p Γ P' ν s₁ m s₂ i = t := e
    rw [e'] at hnew hb
    have hrange : t₀ ≤ t ∧ t ≤ t₁ + 1 := by
      rcases hnew with ⟨h, h'⟩ | ⟨h, _⟩
      · exact ⟨by exact_mod_cast h, by exact_mod_cast h'⟩
      · exact absurd h (ENat.coe_ne_top t)
    by_cases hin : t ≤ t₁
    · left
      refine ⟨t, ?_, e', ha, fun t' ht' h => hmin t' (hJC t' ht') h⟩
      rw [hC]
      rcases hb with h | ⟨t', h, _, hf⟩ | ⟨ξ, k1, k2, k3, h⟩
      · exact absurd h (ENat.coe_ne_top t)
      · have h' : t = t' := by exact_mod_cast h
        have := hf t₀ (hJ t₀ le_rfl htt)
        exact Or.inl (by omega)
      · have h' : t = π' ξ := by exact_mod_cast h
        rcases hrange.1.eq_or_lt with h'' | h''
        · exact Or.inl h''.symm
        · exact Or.inr ⟨ξ, k1, k2, k3, h'.symm, h'', hin⟩
    · obtain rfl : t = t₁ + 1 := by omega
      right
      refine ⟨fun t' ht' h => ?_, Or.inl ⟨hJt, e'⟩⟩
      have h4 := hmin t' (hJC t' ht') h
      rcases (hC t').mp ht' with rfl | ⟨_, _, _, _, _, _, b⟩ <;> omega

/-- **lem:strip-selector**, *One point*, the count: "They belong to steps `ξ` between the steps through `j*` and `k*`,
with `π(ξ) ∈ (t₀,t₁]`.  By the count in the proof of Lemma "Strip" there are at most `2·2S+2` of them."  `P'` is
either state, `[s₀',s₁'] = {s : Γ_{ν-1}(s) < c}`, and `strip_len_now` gives the length `2S`. -/
theorem lem_strip_selector_count (hle : StLe (Γ (ν - 1)) (Γ ν)) (hP : PointSet M Y (insert c P))
    (hcs : c ∈ strip p Γ (insert c P) ν) (hlen : len (strip p Γ (insert c P) ν) ≤ 2 * S) {P' : Finset Pair}
    (hP' : P' = P ∨ P' = insert c P) {π' : ℕ → ℕ} (hπ : IsKernel (strip p Γ P' ν) (Γ (ν - 1)) (Γ ν) π')
    {s₀' s₁' t₀ t₁ : ℕ} (hs : ∀ s ≤ M + Y, Γ (ν - 1) s ≺ c ↔ s₀' ≤ s ∧ s ≤ s₁') (hsN : s₀' ≤ s₁' ∧ s₁' ≤ M + Y)
    (ht : ∀ t ≤ M + Y, c ≤ Γ ν t ↔ t₀ ≤ t ∧ t ≤ t₁) (htN : t₀ ≤ t₁ ∧ t₁ ≤ M + Y) :
    ((Finset.Icc s₀' (s₁' + 1)).filter fun ξ => t₀ < π' ξ ∧ π' ξ ≤ t₁).card ≤ 2 * (2 * S) + 2 := by
  have hcc : c ∈ insert c P := Finset.mem_insert_self _ _
  have hlen' : len (strip p Γ P' ν) ≤ 2 * S := by
    rcases hP' with rfl | rfl
    · refine le_trans (len_mono ?_) hlen
      rw [strip_insert hcs]; exact Finset.subset_insert _ _
    · exact hlen
  refine le_trans (Finset.card_le_card ?_)
    (strip_box_count hle (hP.pos c hcc) (hP.key c hcc) hs ht hsN htN hπ hlen')
  intro ξ hξ
  rw [Finset.mem_filter] at hξ ⊢
  exact ⟨hξ.1, by omega, by omega⟩

end RangeLIS.PaperText
