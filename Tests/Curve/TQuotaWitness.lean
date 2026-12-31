import RangeLIS.Curve.TQuota

/-!
# A group that satisfies all hypotheses of `TQuota.lean`, with a split

**Paper:** `def:group`, `lem:regions`.

Labels `0 … 3`, `S = Q_s = 1`.  At the date 0 one triangle with the record 1.  The first event has height 3: the triangle has met its quota, it has two records now, more than `S² = 1`, and splits into a crossing and two triangles.  No later event is in a span.  So `Good`, `Ruled` and `Prices` hold together and a generation closes: the theorems are not empty.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.QuotaWitness

def gen (n : ℕ) (b : Box) (s : ℕ) : Gen := ⟨n, b, s, [⟨n, b⟩]⟩

def G : History where
  d := 0
  e := 3
  y := fun s => if s = 1 then 3 else 4
  V := fun s => if s = 0 then [gen 0 (tri 0 3) 0] else [gen 1 (cross 0 3) 1, gen 2 (tri 0 1) 1, gen 3 (tri 2 3) 1]
  T := fun s x j => if s ≠ 0 ∧ x < 3 ∧ 3 ≤ j then 1 else 0

def rec (s : ℕ) : Finset ℤ := if s = 0 then {1} else {1, 3}

theorem mem_V {s : ℕ} {g : Gen} : g ∈ G.V s ↔ (s = 0 ∧ g = gen 0 (tri 0 3) 0) ∨ (s ≠ 0 ∧ (g = gen 1 (cross 0 3) 1 ∨ g = gen 2 (tri 0 1) 1 ∨ g = gen 3 (tri 2 3) 1)) := by
  unfold G; dsimp only
  split_ifs with h <;> simp [h]

theorem parts : Parts 0 3 [cross 0 3, tri 0 1, tri 2 3] :=
  .node (A := [tri 0 1]) (B := [tri 2 3]) (by norm_num) (.leaf (by decide)) (.leaf (by decide))

theorem cut (n : ℕ) (b : Box) (s : ℕ) (hb : b.Proper) : (gen n b s).Cut 1 where
  proper := by intro C hC; simp only [gen, List.mem_singleton] at hC; subst hC; exact hb
  sub := by intro C hC x j h; simp only [gen, List.mem_singleton] at hC; subst hC; exact h
  one := by intro x j h; have h : b.Owns x j := h; simp [gen, h]
  few := by intro y; exact List.countP_le_length

theorem good : G.Good 1 where
  start := .leaf (by decide)
  born := by intro g hg; rcases mem_V.1 hg with ⟨_, rfl⟩ | ⟨h, _⟩; · rfl
             exact absurd rfl h
  turn := by
    intro s
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · exact .stop (gen 0 (tri 0 3) 0) (R := [gen 1 (cross 0 3) 1, gen 2 (tri 0 1) 1, gen 3 (tri 2 3) 1]) (by decide) (.split parts) (by simp [gen]) .nil
    · have : G.V (s + 1) = G.V s := by unfold G; simp [hs.ne']
      rw [this]
      have : ∀ L : List Gen, Event (G.y (s + 1)) (s + 1) L L := fun L => by
        induction L with
        | nil => exact .nil
        | cons g L ih => exact .stay g ih
      exact this _
  cut := by
    intro s g hg
    rcases mem_V.1 hg with ⟨_, rfl⟩ | ⟨_, rfl | rfl | rfl⟩ <;> exact cut _ _ _ (by unfold Box.Proper; decide)
  names := by
    intro s s' g hg g' hg' e
    rcases mem_V.1 hg with ⟨_, rfl⟩ | ⟨_, rfl | rfl | rfl⟩ <;> rcases mem_V.1 hg' with ⟨_, rfl⟩ | ⟨_, rfl | rfl | rfl⟩ <;> simp [gen] at e ⊢
  terms := by
    intro s s' g hg g' hg' C hC C' hC' e
    rcases mem_V.1 hg with ⟨_, rfl⟩ | ⟨_, rfl | rfl | rfl⟩ <;> rcases mem_V.1 hg' with ⟨_, rfl⟩ | ⟨_, rfl | rfl | rfl⟩ <;>
      simp only [gen, List.mem_singleton] at hC hC' <;> subst hC <;> subst hC' <;> simp [gen] at e ⊢
  event := by
    intro s
    refine ⟨fun x j => s = 0 ∧ x < 3 ∧ 3 ≤ j, ?_, ?_, 1, Or.inl rfl, ?_⟩
    · intro s' t j k z x h1 h2 h3 h4 h5 h6
      exact ⟨h1.1, by omega, by omega⟩
    · rintro x j ⟨rfl, h⟩; exact h
    · intro x j
      unfold G; dsimp only
      constructor
      · rintro ⟨rfl, h⟩; simp [h]
      · intro h
        by_cases hs : s = 0 <;> simp [hs] at h ⊢
        exact h

theorem quiet {b : Box} (hb : b.c₂ ≤ 3) (s : ℕ) : G.count b 1 s = 0 := by
  by_contra h
  obtain ⟨r, hr, h1⟩ := G.count_pos.1 (Nat.pos_of_ne_zero h)
  rw [Finset.mem_Ico] at hr
  have : G.y (r + 1) = 4 := by unfold G; dsimp only; rw [if_neg (by omega)]
  rw [this] at h1
  have := h1.2; omega

theorem ends {g : Gen} {v : ℕ} (h : G.Ends g v) : v = 1 ∧ g = gen 0 (tri 0 3) 0 := by
  obtain ⟨s, rfl, h1, h2⟩ := h
  rcases mem_V.1 h1 with ⟨rfl, rfl⟩ | ⟨h0, h3⟩
  · exact ⟨rfl, rfl⟩
  · exact absurd (mem_V.2 (Or.inr ⟨by omega, h3⟩)) h2

theorem ruled : Ruled G 1 1 rec where
  pos := ⟨le_rfl, le_rfl⟩
  grow := by intro s; unfold rec; split_ifs <;> first | contradiction | simp
  add := by
    intro s
    by_cases hs : s = 0
    · subst hs; decide
    · unfold rec; simp [hs]
  small := by
    intro s g hg hs
    rcases mem_V.1 hg with ⟨_, rfl⟩ | ⟨_, rfl | rfl | rfl⟩ <;> revert hs <;> decide
  large := by
    intro s g hg hs
    rcases mem_V.1 hg with ⟨_, rfl⟩ | ⟨_, rfl | rfl | rfl⟩ <;> revert hs <;> decide
  «open» := by
    intro s g hg
    rcases mem_V.1 hg with ⟨rfl, rfl⟩ | ⟨_, rfl | rfl | rfl⟩
    · decide
    all_goals
      refine lt_of_eq_of_lt (quiet (by decide) s) (by decide)
  full := by intro g v h; obtain ⟨rfl, rfl⟩ := ends h; decide

theorem prices : Prices G 1 1 rec (fun g => 1 + held (rec g.birth) g.dom) (fun g v => 1 + held (rec v) g.dom) where
  born := by intro s g _; rw [one_mul]
  fin := by intro g v _; rw [one_mul]

/-- One generation has closed by the date 1. -/
theorem closes : gen 0 (tri 0 3) 0 ∈ G.closed 1 := History.mem_closed.2 ⟨⟨0, by omega, mem_V.2 (Or.inl ⟨rfl, rfl⟩)⟩, fun h => by
  rcases mem_V.1 h with ⟨h, _⟩ | ⟨_, h | h | h⟩
  · omega
  all_goals simp [gen] at h⟩

end RangeLIS.Curve.QuotaWitness
