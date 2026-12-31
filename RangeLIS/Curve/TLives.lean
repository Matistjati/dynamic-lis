import RangeLIS.Curve.TParts

/-!
# T4: the active generations in time

**Paper:** `lem:regions`.  `one_owner` belongs to `lem:regions`; `refines` belongs to `lem:regions`.

One owner of every pair at every date; a generation is active from its birth until it closes, without gaps; later regions lie in earlier ones.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.History.Good

open RangeLIS.Curve

variable {G : History} {w : ℕ}

theorem parts (h : G.Good w) : ∀ s, Parts G.d G.e ((G.V s).map Gen.dom)
  | 0 => h.start
  | s + 1 => (h.turn s).parts (h.parts s) rfl

/-- "Every feasible pair is in exactly one" region, after every event. -/
theorem one_owner (h : G.Good w) (s : ℕ) {x j : ℤ} (hx : G.d ≤ x) (hxj : x ≤ j) (hj : j ≤ G.e) : (G.V s).countP (fun g => decide (g.dom.Owns x j)) = 1 := by
  have := (h.parts s).one hx hxj hj
  rwa [List.countP_map] at this

theorem proper (h : G.Good w) {s : ℕ} {g : Gen} (hg : g ∈ G.V s) : g.dom.Proper ∧ g.dom.Within (tri G.d G.e) := (h.parts s).mem (List.mem_map_of_mem hg)

theorem range (h : G.Good w) {s : ℕ} {g : Gen} (hg : g ∈ G.V s) {x j : ℤ} (hb : g.dom.Has x j) : G.d ≤ x ∧ j ≤ G.e := by
  have := (h.proper hg).2.has hb
  unfold Box.Has tri at this; dsimp only at this; omega

/-- Two active generations that own one pair are the same. -/
theorem same (h : G.Good w) {s : ℕ} {g g' : Gen} (hg : g ∈ G.V s) (hg' : g' ∈ G.V s) {x j : ℤ} (h1 : g.dom.Owns x j) (h2 : g'.dom.Owns x j) : g = g' :=
  eq_of_countP_one (h.one_owner s (h.range hg h1.1).1 h1.2 (h.range hg h1.1).2) hg hg' (by simpa using h1) (by simpa using h2)

theorem owner (h : G.Good w) (s : ℕ) {x j : ℤ} (hx : G.d ≤ x) (hxj : x ≤ j) (hj : j ≤ G.e) : ∃ g ∈ G.V s, g.dom.Owns x j := by
  obtain ⟨g, hg, h1⟩ := exists_of_countP_one (h.one_owner s hx hxj hj)
  exact ⟨g, hg, by simpa using h1⟩

theorem nodup (h : G.Good w) (s : ℕ) : (G.V s).Nodup := by
  classical
  rw [List.nodup_iff_count_le_one]
  intro g
  by_cases hg : g ∈ G.V s
  · have hp := (h.proper hg).1.low
    rw [← h.one_owner s (h.range hg hp.1).1 hp.2 (h.range hg hp.1).2, List.count]
    exact List.countP_mono_left fun a _ e => by rw [beq_iff_eq] at e; subst e; simpa using hp
  · rw [List.count_eq_zero_of_not_mem hg]; omega

/-! ### A life has no gap -/

theorem birth_le (h : G.Good w) : ∀ {s : ℕ} {g : Gen}, g ∈ G.V s → g.birth ≤ s
  | 0, g, hg => (h.born g hg).le
  | s + 1, g, hg => by
    rcases (h.turn s).mem hg with h1 | h1
    · exact (h.birth_le h1).trans (Nat.le_succ s)
    · exact h1.1.le

/-- Once closed, always closed. -/
theorem gone (h : G.Good w) {s : ℕ} {g : Gen} (hb : g.birth ≤ s) (hg : g ∉ G.V s) : ∀ k, g ∉ G.V (s + k)
  | 0 => hg
  | k + 1 => fun hk => by
    rcases (h.turn (s + k)).mem hk with h1 | h1
    · exact h.gone hb hg k h1
    · omega

/-- Active from its birth on. -/
theorem since (h : G.Good w) {s : ℕ} {g : Gen} (hg : g ∈ G.V s) {r : ℕ} (h1 : g.birth ≤ r) (h2 : r ≤ s) : g ∈ G.V r := by
  by_contra hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h2
  exact h.gone h1 hn k hg

/-- "Thus each earlier region is a union of later regions": every later generation is an earlier one, or it lies in one that has closed. -/
theorem refines (h : G.Good w) {u t : ℕ} (hut : u ≤ t) {g : Gen} (hg : g ∈ G.V t) :
    ∃ g₀ ∈ G.V u, g = g₀ ∨ (g₀ ∉ G.V t ∧ u < g.birth ∧ g.dom.Within g₀.dom) := by
  by_cases hb : g.birth ≤ u
  · exact ⟨g, h.since hg hb hut, Or.inl rfl⟩
  have key : ∀ k g, g ∈ G.V (u + k) → ∃ g₀ ∈ G.V u, g.dom.Within g₀.dom := by
    intro k
    induction k with
    | zero => exact fun g hg => ⟨g, hg, Box.Within.refl _⟩
    | succ k ih =>
      intro g hg
      rcases (h.turn (u + k)).mem hg with h1 | ⟨_, g₁, h1, _, h2⟩
      · exact ih g h1
      · obtain ⟨g₀, h3, h4⟩ := ih g₁ h1
        exact ⟨g₀, h3, h2.trans h4⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hut
  obtain ⟨g₀, h1, h2⟩ := key k g hg
  refine ⟨g₀, h1, Or.inr ⟨fun h3 => ?_, by omega, h2⟩⟩
  have hp := (h.proper hg).1
  have := h.same hg h3 hp.low ⟨h2.has hp.low.1, hp.low.2⟩
  subst this
  exact hb (h.birth_le h1)

/-! ### Closing dates -/

theorem ends_out (h : G.Good w) {g : Gen} {v : ℕ} (he : G.Ends g v) {r : ℕ} (hr : v ≤ r) : g ∉ G.V r := by
  obtain ⟨s, rfl, h1, h2⟩ := he
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
  exact h.gone ((h.birth_le h1).trans (Nat.le_succ s)) h2 k

theorem ends_in (h : G.Good w) {g : Gen} {v : ℕ} (he : G.Ends g v) {r : ℕ} (h1 : g.birth ≤ r) (h2 : r < v) : g ∈ G.V r := by
  obtain ⟨s, rfl, h3, _⟩ := he
  exact h.since h3 h1 (by omega)

theorem ends_birth (h : G.Good w) {g : Gen} {v : ℕ} (he : G.Ends g v) : g.birth < v := by
  obtain ⟨s, rfl, h1, _⟩ := he
  exact Nat.lt_succ_of_le (h.birth_le h1)

theorem ends_unique (h : G.Good w) {g : Gen} {v v' : ℕ} (he : G.Ends g v) (he' : G.Ends g v') : v = v' := by
  rcases lt_trichotomy v v' with hl | hl | hl
  · exact absurd (h.ends_in he' (h.ends_birth he).le hl) (h.ends_out he le_rfl)
  · exact hl
  · exact absurd (h.ends_in he (h.ends_birth he').le hl) (h.ends_out he' le_rfl)

/-- A generation active at `s` is active at `t`, or it closes in `(s, t]`. -/
theorem ends_exists (h : G.Good w) {s t : ℕ} (hst : s ≤ t) {g : Gen} (hg : g ∈ G.V s) (hn : g ∉ G.V t) : ∃ v, G.Ends g v ∧ s < v ∧ v ≤ t := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hst
  have hex : ∃ i, g ∉ G.V (s + i) := ⟨k, hn⟩
  have h1 := Nat.find_spec hex
  have h2 : Nat.find hex ≤ k := Nat.find_min' hex hn
  obtain ⟨i, hi⟩ : ∃ i, Nat.find hex = i + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 => by rw [h0] at h1; exact h1 hg
  have h3 := Nat.find_min hex (m := i) (by omega)
  rw [not_not] at h3
  rw [hi] at h1
  exact ⟨s + i + 1, ⟨s + i, rfl, h3, h1⟩, by omega, by omega⟩

theorem last_ends (h : G.Good w) {g : Gen} {v t : ℕ} (he : G.Ends g v) (hv : v ≤ t) : G.last g t = v := by
  classical
  unfold History.last
  rw [if_neg (h.ends_out he hv)]
  have : {v | G.Ends g v} = {v} := Set.eq_singleton_iff_unique_mem.2 ⟨he, fun v' h' => h.ends_unique h' he⟩
  rw [this, csInf_singleton]

theorem last_active {g : Gen} {t : ℕ} (hg : g ∈ G.V t) : G.last g t = t := by
  classical
  unfold History.last; rw [if_pos hg]

/-- The dates of `[u, t)` at which `g` is active are those from `first` to `last`. -/
theorem active_iff (h : G.Good w) {u t s : ℕ} {g : Gen} (hs : s ∈ Finset.Ico u t) (hg : g ∈ G.V s) (r : ℕ) :
    (r ∈ Finset.Ico u t ∧ g ∈ G.V r) ↔ r ∈ Finset.Ico (g.first u) (G.last g t) := by
  rw [Finset.mem_Ico] at hs
  simp only [Finset.mem_Ico, Gen.first, max_le_iff]
  by_cases ht : g ∈ G.V t
  · rw [last_active ht]
    exact ⟨fun h1 => ⟨⟨h1.1.1, h.birth_le h1.2⟩, h1.1.2⟩, fun h1 => ⟨⟨h1.1.1, h1.2⟩, h.since ht h1.1.2 h1.2.le⟩⟩
  · obtain ⟨v, he, h1, h2⟩ := h.ends_exists hs.2.le hg ht
    rw [h.last_ends he h2]
    constructor
    · refine fun h3 => ⟨⟨h3.1.1, h.birth_le h3.2⟩, ?_⟩
      by_contra hc
      exact h.ends_out he (not_lt.1 hc) h3.2
    · exact fun h3 => ⟨⟨h3.1.1, h3.2.trans_le h2⟩, h.ends_in he h3.1.2 h3.2⟩

theorem first_le_last (h : G.Good w) {u t s : ℕ} {g : Gen} (hs : s ∈ Finset.Ico u t) (hg : g ∈ G.V s) : g.first u < G.last g t := by
  have := (h.active_iff hs hg s).1 ⟨hs, hg⟩
  rw [Finset.mem_Ico] at this
  omega

end RangeLIS.Curve.History.Good
