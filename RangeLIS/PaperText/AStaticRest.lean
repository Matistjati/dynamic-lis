import RangeLIS.PaperText.AGrid

set_option linter.style.longLine false
set_option linter.unusedVariables false

/-!
# Appendix C of paper 1, "One link for many sources"

The claims of the text between `lem:grid` and the end of the proof of `lem:static-scores`, part 1: the sources `p_i ≤ u` form an interval, "prefers
west" passes to later sources, the number `γ(u)`, and one link. The time of the structure is not here: `lem:static-scores` is a theorem of its own
(`D*.lean`, from the library's structure).

* `chain_monge`    the Monge property of `ch` that the text takes from `lem:cut-monge`; here with a direct proof (two chains that cross)
* `Setup`          the setting of the section: points, pivots from south-east to north-west, search tree, `W(u)` and `Σ(u)`
* `Pref`           "`i` prefers west" at `u`
* `sources_interval`, `prefers_later`, `exists_gamma`, `link_spec`
-/

namespace RangeLIS.PaperText

/-- `s` is a chain of points of `P` that starts behind `p` and stays `≤ v`. -/
def ChFrom (P : Finset Pt) (p v : Pt) (s : List Pt) : Prop := (p :: s).Pairwise SLt ∧ ∀ c ∈ s, c ∈ P ∧ c ≤ v

theorem slt_of_slt_of_le {a b c : Pt} (h : a ≪ b) (h' : b ≤ c) : a ≪ c := by
  have h1 := h.1; have h2 := h.2; have h3 : b.1 ≤ c.1 ∧ b.2 ≤ c.2 := h'
  exact ⟨by omega, by omega⟩

/-- Two chains, one from the south-east start `p` to `v`, one from the north-west start `p'` to `t`, can be exchanged where they cross: there are chains from
`p` to `t` and from `p'` to `v` with the same number of points together. -/
theorem chains_cross (P : Finset Pt) {t v : Pt} (h1 : v.1 ≤ t.1) (h2 : t.2 ≤ v.2) : ∀ (k : ℕ) (s s' : List Pt) (p p' : Pt), s.length + s'.length = k →
    p'.1 ≤ p.1 → p.2 ≤ p'.2 → p ≤ v → p' ≤ t → ChFrom P p v s → ChFrom P p' t s' →
    ∃ r r', ChFrom P p t r ∧ ChFrom P p' v r' ∧ r.length + r'.length = k := by
  intro k
  induction k with
  | zero =>
    intro s s' p p' hk _ _ _ _ _ _
    refine ⟨[], [], ⟨by simp, by simp⟩, ⟨by simp, by simp⟩, rfl⟩
  | succ k ih =>
    intro s s' p p' hk a1 a2 a3 a4 hs hs'
    have a3' : p.1 ≤ v.1 ∧ p.2 ≤ v.2 := a3
    have a4' : p'.1 ≤ t.1 ∧ p'.2 ≤ t.2 := a4
    by_cases c1 : ∀ c ∈ s'.head?, p ≪ c
    · by_cases c2 : ∀ c ∈ s.head?, p' ≪ c
      · refine ⟨s', s, ⟨?_, hs'.2⟩, ⟨?_, hs.2⟩, by omega⟩
        · rcases s' with _ | ⟨c, s'⟩
          · simp
          · have h3 := (List.pairwise_cons.1 hs'.1).2
            refine List.pairwise_cons.2 ⟨fun b hb => ?_, h3⟩
            rcases List.mem_cons.1 hb with rfl | hb
            · exact c1 _ (by simp)
            · have h4 := c1 c (by simp); have h5 := (List.pairwise_cons.1 h3).1 b hb
              exact ⟨h4.1.trans h5.1, h4.2.trans h5.2⟩
        · rcases s with _ | ⟨c, s⟩
          · simp
          · have h3 := (List.pairwise_cons.1 hs.1).2
            refine List.pairwise_cons.2 ⟨fun b hb => ?_, h3⟩
            rcases List.mem_cons.1 hb with rfl | hb
            · exact c2 _ (by simp)
            · have h4 := c2 c (by simp); have h5 := (List.pairwise_cons.1 h3).1 b hb
              exact ⟨h4.1.trans h5.1, h4.2.trans h5.2⟩
      · -- the first point of `s` is south-east of `p'`: go there with `p`
        push Not at c2
        obtain ⟨c, hc, hn⟩ := c2
        rcases s with _ | ⟨c', s⟩
        · simp at hc
        · obtain rfl : c' = c := by simpa using hc
          obtain ⟨h3, h4⟩ := List.pairwise_cons.1 hs.1
          have h5 := h3 c' List.mem_cons_self
          have h6 := hs.2 c' List.mem_cons_self
          have h7 := h5.1; have h8 := h5.2
          have h9 : c'.2 ≤ p'.2 := by by_contra h; exact hn ⟨by omega, by omega⟩
          obtain ⟨r, r', g1, g2, g3⟩ := ih s s' c' p' (by simp only [List.length_cons] at hk; omega) (by omega) h9 h6.2 a4
            ⟨h4, fun b hb => hs.2 b (List.mem_cons_of_mem _ hb)⟩ hs'
          refine ⟨c' :: r, r', ⟨List.pairwise_cons.2 ⟨fun b hb => ?_, g1.1⟩, fun b hb => ?_⟩, g2, by simp only [List.length_cons]; omega⟩
          · rcases List.mem_cons.1 hb with rfl | hb
            · exact h5
            · have := (List.pairwise_cons.1 g1.1).1 b hb; exact ⟨h5.1.trans this.1, h5.2.trans this.2⟩
          · rcases List.mem_cons.1 hb with rfl | hb
            · have h10 : b.1 ≤ v.1 ∧ b.2 ≤ v.2 := h6.2
              exact ⟨h6.1, show b.1 ≤ t.1 ∧ b.2 ≤ t.2 by omega⟩
            · exact g1.2 b hb
    · -- the first point of `s'` is north-west of `p`: go there with `p'`
      push Not at c1
      obtain ⟨c, hc, hn⟩ := c1
      rcases s' with _ | ⟨c', s'⟩
      · simp at hc
      · obtain rfl : c' = c := by simpa using hc
        obtain ⟨h3, h4⟩ := List.pairwise_cons.1 hs'.1
        have h5 := h3 c' List.mem_cons_self
        have h6 := hs'.2 c' List.mem_cons_self
        have h7 := h5.1; have h8 := h5.2
        have h9 : c'.1 ≤ p.1 := by by_contra h; exact hn ⟨by omega, by omega⟩
        obtain ⟨r, r', g1, g2, g3⟩ := ih s s' p c' (by simp only [List.length_cons] at hk; omega) h9 (by omega) a3 h6.2 hs
          ⟨h4, fun b hb => hs'.2 b (List.mem_cons_of_mem _ hb)⟩
        refine ⟨r, c' :: r', g1, ⟨List.pairwise_cons.2 ⟨fun b hb => ?_, g2.1⟩, fun b hb => ?_⟩, by simp only [List.length_cons]; omega⟩
        · rcases List.mem_cons.1 hb with rfl | hb
          · exact h5
          · have := (List.pairwise_cons.1 g2.1).1 b hb; exact ⟨h5.1.trans this.1, h5.2.trans this.2⟩
        · rcases List.mem_cons.1 hb with rfl | hb
          · have h10 : b.1 ≤ t.1 ∧ b.2 ≤ t.2 := h6.2
            exact ⟨h6.1, show b.1 ≤ v.1 ∧ b.2 ≤ v.2 by omega⟩
          · exact g2.2 b hb

theorem chFrom_iff (P : Finset Pt) {p v : Pt} (s : List Pt) : ChFrom P p v s ↔ IsChainOf (btw P p v) s := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨h3, h4⟩ := List.pairwise_cons.1 h1
    exact ⟨fun c hc => ⟨(h2 c hc).1, h3 c hc, (h2 c hc).2⟩, h4⟩
  · rintro ⟨h1, h2⟩
    exact ⟨List.pairwise_cons.2 ⟨fun c hc => (h1 c hc).2.1, h2⟩, fun c hc => ⟨(h1 c hc).1, (h1 c hc).2.2⟩⟩

/-- The Monge property that the text cites as `lem:cut-monge`, "for the starts `p_i, p_{i'}` and the ends `Σ(u), W(u)`": `p'` is north-west of `p`, and `v`
north-west of `t`. The set of the points can be any finite set. -/
theorem chain_monge (P : Finset Pt) {p p' t v : Pt} (h1 : p'.1 ≤ p.1) (h2 : p.2 ≤ p'.2) (h3 : v.1 ≤ t.1) (h4 : t.2 ≤ v.2) (h5 : p' ≤ t) (h6 : p ≤ v) :
    ch P p v + ch P p' t ≤ ch P p t + ch P p' v := by
  have a5 : p'.1 ≤ t.1 ∧ p'.2 ≤ t.2 := h5
  have a6 : p.1 ≤ v.1 ∧ p.2 ≤ v.2 := h6
  have h7 : p ≤ t := show p.1 ≤ t.1 ∧ p.2 ≤ t.2 by omega
  have h8 : p' ≤ v := show p'.1 ≤ v.1 ∧ p'.2 ≤ v.2 by omega
  rw [ch_eq P h5, ch_eq P h6, ch_eq P h7, ch_eq P h8]
  obtain ⟨s, hs, hl⟩ := (ch_isGreatest P p v).1
  obtain ⟨s', hs', hl'⟩ := (ch_isGreatest P p' t).1
  obtain ⟨r, r', g1, g2, g3⟩ := chains_cross P h3 h4 _ s s' p p' rfl h1 h2 h6 h5 ((chFrom_iff P s).2 hs) ((chFrom_iff P s').2 hs')
  have e1 := (ch_isGreatest P p t).2 ⟨r, (chFrom_iff P r).1 g1, rfl⟩
  have e2 := (ch_isGreatest P p' v).2 ⟨r', (chFrom_iff P r').1 g2, rfl⟩
  have : lenOf (btw P p v) + lenOf (btw P p' t) ≤ lenOf (btw P p t) + lenOf (btw P p' v) := by omega
  exact_mod_cast this

/-- The setting. "Let `p_1, …, p_r` be the antichain, from south-east to north-west" (here `p 0, …, p (r-1)`), the coordinates doubled; `piv` is the set of the
`p_i`. `We u` is `W(u)` and `So u` is `Σ(u)`, if they exist. -/
structure Setup (P piv : Finset Pt) (T : STree) (r : ℕ) (p : ℕ → Pt) (We So : Pt → Option Pt) : Prop where
  points : PointSet P
  search : T.IsSearch
  even : ∀ c ∈ P, Even c.1 ∧ Even c.2
  odd : ∀ c ∈ piv, Odd c.1 ∧ Odd c.2
  pos : ∀ u, IsTerminal P piv u → T.Mem u.1
  mem_piv : ∀ u, u ∈ piv ↔ ∃ i < r, p i = u
  order : ∀ i i', i < i' → i' < r → (p i').1 < (p i).1 ∧ (p i).2 < (p i').2
  west : ∀ u, IsWest P piv T u (We u)
  south : ∀ u, IsSouth P piv T u (So u)

variable {P piv : Finset Pt} {T : STree} {r : ℕ} {p : ℕ → Pt} {We So : Pt → Option Pt}

/-- "Let us say that `i` prefers west if `p_i ≤ W(u)` and `σ_i(W(u)) ≥ σ_i(Σ(u))`." -/
def Pref (P : Finset Pt) (p : ℕ → Pt) (We So : Pt → Option Pt) (u : Pt) (i : ℕ) : Prop :=
  ∃ w, We u = some w ∧ p i ≤ w ∧ sigO P (p i) (So u) ≤ sig P (p i) w

namespace Setup

variable (D : Setup P piv T r p We So)
include D

theorem order' {i i' : ℕ} (h : i ≤ i') (h' : i' < r) : (p i').1 ≤ (p i).1 ∧ (p i).2 ≤ (p i').2 := by
  rcases Nat.eq_or_lt_of_le h with rfl | h
  · exact ⟨le_rfl, le_rfl⟩
  · have := D.order i i' h h'; omega

/-- The pivots are an antichain. -/
theorem anti {i i' : ℕ} (h : i < r) (h' : i' < r) (hle : p i ≤ p i') : i = i' := by
  have h1 : (p i).1 ≤ (p i').1 ∧ (p i).2 ≤ (p i').2 := hle
  rcases lt_trichotomy i i' with c | c | c
  · have := D.order i i' c h'; omega
  · exact c
  · have := D.order i' i c h; omega

/-- "For fixed `u ∈ V` …, consider the sources `i` with `p_i ≤ u`. They form an interval." -/
theorem sources_interval {u : Pt} {i j k : ℕ} (h1 : i ≤ j) (h2 : j ≤ k) (hk : k < r) (hi : p i ≤ u) (hk' : p k ≤ u) : p j ≤ u := by
  have a1 : (p i).1 ≤ u.1 ∧ (p i).2 ≤ u.2 := hi
  have a2 : (p k).1 ≤ u.1 ∧ (p k).2 ≤ u.2 := hk'
  have a3 := D.order' h1 (by omega)
  have a4 := D.order' h2 hk
  exact show (p j).1 ≤ u.1 ∧ (p j).2 ≤ u.2 by omega

/-- "If `i` prefers west and `i < i'`, `p_{i'} ≤ u`, then `i'` prefers west, too: `p_{i'}` is further west than `p_i`, so `p_{i'} ≤ W(u)`, and if
`p_{i'} ≤ Σ(u)`, we use `lem:cut-monge`". Difference: none. -/
theorem prefers_later {u : Pt} {i i' : ℕ} (h : i ≤ i') (hi' : i' < r) (hu : p i' ≤ u) (hp : Pref P p We So u i) : Pref P p We So u i' := by
  obtain ⟨w, e, h1, h2⟩ := hp
  have hw := D.west u
  rw [e] at hw
  obtain ⟨-, w1, w2, -⟩ := hw
  have a1 : (p i).1 ≤ w.1 ∧ (p i).2 ≤ w.2 := h1
  have a2 : (p i').1 ≤ u.1 ∧ (p i').2 ≤ u.2 := hu
  have a3 := D.order' h hi'
  have h3 : p i' ≤ w := show (p i').1 ≤ w.1 ∧ (p i').2 ≤ w.2 by omega
  refine ⟨w, e, h3, ?_⟩
  have hs := D.south u
  cases es : So u with
  | none => exact bot_le
  | some s =>
    rw [es] at hs h2
    obtain ⟨-, s1, s2, -⟩ := hs
    simp only [sigO] at h2 ⊢
    by_cases h4 : p i' ≤ s
    · have a4 : (p i').1 ≤ s.1 ∧ (p i').2 ≤ s.2 := h4
      have h5 : p i ≤ s := show (p i).1 ≤ s.1 ∧ (p i).2 ≤ s.2 by omega
      rw [sig_eq h5, sig_eq h1, WithBot.coe_le_coe] at h2
      rw [sig_eq h4, sig_eq h3, WithBot.coe_le_coe]
      have := chain_monge P (p := p i) (p' := p i') (t := s) (v := w) a3.1 a3.2 (by omega) (by omega) h4 h1
      omega
    · unfold sig; rw [ite_eq_right h4]; exact bot_le

/-- "So there is a number `γ(u)` such that the *link* of `u` for `i` can be taken as `Σ(u)` for `i < γ(u)`, and as `W(u)` for `i ≥ γ(u)`." -/
theorem exists_gamma (u : Pt) : ∃ γ ≤ r, ∀ i < r, p i ≤ u → (γ ≤ i ↔ Pref P p We So u i) := by
  classical
  by_cases h : ∃ i, i < r ∧ p i ≤ u ∧ Pref P p We So u i
  · refine ⟨Nat.find h, (Nat.find_spec h).1.le, fun i hi hu => ⟨fun h' => D.prefers_later h' hi hu (Nat.find_spec h).2.2, fun h' => Nat.find_min' h ⟨hi, hu, h'⟩⟩⟩
  · exact ⟨r, le_rfl, fun i hi hu => ⟨fun h' => absurd hi (by omega), fun h' => absurd ⟨i, hi, hu, h'⟩ h⟩⟩

end Setup

end RangeLIS.PaperText
