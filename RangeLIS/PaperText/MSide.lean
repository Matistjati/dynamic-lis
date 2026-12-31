import RangeLIS.PaperText.AStaticRest

set_option linter.style.longLine false
set_option linter.unusedVariables false

/-!
# Appendix C of paper 1: the coordinates `4j` and `4j+2`, `lem:grid` for them, and `lem:side`

These are the statements of the text about the plane; no program is in this file. The same facts about the array of the program are in `MStaticGrid.lean` and `MStaticSide.lean`.

* `quad_rel`, `ch_quad`: "We replace every coordinate `j` of a point by `4j` and every coordinate `j` of a vertex by `4j+2`."
* `lem_grid_quad`: `lem:grid` in these coordinates. (`lem_grid` in `AGrid.lean` is for the coordinates `2j` and `2j+1`.) Both follow from `lem_grid_of`.
* `lem_side_a`, `lem_side_b`, `lem_side`.
-/

namespace RangeLIS.PaperText

/-! ### The coordinates -/

/-- A point in the new coordinates. -/
def quadP (c : Pt) : Pt := (4 * c.1, 4 * c.2)
/-- A vertex in the new coordinates. -/
def quadV (u : Pt) : Pt := (4 * u.1 + 2, 4 * u.2 + 2)

/-- "This does not change any of the relations `u<c`, `c≤v` and `u≤v` that define the scores. Now the pivots, the points `c` and the vertices `c-(1,1)` all have different positions and
different keys, and `p_i≤c` implies `p_i≤c-(1,1)` for all points `c`." Here for one vertex `u` and two points `c`, `d`. That two pivots or two points have different positions and keys is
the antichain and the point set. -/
theorem quad_rel (u v c d : Pt) : (quadV u ≪ quadP c ↔ u ≪ c) ∧ (quadP c ≤ quadV v ↔ c ≤ v) ∧ (quadV u ≤ quadV v ↔ u ≤ v) ∧
    ((quadV u).1 ≠ (quadP c).1 ∧ (quadV u).2 ≠ (quadP c).2) ∧ ((quadV u).1 ≠ (quadP c - (1, 1)).1 ∧ (quadV u).2 ≠ (quadP c - (1, 1)).2) ∧
    ((quadP d).1 ≠ (quadP c - (1, 1)).1 ∧ (quadP d).2 ≠ (quadP c - (1, 1)).2) ∧ (quadV u ≤ quadP c → quadV u ≤ quadP c - (1, 1)) := by
  have e1 : (quadP c - (1, 1)).1 = 4 * c.1 - 1 := rfl
  have e2 : (quadP c - (1, 1)).2 = 4 * c.2 - 1 := rfl
  simp only [plane_le_iff, SLt, e1, e2]
  simp only [quadP, quadV]
  omega

/-- So the scores between comparable vertices stay the same. -/
theorem ch_quad (P : Finset Pt) {u v : Pt} (h : u ≤ v) : ch (P.image quadP) (quadV u) (quadV v) = ch P u v := by
  rw [ch_eq _ h, ch_eq _ ((quad_rel u v u u).2.2.1.2 h)]
  have hinc : ∀ a b : Pt, quadP a ≪ quadP b ↔ a ≪ b := fun a b => by simp only [SLt, quadP]; omega
  congr 1
  apply le_antisymm
  · obtain ⟨s, hs, hl⟩ := (ch_isGreatest (P.image quadP) (quadV u) (quadV v)).1
    rw [← hl]
    have hex : ∀ s : List Pt, (∀ c ∈ s, c ∈ P.image quadP) → ∃ t : List Pt, (∀ c ∈ t, c ∈ P) ∧ t.map quadP = s := by
      intro s
      induction s with
      | nil => exact fun _ => ⟨[], by simp, rfl⟩
      | cons a s ih =>
        intro h
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 (h a List.mem_cons_self)
        obtain ⟨t, ht, rfl⟩ := ih fun c hc => h c (List.mem_cons_of_mem _ hc)
        exact ⟨b :: t, List.forall_mem_cons.2 ⟨hb, ht⟩, rfl⟩
    obtain ⟨t, ht, rfl⟩ := hex s fun c hc => (hs.mem c hc).1
    rw [List.length_map]
    refine (ch_isGreatest P u v).2 ⟨t, ⟨fun c hc => ?_, (List.pairwise_map.1 hs.inc).imp fun h => (hinc _ _).1 h⟩, rfl⟩
    obtain ⟨-, h2, h3⟩ := hs.mem _ (List.mem_map_of_mem hc)
    exact ⟨ht c hc, (quad_rel u v c c).1.1 h2, (quad_rel u v c c).2.1.1 h3⟩
  · obtain ⟨s, hs, hl⟩ := (ch_isGreatest P u v).1
    rw [← hl]
    refine (ch_isGreatest (P.image quadP) (quadV u) (quadV v)).2 ⟨s.map quadP, ⟨fun c hc => ?_, List.pairwise_map.2 (hs.inc.imp fun h => (hinc _ _).2 h)⟩, by rw [List.length_map]⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hc
    obtain ⟨h1, h2, h3⟩ := hs.mem a ha
    exact ⟨Finset.mem_image_of_mem _ h1, (quad_rel u v a a).1.2 h2, (quad_rel u v a a).2.1.2 h3⟩

/-! ### `lem:grid` -/

variable {P piv : Finset Pt} {T : STree}

/-- `lem:grid` for all coordinates in which "`p_i ≤ c` implies `p_i ≤ c-(1,1)` for all points `c`" (`hhead`). Nothing else about the coordinates is used. The proof is that of `lem_grid`. -/
theorem lem_grid_of (hT : T.IsSearch) (hhead : ∀ c ∈ P, ∀ p ∈ piv, p ≤ c → p ≤ c - (1, 1)) (hpos : ∀ u, IsTerminal P piv u → T.Mem u.1) (p : Pt) (hp : p ∈ piv) :
    (∀ u ∈ V P piv T, p ≤ u →
      (u = p → sig P p u = 0) ∧
      (u ∈ P → sig P p u = sig P p (u - (1, 1)) + 1) ∧
      (u ≠ p → u ∉ P → ∀ w s, IsWest P piv T u w → IsSouth P piv T u s → sig P p u = max (sigO P p w) (sigO P p s))) ∧
    ∀ u : Pt, p ≤ u → T.Mem u.1 →
      IsGreatest {v | ∃ j' ∈ T.anc u.1, j' ≤ u.1 ∧ ∃ k, IsGreatest {k | (j', k) ∈ V P piv T ∧ k ≤ u.2} k ∧ sig P p (j', k) = v} (sig P p u) := by
  refine ⟨fun u huV hpu => ⟨?_, fun hu => ?_, fun hne hnP w s hw hs => ?_⟩, fun u hpu hu => ⟨?_, ?_⟩⟩
  · rintro rfl
    rw [sig_eq le_rfl, ch_self]; rfl
  · have h4 := hhead u hu p hp hpu
    rw [sig_eq hpu, sig_eq h4, ch_point P hu h4]; rfl
  · obtain ⟨j, hj, hj'⟩ := huV
    apply le_antisymm
    · obtain ⟨q, j', e1, e2, e3, e4, e5, e6, e7, e8⟩ := grid_step hT hpos hp hpu (T.mem_of_mem_anc hj')
      have hqu : q ≠ u := by rintro rfl; exact e3.elim hne hnP
      have e2' : q.1 ≤ u.1 ∧ q.2 ≤ u.2 := e2
      -- every vertex of `V` to the west of `u` that is `≥ q` is `≤ W(u)`
      have west : ∀ a, q.1 ≤ a → a < u.1 → (a, u.2) ∈ V P piv T → sig P p u ≤ sigO P p w := by
        intro a h1 h2 h3
        rcases w with _ | w
        · exact absurd h2 (hw _ h3 rfl)
        · have h4 : a ≤ w.1 := hw.2.2.2 _ h3 rfl h2
          have h5 := hw.2.1
          have h6 : w ≤ u := show w.1 ≤ u.1 ∧ w.2 ≤ u.2 by have := hw.2.2.1; omega
          exact (e8 w (show q.1 ≤ w.1 ∧ q.2 ≤ w.2 by omega) h6).ge
      rcases e6.lt_or_eq with c | c
      · exact le_max_of_le_left (west j' e5 c ⟨j, hj, T.anc_subset hT hj' e4⟩)
      · rcases e2'.2.lt_or_eq with c' | c'
        · refine le_max_of_le_right ?_
          subst c
          rcases s with _ | s
          · exact absurd c' (hs (u.1, q.2) e7 rfl)
          · have h4 : q.2 ≤ s.2 := hs.2.2.2 (u.1, q.2) e7 rfl c'
            have h5 := hs.2.1
            have h6 : s ≤ u := show s.1 ≤ u.1 ∧ s.2 ≤ u.2 by have := hs.2.2.1; omega
            exact (e8 s (show q.1 ≤ s.1 ∧ q.2 ≤ s.2 by omega) h6).ge
        · have h1 : q.1 < u.1 := lt_of_le_of_ne e2'.1 fun h => hqu (Prod.ext h c')
          refine le_max_of_le_left (west q.1 le_rfl h1 ?_)
          rw [← c']
          exact terminal_mem_V hT hpos e1
    · refine max_le ?_ ?_
      · rcases w with _ | w
        · exact bot_le
        · exact sig_mono (show w.1 ≤ u.1 ∧ w.2 ≤ u.2 by have := hw.2.1; have := hw.2.2.1; omega)
      · rcases s with _ | s
        · exact bot_le
        · exact sig_mono (show s.1 ≤ u.1 ∧ s.2 ≤ u.2 by have := hs.2.1; have := hs.2.2.1; omega)
  · obtain ⟨q, j', e1, e2, e3, e4, e5, e6, e7, e8⟩ := grid_step hT hpos hp hpu hu
    have e2' : q.1 ≤ u.1 ∧ q.2 ≤ u.2 := e2
    obtain ⟨k, hk, hk'⟩ := exists_isGreatest_int (S := {k | (j', k) ∈ V P piv T ∧ k ≤ u.2}) (a := q.2) (b := u.2) ⟨e7, e2'.2⟩ fun x hx => hx.2
    exact ⟨j', e4, e6, k, ⟨hk, hk'⟩, e8 _ (show q.1 ≤ j' ∧ q.2 ≤ k from ⟨e5, hk' ⟨e7, e2'.2⟩⟩) (show j' ≤ u.1 ∧ k ≤ u.2 from ⟨e6, hk.2⟩)⟩
  · rintro v ⟨j', -, h2, k, hk, rfl⟩
    exact sig_mono (show j' ≤ u.1 ∧ k ≤ u.2 from ⟨h2, hk.1.2⟩)

/-- The setting of the section with the new coordinates. "Let `p_1, …, p_r` be the antichain, from south-east to north-west" (here `p 0, …, p (r-1)`); `piv` is the set of the `p_i`;
`P` is the set of points; `T` is the "balanced binary search tree over all possible positions"; `We u` is `W(u)` and `So u` is `Σ(u)`, and `none` if there is no such element. -/
structure Setting (P piv : Finset Pt) (T : STree) (r : ℕ) (p : ℕ → Pt) (We So : Pt → Option Pt) : Prop where
  points : PointSet P
  search : T.IsSearch
  coordP : ∀ c ∈ P, c.1 % 4 = 0 ∧ c.2 % 4 = 0
  coordV : ∀ c ∈ piv, c.1 % 4 = 2 ∧ c.2 % 4 = 2
  pos : ∀ u, IsTerminal P piv u → T.Mem u.1
  mem_piv : ∀ u, u ∈ piv ↔ ∃ i < r, p i = u
  order : ∀ i i', i < i' → i' < r → (p i').1 < (p i).1 ∧ (p i).2 < (p i').2
  west : ∀ u, IsWest P piv T u (We u)
  south : ∀ u, IsSouth P piv T u (So u)

variable {r : ℕ} {p : ℕ → Pt} {We So : Pt → Option Pt}

/-- **`lem:grid`** in the coordinates `4j`, `4j+2`. "Let `u ∈ V` and `u ≥ p_i`. If `u = p_i`, then `σ_i(u) = 0`. If `u` is a point, then `σ_i(u) = σ_i(u-(1,1)) + 1`. Otherwise
`σ_i(u) = max(σ_i(W(u)), σ_i(Σ(u)))`. For any vertex `u ≥ p_i`, `σ_i(u)` is the largest `σ_i(j',k)` over the positions `j' ≤ u₁` in `anc(u₁)`, where `k` is the largest key `≤ u₂` with
`(j',k) ∈ V`." Difference: none; `σ` of an element that does not exist is `-∞`, and positions `j'` without such a `k` are skipped. -/
theorem lem_grid_quad (D : Setting P piv T r p We So) {i : ℕ} (hi : i < r) :
    (∀ u ∈ V P piv T, p i ≤ u →
      (u = p i → sig P (p i) u = 0) ∧
      (u ∈ P → sig P (p i) u = sig P (p i) (u - (1, 1)) + 1) ∧
      (u ≠ p i → u ∉ P → sig P (p i) u = max (sigO P (p i) (We u)) (sigO P (p i) (So u)))) ∧
    ∀ u : Pt, p i ≤ u → T.Mem u.1 →
      IsGreatest {v | ∃ j' ∈ T.anc u.1, j' ≤ u.1 ∧ ∃ k, IsGreatest {k | (j', k) ∈ V P piv T ∧ k ≤ u.2} k ∧ sig P (p i) (j', k) = v} (sig P (p i) u) := by
  have h := lem_grid_of (P := P) D.search (fun c hc q hq hle => by
    have h1 := D.coordP c hc
    have h2 := D.coordV q hq
    have h3 : q.1 ≤ c.1 ∧ q.2 ≤ c.2 := hle
    exact show q.1 ≤ c.1 - 1 ∧ q.2 ≤ c.2 - 1 by omega) D.pos (p i) ((D.mem_piv _).2 ⟨i, hi, rfl⟩)
  exact ⟨fun u hu hp => ⟨(h.1 u hu hp).1, (h.1 u hu hp).2.1, fun h1 h2 => (h.1 u hu hp).2.2 h1 h2 _ _ (D.west u) (D.south u)⟩, h.2⟩

/-! ### `lem:side` -/

/-- "We say that the source `i` *prefers west* at `u` if (i) `W(u)` exists and its position is at least that of `p_i`, and (ii) `Σ(u)` does not exist, or its key is less than that of `p_i`,
or `σ_i(W(u)) ≥ σ_i(Σ(u))`." "This is also defined if `p_i ≰ u`." -/
def PrefersWest (P : Finset Pt) (p : ℕ → Pt) (We So : Pt → Option Pt) (u : Pt) (i : ℕ) : Prop :=
  ∃ w, We u = some w ∧ (p i).1 ≤ w.1 ∧ (So u = none ∨ ∃ s, So u = some s ∧ (s.2 < (p i).2 ∨ sig P (p i) s ≤ sig P (p i) w))

/-- "The two scores are compared only if `p_i ≤ W(u)` and `p_i ≤ Σ(u)`: if (i) holds and the key of `Σ(u)` is at least that of `p_i`, then `W(u)` has the larger key `u₂`, and `Σ(u)` has the
larger position `u₁`." -/
theorem prefers_compared (D : Setting P piv T r p We So) {u w s q : Pt} (ew : We u = some w) (es : So u = some s) (h1 : q.1 ≤ w.1) (h2 : q.2 ≤ s.2) : q ≤ w ∧ q ≤ s := by
  have hw := D.west u
  have hs := D.south u
  rw [ew] at hw; rw [es] at hs
  obtain ⟨-, w1, w2, -⟩ := hw
  obtain ⟨-, s1, s2, -⟩ := hs
  exact ⟨show q.1 ≤ w.1 ∧ q.2 ≤ w.2 by omega, show q.1 ≤ s.1 ∧ q.2 ≤ s.2 by omega⟩

/-- **`lem:side` (a).** "If `i` prefers west at `u`, then so does every `i' > i`." Difference: none; it is not used that `u ∈ V` is neither a pivot nor a point. -/
theorem lem_side_a (D : Setting P piv T r p We So) {u : Pt} {i i' : ℕ} (h : i < i') (hi' : i' < r) (hp : PrefersWest P p We So u i) : PrefersWest P p We So u i' := by
  obtain ⟨w, ew, h1, h2⟩ := hp
  obtain ⟨a1, a2⟩ := D.order i i' h hi'
  refine ⟨w, ew, by omega, h2.imp id ?_⟩
  rintro ⟨s, es, h3⟩
  refine ⟨s, es, or_iff_not_imp_left.2 fun h4 => ?_⟩
  obtain ⟨b1, b2⟩ := prefers_compared D ew es h1 (by omega)
  obtain ⟨c1, c2⟩ := prefers_compared D (q := p i') ew es (by omega) (by omega)
  have hw := D.west u
  have hs := D.south u
  rw [ew] at hw; rw [es] at hs
  obtain ⟨-, w1, w2, -⟩ := hw
  obtain ⟨-, s1, s2, -⟩ := hs
  have h5 := h3.resolve_left (by omega)
  rw [sig_eq b1, sig_eq b2, WithBot.coe_le_coe] at h5
  rw [sig_eq c1, sig_eq c2, WithBot.coe_le_coe]
  have := chain_monge P (p := p i) (p' := p i') (t := s) (v := w) a1.le a2.le (by omega) (by omega) c2 b1
  omega

/-- **`lem:side` (b).** "Let `u ∈ V` be neither a pivot nor a point. … Let `p_i ≤ u`. If `i` prefers west at `u`, then `p_i ≤ W(u)` and `σ_i(u) = σ_i(W(u))`. Otherwise `p_i ≤ Σ(u)` and
`σ_i(u) = σ_i(Σ(u))`." Difference: none; that `W(u)` or `Σ(u)` exists is part of the claim. -/
theorem lem_side_b (D : Setting P piv T r p We So) {u : Pt} (hu : u ∈ V P piv T) (hpiv : u ∉ piv) (hP : u ∉ P) {i : ℕ} (hi : i < r) (h : p i ≤ u) :
    (PrefersWest P p We So u i → ∃ w, We u = some w ∧ p i ≤ w ∧ sig P (p i) u = sig P (p i) w) ∧
    (¬ PrefersWest P p We So u i → ∃ s, So u = some s ∧ p i ≤ s ∧ sig P (p i) u = sig P (p i) s) := by
  have g := ((lem_grid_quad D hi).1 u hu h).2.2 (fun e => hpiv ((D.mem_piv u).2 ⟨i, hi, e.symm⟩)) hP
  have hc := sig_eq (P := P) h
  have real : ∀ {v}, sig P (p i) u = sig P (p i) v → p i ≤ v := fun {v} e => by
    by_contra h'
    rw [hc] at e; unfold sig at e; rw [ite_eq_right h'] at e
    exact WithBot.coe_ne_bot e
  constructor
  · rintro ⟨w, ew, h1, h2⟩
    have hw := D.west u
    rw [ew] at hw
    have hle : p i ≤ w := show (p i).1 ≤ w.1 ∧ (p i).2 ≤ w.2 by have h3 : (p i).2 ≤ u.2 := h.2; have := hw.2.1; omega
    refine ⟨w, ew, hle, g.trans ?_⟩
    rw [ew]
    refine max_eq_left ?_
    rcases h2 with h2 | ⟨s, es, h2 | h2⟩
    · rw [h2]; exact bot_le
    · rw [es]; simp only [sigO]
      unfold sig; rw [ite_eq_right fun h' : p i ≤ s => absurd h'.2 (not_le.2 h2)]; exact bot_le
    · rw [es]; exact h2
  · intro hn
    rcases max_choice (sigO P (p i) (We u)) (sigO P (p i) (So u)) with e | e
    · exfalso
      have e1 := g.trans e
      cases ew : We u with
      | none => rw [ew, hc] at e1; exact WithBot.coe_ne_bot e1
      | some w =>
        rw [ew] at e1
        have hle := real e1
        refine hn ⟨w, ew, hle.1, ?_⟩
        cases es : So u with
        | none => exact .inl rfl
        | some s =>
          refine .inr ⟨s, rfl, .inr ?_⟩
          have h3 := e ▸ le_max_right (sigO P (p i) (We u)) (sigO P (p i) (So u))
          rwa [ew, es] at h3
    · have e1 := g.trans e
      cases es : So u with
      | none => rw [es, hc] at e1; exact absurd e1 WithBot.coe_ne_bot
      | some s => rw [es] at e1; exact ⟨s, rfl, real e1, e1⟩

/-- **`lem:side`**, both parts. -/
theorem lem_side (D : Setting P piv T r p We So) {u : Pt} (hu : u ∈ V P piv T) (hpiv : u ∉ piv) (hP : u ∉ P) :
    (∀ i i', i < i' → i' < r → PrefersWest P p We So u i → PrefersWest P p We So u i') ∧
    ∀ i < r, p i ≤ u →
      (PrefersWest P p We So u i → ∃ w, We u = some w ∧ p i ≤ w ∧ sig P (p i) u = sig P (p i) w) ∧
      (¬ PrefersWest P p We So u i → ∃ s, So u = some s ∧ p i ≤ s ∧ sig P (p i) u = sig P (p i) s) :=
  ⟨fun _ _ h h' => lem_side_a D h h', fun _ hi h => lem_side_b D hu hpiv hP hi h⟩

/-- "So there is one place in the order of the sources where `u` changes from `Σ(u)` to `W(u)`." -/
theorem side_place (D : Setting P piv T r p We So) (u : Pt) : ∃ g ≤ r, ∀ i < r, (g ≤ i ↔ PrefersWest P p We So u i) := by
  classical
  by_cases h : ∃ i, i < r ∧ PrefersWest P p We So u i
  · refine ⟨Nat.find h, (Nat.find_spec h).1.le, fun i hi => ⟨fun h' => ?_, fun h' => Nat.find_min' h ⟨hi, h'⟩⟩⟩
    rcases h'.eq_or_lt with e | e
    · rw [← e]; exact (Nat.find_spec h).2
    · exact lem_side_a D e hi (Nat.find_spec h).2
  · exact ⟨r, le_rfl, fun i hi => ⟨fun h' => absurd hi (by omega), fun h' => absurd ⟨i, hi, h'⟩ h⟩⟩

end RangeLIS.PaperText
