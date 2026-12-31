import RangeLIS.PaperText.AStaticRestLinks

set_option linter.style.longLine false
set_option linter.unusedVariables false

/-!
# Appendix C of paper 1, "Recursion over the sources" and "Reading"

A node of the recursion belongs to the sources `lo, …, lo+n-1`; `F` is its list of free vertices, and `dir u` is the direction of a vertex that is not free
(`true`: west). `i₀ = lo + n/2` is "the first source of the second half".

* `one_half`             the three cases of the text: a vertex is free in one half only
* `NodeOK`, `Contract`   what holds at a node; what a contracted link is
* `exists_contract`      the contraction does not depend on the source
* `scores_from_candidates`  `σ_{i₀}` from the two candidates
* `Rec`, `read`          the stored tree and the reading
* `static_rest`          reading gives `ch(p_i, u)`; the depth, and the number of all free vertices
-/

namespace RangeLIS.PaperText

/-- `V` is finite. -/
theorem V_finite (P piv : Finset Pt) (T : STree) : (V P piv T).Finite := by
  classical
  refine (((piv ∪ (P ∪ P.image fun c => c - (1, 1))).biUnion fun t => (T.anc t.1).toFinset.image fun a => (a, t.2)).finite_toSet).subset ?_
  rintro ⟨a, k⟩ ⟨j, h1, h2⟩
  refine Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨(j, k), ?_, Finset.mem_image.2 ⟨a, List.mem_toFinset.2 h2, rfl⟩⟩)
  rcases h1 with h1 | h1 | ⟨c, hc, h1⟩
  · exact Finset.mem_union_left _ h1
  · exact Finset.mem_union_right _ (Finset.mem_union_left _ h1)
  · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨c, hc, h1.symm⟩))

namespace Setup

variable {P piv : Finset Pt} {T : STree} {r : ℕ} {p : ℕ → Pt} {We So : Pt → Option Pt} (D : Setup P piv T r p We So)

include D in
/-- **The three cases of the recursion.** "If `i₀` prefers west at `u`, then so do all later sources with `p_i ≤ u`." "If `p_{i₀} ≤ u` and `i₀` does not
prefer west, then the link is `Σ(u)` for the first half". "If `p_{i₀} ≰ u`, then `u` is too far west or too far south. In the first case `p_i ≰ u` for all
`i ≤ i₀`, in the second for all `i ≥ i₀`." Difference: none. -/
theorem one_half (u : Pt) {i₀ : ℕ} (h₀ : i₀ < r) :
    (p i₀ ≤ u → Pref P p We So u i₀ → ∀ i, i₀ ≤ i → i < r → p i ≤ u → Pref P p We So u i) ∧
    (p i₀ ≤ u → ¬ Pref P p We So u i₀ → ∀ i ≤ i₀, p i ≤ u → ¬ Pref P p We So u i) ∧
    (¬ p i₀ ≤ u → (u.1 < (p i₀).1 ∧ ∀ i ≤ i₀, ¬ p i ≤ u) ∨ (u.2 < (p i₀).2 ∧ ∀ i, i₀ ≤ i → i < r → ¬ p i ≤ u)) := by
  refine ⟨fun h1 h2 i h3 h4 h5 => D.prefers_later h3 h4 h5 h2, fun h1 h2 i h3 h4 h5 => h2 (D.prefers_later h3 h₀ h1 h5), fun h => ?_⟩
  have h' : ¬ ((p i₀).1 ≤ u.1 ∧ (p i₀).2 ≤ u.2) := h
  by_cases c : u.1 < (p i₀).1
  · refine Or.inl ⟨c, fun i hi h2 => ?_⟩
    have a1 : (p i).1 ≤ u.1 ∧ (p i).2 ≤ u.2 := h2
    have := D.order' hi h₀; omega
  · refine Or.inr ⟨by omega, fun i hi hr h2 => ?_⟩
    have a1 : (p i).1 ≤ u.1 ∧ (p i).2 ≤ u.2 := h2
    have := D.order' hi hr; omega

end Setup

variable (P piv : Finset Pt) (T : STree) (r : ℕ) (p : ℕ → Pt) (We So : Pt → Option Pt)

/-- `u` is free in the first half: `i₀` prefers west at `u`, or `p_{i₀} ≰ u` and `u` is too far south. Otherwise it is free in the second half. -/
def GoesFirst (i₀ : ℕ) (u : Pt) : Prop := (p i₀ ≤ u ∧ Pref P p We So u i₀) ∨ (¬ p i₀ ≤ u ∧ ¬ u.1 < (p i₀).1)

/-- A node of the recursion with the sources `lo, …, lo+n-1`, the free vertices `F`, and the direction `dir u` of the others: for every source of the node
with `p_i ≤ u` this is the direction that it prefers. -/
structure NodeOK (lo n : ℕ) (F : Finset Pt) (dir : Pt → Bool) : Prop where
  pos : 1 ≤ n
  le : lo + n ≤ r
  fixed : ∀ u ∈ V P piv T, u ∉ P → u ∉ piv → u ∉ F → ∀ i, lo ≤ i → i < lo + n → p i ≤ u → (dir u = true ↔ Pref P p We So u i)

/-- `c u` is the contracted link of `u`, with its length: "it leads to another free vertex, to a pivot, or nowhere if `p_i ≰ u` for all `i` in question". For
every source of the node with `p_i ≤ u` its end `v` is free or `v = p_i`, and `σ_i(u)` is `σ_i(v)` plus the length. `c` does not depend on `i`. -/
def Contract (lo n : ℕ) (F : Finset Pt) (c : Pt → Pt × ℕ) : Prop := ∀ i, lo ≤ i → i < lo + n → ∀ u ∈ V P piv T, p i ≤ u →
  (c u).1 ∈ V P piv T ∧ p i ≤ (c u).1 ∧ ((c u).1 ∈ F ∨ (c u).1 = p i) ∧ (c u).1.1 + (c u).1.2 ≤ u.1 + u.2 ∧ ch P (p i) u = ch P (p i) (c u).1 + (c u).2

open Classical in
/-- Follow the fixed links until a free vertex or a pivot (at most `k` links). -/
noncomputable def follow (F : Finset Pt) (dir : Pt → Bool) : ℕ → Pt → Pt × ℕ
  | 0, u => (u, 0)
  | k + 1, u => if u ∈ F ∨ u ∈ piv then (u, 0) else
      ((follow F dir k (link P We So (dir u) u).1).1, (follow F dir k (link P We So (dir u) u).1).2 + (link P We So (dir u) u).2)

variable {P piv T r p We So} (D : Setup P piv T r p We So)

namespace Setup
include D

theorem follow_spec {lo n : ℕ} {F : Finset Pt} {dir : Pt → Bool} (hN : NodeOK P piv T r p We So lo n F dir) {i : ℕ} (h1 : lo ≤ i) (h2 : i < lo + n) :
    ∀ (k : ℕ) (u : Pt), u ∈ V P piv T → p i ≤ u → u.1 + u.2 - ((p i).1 + (p i).2) < k →
      let c := follow P piv We So F dir k u
      c.1 ∈ V P piv T ∧ p i ≤ c.1 ∧ (c.1 ∈ F ∨ c.1 = p i) ∧ c.1.1 + c.1.2 ≤ u.1 + u.2 ∧ ch P (p i) u = ch P (p i) c.1 + c.2
  | 0, u, hu, hp, hk => by have h' : (p i).1 ≤ u.1 ∧ (p i).2 ≤ u.2 := hp; push_cast at hk; omega
  | k + 1, u, hu, hp, hk => by
    have hr : i < r := h2.trans_le hN.le
    intro c
    by_cases hs : u ∈ F ∨ u ∈ piv
    · have e : c = (u, 0) := by simp only [c, follow]; rw [ite_eq_left hs]
      rw [e]
      refine ⟨hu, hp, hs.imp id fun h => ?_, le_rfl, by simp⟩
      obtain ⟨j, hj, e'⟩ := (D.mem_piv u).1 h
      rw [← e', D.anti hr hj (e' ▸ hp)]
    · push Not at hs
      have hne : u ≠ p i := fun h => hs.2 ((D.mem_piv u).2 ⟨i, hr, h.symm⟩)
      obtain ⟨a1, a2, a3, a4⟩ := D.link_spec hr hu hp hne (d := dir u) fun hP => hN.fixed u hu hP hs.2 hs.1 i h1 h2 hp
      obtain ⟨b1, b2, b3, b4, b5⟩ := follow_spec hN h1 h2 k _ a1 a2 (by push_cast at hk; omega)
      have e : c = ((follow P piv We So F dir k (link P We So (dir u) u).1).1,
          (follow P piv We So F dir k (link P We So (dir u) u).1).2 + (link P We So (dir u) u).2) := by
        simp only [c, follow]; rw [ite_eq_right (by tauto)]
      rw [e]
      exact ⟨b1, b2, b3, by simp only; omega, by simp only; push_cast; omega⟩

/-- "For each half we go through `F` once more and contract the links that are fixed, so that only links between free vertices remain." There is one contracted
link for all sources of the node. -/
theorem exists_contract {lo n : ℕ} {F : Finset Pt} {dir : Pt → Bool} (hN : NodeOK P piv T r p We So lo n F dir) : ∃ c, Contract P piv T p lo n F c := by
  refine ⟨fun u => follow P piv We So F dir ((Finset.range r).sup (fun i => (u.1 + u.2 - ((p i).1 + (p i).2)).toNat) + 1) u, fun i h1 h2 u hu hp => ?_⟩
  refine D.follow_spec hN h1 h2 _ u hu hp ?_
  have := Finset.le_sup (f := fun i => (u.1 + u.2 - ((p i).1 + (p i).2)).toNat) (Finset.mem_range.2 (h2.trans_le hN.le))
  push_cast
  omega

/-- "We go through `F` in the order of increasing coordinate sums and compute `σ_{i₀}` from the two candidates": for a free vertex `u` the score is the larger one of
the scores at the ends of the two contracted candidates plus their lengths (only those that are `≥ p_i` count), and these ends have smaller sums. -/
theorem scores_from_candidates {lo n : ℕ} {F : Finset Pt} {c : Pt → Pt × ℕ} (hc : Contract P piv T p lo n F c) {i : ℕ} (h1 : lo ≤ i) (h2 : i < lo + n)
    (h3 : i < r) {u : Pt} (hu : u ∈ V P piv T) (hP : u ∉ P) (hpiv : u ∉ piv) (hp : p i ≤ u) :
    IsGreatest {s | ∃ x, (We u = some x ∨ So u = some x) ∧ p i ≤ x ∧ ch P (p i) (c x).1 + (c x).2 = s} (ch P (p i) u) ∧
    ∀ x, (We u = some x ∨ So u = some x) → p i ≤ x → (c x).1.1 + (c x).1.2 < u.1 + u.2 := by
  have hW := D.west u
  have hS := D.south u
  have cand : ∀ x, (We u = some x ∨ So u = some x) → x ∈ V P piv T ∧ x ≤ u ∧ x.1 + x.2 < u.1 + u.2 := by
    rintro x (e | e)
    · rw [e] at hW; obtain ⟨a, b, d, -⟩ := hW
      exact ⟨a, show x.1 ≤ u.1 ∧ x.2 ≤ u.2 by omega, by omega⟩
    · rw [e] at hS; obtain ⟨a, b, d, -⟩ := hS
      exact ⟨a, show x.1 ≤ u.1 ∧ x.2 ≤ u.2 by omega, by omega⟩
  refine ⟨⟨?_, ?_⟩, fun x hx hpx => ?_⟩
  · classical
    have hne : u ≠ p i := fun h => hpiv ((D.mem_piv u).2 ⟨i, h3, h.symm⟩)
    obtain ⟨a1, a2, -, a4⟩ := D.link_spec h3 hu hp hne (d := decide (Pref P p We So u i)) fun _ => by simp
    have hx : We u = some (link P We So (decide (Pref P p We So u i)) u).1 ∨ So u = some (link P We So (decide (Pref P p We So u i)) u).1 := by
      by_cases hw : Pref P p We So u i
      · obtain ⟨w, ew, -⟩ := id hw
        left; simp [link, hP, hw, ew]
      · right
        cases es : So u with
        | some s => simp [link, hP, hw, es]
        | none =>
          have e : link P We So (decide (Pref P p We So u i)) u = (u, 0) := by simp [link, hP, hw, es]
          have := D.link_spec h3 hu hp hne (d := decide (Pref P p We So u i)) fun _ => by simp
          rw [e] at this
          exact absurd this.2.2.1 (lt_irrefl _)
    have h0 : (link P We So (decide (Pref P p We So u i)) u).2 = 0 := by unfold link; rw [ite_eq_right hP]; split_ifs <;> rfl
    exact ⟨_, hx, a2, by rw [← (hc i h1 h2 _ a1 a2).2.2.2.2, a4, h0]; simp⟩
  · rintro s ⟨x, hx, hpx, rfl⟩
    rw [← (hc i h1 h2 x (cand x hx).1 hpx).2.2.2.2]
    exact ch_mono P hpx (cand x hx).2.1
  · exact lt_of_le_of_lt (hc i h1 h2 x (cand x hx).1 hpx).2.2.2.1 (cand x hx).2.2

end Setup

end RangeLIS.PaperText
