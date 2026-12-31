module

public import RangeLIS.CubeOuter.LocalBasic

/-!
# Local events: one pivot on a best chain, `ThroughStmt`, `OnceStmt`, `WalkStmt`

**Proved here, with no hypotheses:** `throughStmt`, `onceStmt`, `walkStmt`.

For a pivot `p` with weight `W` let the *gap* at a column be the best value there minus the longest chain from `p`. It is never below `W`
(`throughStmt`), and `p` is on a best chain exactly where it is `W`. Between two columns the gap is at most the larger one of the two
(`no_peak`): a best chain for the middle column passes `p` above or below, and by uncrossing it does as well for one of the two sides. This is
`WavePass`, stated here for all integer thresholds instead of a finite set of rows.

* *Once.* So the columns where the gap is `W` are an interval.
* *Walk.* If the chain from `p` grew at a key between the two, then the value at the first such key grew, since `p` was on a best chain there.
  Otherwise the chain from `p` is the same before and after at all keys, and `no_peak` after the change says that a key in the middle
  can only grow if one of the two ends does.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter

open WaveLIS DirectLIS

namespace S6

variable {D : ℤ → ℤ} {X : Grid} {p : Point} {l r j j' j'' g₁ g₂ g₃ : ℤ}

/-- The gap of a pivot has no peak. -/
theorem no_peak (hX : Sorted X) (lp : l ≤ p.1) (pr : p.1 ≤ r) (pj : p.2 ≤ j) (jj : j ≤ j') (jk : j' ≤ j'')
    (b₁ : IsBest none D X l (r, j) g₁) (b₂ : IsBest none D X l (r, j') g₂) (b₃ : IsBest none D X l (r, j'') g₃) :
    g₂ - score X p (r, j') ≤ max (g₁ - score X p (r, j)) (g₃ - score X p (r, j'')) := by
  obtain ⟨i, w, e⟩ := b₂
  obtain ⟨C, hC, eC⟩ := realize hX (l, i) (r, j')
  have ij : i ≤ j' := w.1.2
  have d := one_path (p := p) hX hC eC ⟨lp.trans pr, ij⟩ ⟨pr, pj.trans jj⟩ lp
  rcases le_total (witness C (l, i) p.1).2 p.2 with y | y
  · obtain ⟨iu, b⟩ := d.1 y (r, j) ⟨le_rfl, jj⟩ ⟨pr, pj⟩
    have k := best_ge b₁ (i := i) iu.2
    unfold entry at *
    omega
  · obtain ⟨iv, b⟩ := d.2 y (r, j'') ⟨le_rfl, jk⟩ ⟨pr, pj.trans (jj.trans jk)⟩
    have k := best_ge b₃ (i := i) iv.2
    unfold entry at *
    omega

end S6

open S6

theorem throughStmt : ThroughStmt := by
  intro a D X p l r j W g _ hX lp pr pj ⟨i, w, e⟩ b
  have s := score_join hX (p := (l, i)) (u := p) (q := (r, j)) ⟨lp, w.1.2⟩ ⟨pr, pj⟩
  have k := best_ge b (i := i) (w.1.2.trans pj)
  unfold entry at *
  omega

theorem onceStmt : OnceStmt := by
  intro D X p l r W g hD hX lp pr b bW j j' j'' pj jj jk e e''
  have k := no_peak hX lp pr pj jj jk (b j) (b j') (b j'')
  have t := throughStmt none D X p l r j' W (g j') hD hX lp pr (pj.trans jj) bW (b j')
  omega

theorem walkStmt : WalkStmt := by
  intro S D lo hi z p l r W s e j o g g' hD h b lp pr ps bW hs he sc sS eS jS sj je c
  have hlo := sorted_lo h
  by_cases some : ∃ t ∈ S, s ≤ t ∧ t ≤ e ∧ ∃ I ∈ o, I.At t
  · right; right
    obtain ⟨u, uS, su, ue, ou⟩ := some
    classical
    let F := S.filter fun t => s ≤ t ∧ ∃ I ∈ o, I.At t
    have ne : F.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨uS, su, ou⟩⟩
    obtain ⟨tS, st, ot⟩ := Finset.mem_filter.mp (F.min'_mem ne)
    have te : F.min' ne ≤ e := (F.min'_le u (Finset.mem_filter.mpr ⟨uS, su, ou⟩)).trans ue
    refine ⟨F.min' ne, tS, st, te, ot, fun t' tS' st' ot' => F.min'_le t' (Finset.mem_filter.mpr ⟨tS', st', ot'⟩), ?_⟩
    have hit := onceStmt D lo p l r W g hD hlo lp pr (fun j => (b j).1) bW s _ e ps st te hs he
    have gain := sc _ st te
    rw [bump, ite_eq_left ot] at gain
    obtain ⟨i, w, ei⟩ := bW
    have join := score_join h.sorted (p := (l, i)) (u := p) (q := (r, F.min' ne)) ⟨lp, w.1.2⟩ ⟨pr, ps.trans st⟩
    have k := best_ge (b (F.min' ne)).2 (i := i) (w.1.2.trans (ps.trans st))
    have m := lo_le h (l, i) p
    unfold entry at *
    omega
  · push Not at some
    have zero : ∀ t ∈ S, s ≤ t → t ≤ e → score hi p (r, t) = score lo p (r, t) := by
      intro t tS st te
      have := sc t st te
      rwa [bump, ite_eq_right (by push Not; exact some t tS st te), add_zero] at this
    have hit := onceStmt D lo p l r W g hD hlo lp pr (fun j => (b j).1) bW s j e ps sj je hs he
    have k := S6.no_peak h.sorted lp pr ps sj je (b s).2 (b j).2 (b e).2
    have := zero s sS le_rfl (sj.trans je)
    have := zero j jS sj je
    have := zero e eS (sj.trans je) le_rfl
    omega

end DynLIS.CubeOuter
