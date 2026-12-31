import RangeLIS.PaperText.FUse
import RangeLIS.PaperText.FOuter

/-!
# The low rectangles, the high rectangles and the routes of the outer level together

a section of an earlier version of the text: "all high rectangles are good at all dates while they are in use.  If all these rectangles are good, then
all answers are right."

`below_right`: with high probability the reads of the low and of the high rectangles and all routes are right, on the true history.
Not here: the outer leaves (`leaf_right`), the shape of a low rectangle (`low_shape`) and the induction over the answers (`all_right`), all in `FAnswers.lean`.
No theorem of the F-files defines the assembled algorithm (outer lookup, epochs, the file of lem:file as a `World`).
-/

namespace RangeLIS.PaperText.Below
open Finset

variable {Q : ℕ} {χ : Fin Q → ℕ} {P : Finset Pt} {es : List Ev} {X n : ℕ}

/-- The hypothesis of Lemma "Replay" holds for an epoch that begins after the events `p`. -/
theorem low_good {D : LowData} (hD : D.Ok) (hX : D.X = X) (hn : D.n = n) (h0 : 0 ≤ D.x₁) (h1 : D.z₂ ≤ n)
    (hG : GoodHist χ X n P es) (hG' : GoodHist χ X n (turn X n P) (es.map (Ev.turn X n))) {p s : List Ev}
    (he : es = p ++ s) : D.AllGood χ (D.start χ (runEv P p)) s := by
  refine LowData.allGood_of_hist hD hX hn h0 h1 hG hG' s p _ he ?_ ?_ rfl rfl ?_
  · exact LowData.renew_birth (st := ⟨runEv P p, D.fwd.start (runEv P p), D.bwd.start (turn D.X D.n (runEv P p)), [], []⟩)
      hD (RouteData.start_birth (LowData.fwd_ok hD) p) rfl
  · change D.bwd.BirthOk _ _ (D.bwd.start (turn D.X D.n (runEv P p)))
    rw [hX, hn, turn_run]
    exact RouteData.start_birth (LowData.bwd_ok hD) _
  · change turn D.X D.n (runEv P p) = _
    rw [hX, hn, turn_run]

theorem goodHist_take {p s : List Ev} (h : GoodHist χ X n P (p ++ s)) : GoodHist χ X n P p := by
  intro a b c he
  exact h a b (c ++ s) (by rw [he]; simp)

/-- **Low rectangles, high rectangles and routes together.**  The adversary is fixed before the random numbers.  With probability at least `1 - n^(-B)`
the following holds for the history of its first `t ≤ n^B` operations.  For every epoch, that is, for events `p` before its
start and `q` since then:
(low) for every low rectangle `D` of the epoch `LowQuery(x,z)` returns `T(x,z)`;
(high) for every high rectangle of a partition that was made at the start, with at most `V` events in it since then, the
best offer of the pivots of its layers is `T(x,z)`;
(routes) all profiles of every route that began then, in the grid or in the turned grid, are right.
The outer leaves are in `leaf_right`.  So the conditions of Lemmas "Bad ranks", "One pair", "All pairs", "Routes" and "Replay" hold where they are used. -/
theorem below_right {Op Ans : Type} (B n X : ℕ) (hn : 1 ≤ n) (hX : X ≤ 12 * n) (W : World Op Ans) (hW : W.Ok X)
    (adv : List Ans → Op) (t : ℕ) (ht : t ≤ n ^ B) :
    1 - (n : ℝ) ^ (-(B : ℝ)) ≤ Pr {χ : Omega (QQ B n) (bits n) | ∀ p q r, W.events adv t = p ++ q ++ r →
      (∀ D : LowData, D.Ok → D.X = X → D.n = n → 0 ≤ D.x₁ → D.z₂ ≤ n →
        ∀ x z, D.x₁ ≤ x → x < D.μ → D.μ ≤ z → z ≤ D.z₂ →
          (D.query (num χ) (D.run (num χ) (D.start (num χ) (runEv (W.pts W.init) p)) q) x z).1 =
            ((tr (runEv (W.pts W.init) (p ++ q)) 0 X x z : ℤ) : WithBot ℤ)) ∧
      (∀ (Pm V : ℕ) (η : Term), 1 ≤ V → η ∈ terms (runEv (W.pts W.init) p) 0 X Pm V 0 n → η.isHigh →
        inBox 0 X 0 n q ≤ V → ∀ x z, η.Mem (runEv (W.pts W.init) p) 0 X V x z →
          IsGreatest {o : ℕ | ∃ i, ∃ c ∈ layer (runEv (W.pts W.init) p) 0 X (η.x₁ (runEv (W.pts W.init) p) 0 X V)
              (η.z₂ (runEv (W.pts W.init) p) 0 X V) (num χ i), x ≤ c.2 ∧ c.2 ≤ z ∧
              o = ch (runEv (W.pts W.init) (p ++ q)) (0, x) c + ch (runEv (W.pts W.init) (p ++ q)) c (X, z)}
            (tr (runEv (W.pts W.init) (p ++ q)) 0 X x z)) ∧
      ∀ (r : ℕ) (D : RouteData r), D.Ok → D.InGrid X n →
        D.Right (D.run (num χ) (D.start (runEv (W.pts W.init) p)) q) ∧
        D.Right (D.run (num χ) (D.start (turn X n (runEv (W.pts W.init) p))) (q.map (Ev.turn X n)))} := by
  refine (lem_below_history B n X hn hX W hW adv t ht).trans (Pr_mono fun χ hχ => ?_)
  rw [Set.mem_ofPred_eq] at hχ ⊢
  obtain ⟨g1, g2⟩ := goodHist_of_use hχ
  obtain ⟨run, -, -⟩ := hW.hist (adv := adv) t
  intro p q r he
  rw [he] at g1 g2 run
  have run' := (okRun_append.1 run).1
  obtain ⟨r1, r2⟩ := okRun_append.1 run'
  have one : OneEach (runEv (W.pts W.init) p) := r1.one hW.one
  have h1 := goodHist_take g1
  have h2 : GoodHist (num χ) X n (turn X n (W.pts W.init)) ((p ++ q).map (Ev.turn X n)) :=
    goodHist_take (s := r.map (Ev.turn X n)) (by rw [← List.map_append]; exact g2)
  refine ⟨fun D hD hDX hDn k1 k2 x z x1 x2 x3 x4 => ?_, fun Pm V η hV hη hh hc x z hm => ?_, fun k D hD hg => ⟨?_, ?_⟩⟩
  · have := (lem_replay hD one r2 (low_good hD hDX hDn k1 k2 h1 h2 rfl) x1 x2 x3 x4).1
    rw [this, runEv_append, hDX]
  · exact eq_high_query (run'.one hW.one) hη hh (h1 p q [] (by simp) 0 X 0 n Pm V le_rfl (by positivity) le_rfl le_rfl
      (by positivity) le_rfl hV hc η hη) hm
  · exact (lem_route hD one r2 (RouteData.allGood_of_hist hD hg h1 q p _ rfl (RouteData.start_birth hD p) rfl)).2.1
  · refine (lem_route hD (turn_one one) (turn_okRun r2) ?_).2.1
    rw [turn_run]
    exact RouteData.allGood_of_hist hD hg h2 _ (p.map (Ev.turn X n)) _ (by rw [List.map_append])
      (RouteData.start_birth hD _) rfl

end RangeLIS.PaperText.Below
