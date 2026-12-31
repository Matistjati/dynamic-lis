import RangeLIS.PaperText.FFinal
import RangeLIS.PaperText.FSizes

/-!
# The outer leaves, the shape of a low rectangle, and "then all answers are right"

What is still missing between `below_right` (`FFinal.lean`) and the answers: the leaves of the outer level, the fact that a
low rectangle of the partition has the starts `x₁,…,μ-1` and the ends `μ,…,z₂`, and the induction over the run.
-/

namespace RangeLIS.PaperText.Below
open Finset

variable {Q : ℕ} {χ : Fin Q → ℕ} {P : Finset Pt} {es : List Ev} {X n : ℕ}

/-- **An outer leaf.**  a section of an earlier version of the text/a section of an earlier version of the text: a leaf `(α,β]` of the outer level is one small piece of all slots without inputs; it is built again after `S` events.
If all high rectangles are good while they are in use (`GoodHist`), the leaf was built after the events `p` with at most `2S²` points, and at most
`S` events were in it since then, then the pair `x ≤ z` is in exactly one term of the leaf, and if this term is a high rectangle, then its best offer
is `T(x,z)` (for a low rectangle and a leaf of the small piece see `lem_piece_f`).
Difference: only lem:piece (f) is stated here, not the program; its steps are in `lem_piece_time`. -/
theorem leaf_right (hP : OneEach P) (hr : OkRun P es) (hG : GoodHist χ X n P es) {p q r : List Ev} (he : es = p ++ q ++ r)
    {α β x z : ℤ} {S : ℕ} (h0 : 0 ≤ α) (hn : β ≤ n) (hS : 1 ≤ S) (few : (btw (runEv P p) (0, α) (X, β)).card ≤ 2 * S ^ 2)
    (life : inBox 0 X α β q ≤ S) (h1 : α ≤ x) (h2 : x ≤ z) (h3 : z ≤ β) :
    let pc : Piece := ⟨0, X, α, β, runEv P p, S⟩
    ∃! η, (η ∈ pc.terms ∧ η.Mem pc.P₀ pc.a pc.b pc.S x z) ∧ (η.isHigh →
      IsGreatest {o : ℕ | ∃ i, ∃ c ∈ pc.lay χ η i, x ≤ c.2 ∧ c.2 ≤ z ∧ o = ch (runEv P (p ++ q)) (0, x) c + ch (runEv P (p ++ q)) c (X, z)}
        (tr (runEv P (p ++ q)) 0 X x z)) := by
  intro pc
  rw [he] at hr
  have r1 := (okRun_append.1 hr).1
  have r2 := (okRun_append.1 r1).1
  exact lem_piece_f (pc := pc) ⟨by change (0 : ℤ) ≤ X; positivity, by change α ≤ β; omega, hS, r2.one hP, few⟩ (r1.one hP)
    (fun η hη => hG p q r he 0 X α β S S le_rfl (by positivity) le_rfl h0 (by omega) hn hS life η hη) h1 h2 h3

/-- An outer leaf has at most `P = S²` points when the partition is made, and an epoch has at most `E ≤ S²` events: at every date it has at most `2S²` points. -/
theorem leaf_few (q : List Ev) {a b α β : ℤ} {S : ℕ} (h : (btw P (a, α) (b, β)).card ≤ S ^ 2) (hq : q.length ≤ S ^ 2) :
    (btw (runEv P q) (a, α) (b, β)).card ≤ 2 * S ^ 2 := by
  have d := diff_card q P a b α β
  have l : (q.filter fun e => decide (e.InBox a b α β)).length ≤ q.length := List.length_filter_le _ _
  have s : btw (runEv P q) (a, α) (b, β) ⊆ btw P (a, α) (b, β) ∪ btw (runEv P q \ P) (a, α) (b, β) := by
    intro c hc
    have := mem_btw.1 hc
    rw [mem_union, mem_btw, mem_btw, mem_sdiff]; tauto
  have := (card_le_card s).trans (card_union_le _ _)
  omega

/-- **"If all these rectangles are good, then all answers are right"** (a section of an earlier version of the text), for the adaptive adversary, with the probability.
`alg χ os o` is the answer to the operation `o` after the operations `os` with the random numbers `χ`; `run χ t` is the run of the adversary against this procedure.
If the procedure is right on the true history whenever all high rectangles in use are good in both grids (`reads`), then with probability at least
`1 - n^(-B)` the run is the true history, so all answers are right.
Difference: the procedure is a variable.  That the procedure of the text fulfils `reads` is, piece by piece, `below_right`, `leaf_right` and `lem_piece_f`. -/
theorem all_right {Op Ans : Type} (B n X : ℕ) (hn : 1 ≤ n) (hX : X ≤ 12 * n) (W : World Op Ans) (hW : W.Ok X) (adv : List Ans → Op) (t : ℕ) (ht : t ≤ n ^ B)
    (alg : Omega (QQ B n) (bits n) → List Op → Op → Ans) (ops : ℕ → List Op) (o0 : ops 0 = []) (os : ∀ t, ops (t + 1) = ops t ++ [adv (W.hist adv t).2])
    (run : Omega (QQ B n) (bits n) → ℕ → List Op × List Ans) (h0 : ∀ χ, run χ 0 = ([], []))
    (hs : ∀ χ t, run χ (t + 1) = ((run χ t).1 ++ [adv (run χ t).2], (run χ t).2 ++ [alg χ (run χ t).1 (adv (run χ t).2)]))
    (reads : ∀ χ, GoodHist (num χ) X n (W.pts W.init) (W.events adv t) → GoodHist (num χ) X n (turn X n (W.pts W.init)) ((W.events adv t).map (Ev.turn X n)) →
      ∀ s < t, alg χ (ops s) (adv (W.hist adv s).2) = W.ans (W.hist adv s).1 (adv (W.hist adv s).2)) :
    1 - (n : ℝ) ^ (-(B : ℝ)) ≤ Pr {χ | ∀ s ≤ t, run χ s = (ops s, (W.hist adv s).2)} := by
  refine (lem_below_history B n X hn hX W hW adv t ht).trans (Pr_mono fun χ hχ => ?_)
  obtain ⟨g1, g2⟩ := goodHist_of_use (Set.mem_ofPred_eq ▸ hχ)
  exact right_answers W adv (alg χ) (run χ) (h0 χ) (hs χ) ops o0 os t (reads χ g1 g2)

/-- **The shape of a low rectangle** of a partition: its starts are `x₁,…,μ-1` and its ends are `μ,…,z₂`, with `x_- ≤ x₁ < μ ≤ z₂ ≤ x_+`.
a section of an earlier version of the text: "`x₁` is its smallest start and `z₂` its largest end".  Difference: none.
The sizes `S`, `G` and the divisions of the two routes are not a matter of the partition; with them it is a `LowData`: `low_data`. -/
theorem low_shape {P₀ : Finset Pt} {a b xm xp α β : ℤ} {Pm V : ℕ} (hV : 1 ≤ V) (hx : xm ≤ xp) (h : Term.low α β ∈ terms P₀ a b Pm V xm xp) :
    let η := Term.low α β
    xm ≤ η.x₁ P₀ a b V ∧ η.x₁ P₀ a b V < mid α β ∧ mid α β ≤ η.z₂ P₀ a b V ∧ η.z₂ P₀ a b V ≤ xp ∧
      (∀ x, x ∈ η.rows P₀ a b V ↔ η.x₁ P₀ a b V ≤ x ∧ x < mid α β) ∧ (∀ z, z ∈ η.ends P₀ a b V ↔ mid α β ≤ z ∧ z ≤ η.z₂ P₀ a b V) := by
  intro η
  obtain ⟨n1, n2⟩ := termsAux_nonempty hV _ xm xp hx η h
  obtain ⟨k1, k2⟩ := termsAux_range _ xm xp η h
  have a1 : η.x₁ P₀ a b V ∈ η.rows P₀ a b V := lo_mem n1
  have a2 : η.z₂ P₀ a b V ∈ η.ends P₀ a b V := hi_mem n2
  have b1 := a1; have b2 := a2
  simp only [η, Term.rows, Term.ends, mem_filter, mem_Ico, mem_Icc] at b1 b2
  have c1 : mid α β - 1 ∈ η.rows P₀ a b V := by
    simp only [η, Term.rows, mem_filter, mem_Ico]
    have := @tr_unit_start P₀ a b (mid α β - 1) (mid α β)
    rw [sub_add_cancel, tr_self] at this
    exact ⟨⟨by omega, by omega⟩, by omega⟩
  have c2 : mid α β ∈ η.ends P₀ a b V := by
    simp only [η, Term.ends, mem_filter, mem_Icc]
    exact ⟨⟨le_rfl, by omega⟩, by rw [tr_self]; omega⟩
  refine ⟨(k1 _ a1).1, b1.1.2, b2.1.1, (k2 _ a2).2, fun x => ⟨fun hx' => ?_, fun hx' => rows_conn hV η a1 c1 hx'.1 (by omega)⟩, fun z => ⟨fun hz => ?_, fun hz => ends_conn hV η c2 a2 hz.1 hz.2⟩⟩
  · have := hx'; simp only [η, Term.rows, mem_filter, mem_Ico] at this
    exact ⟨lo_le hx', this.1.2⟩
  · have := hz; simp only [η, Term.ends, mem_filter, mem_Icc] at this
    exact ⟨this.1.1, le_hi hz⟩

/-- **A low rectangle of the outer partition is a `LowData` with all its conditions**, for `1 ≤ G ≤ S/2` and with the division of `lem:tiling` for a single source in slot 0 as the path in both grids.
So `below_right` (LowQuery) speaks of every low rectangle and every pair `(x,z)` in it. -/
theorem low_data {P₀ : Finset Pt} {X n R S G Pm V : ℕ} {α β : ℤ} (hV : 1 ≤ V) (hS : 1 ≤ S) (hX : 1 ≤ X) (hG : 1 ≤ G) (hGS : 2 * G ≤ S)
    (h : Term.low α β ∈ terms P₀ 0 X Pm V 0 n) :
    ∃ D : LowData, D.Ok ∧ D.X = X ∧ D.n = n ∧ 0 ≤ D.x₁ ∧ D.z₂ ≤ n ∧ D.S = S ∧ D.G = G ∧ D.pathF = divide R S X {0} 0 ∧ D.pathB = divide R S X {0} 0 ∧
      ∀ x z, (Term.low α β).Mem P₀ 0 X V x z → D.x₁ ≤ x ∧ x < D.μ ∧ D.μ ≤ z ∧ z ≤ D.z₂ := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := low_shape hV (by positivity) h
  have hTr : ∀ t ∈ ({0} : Finset ℤ), 0 ≤ t ∧ t ≤ (X : ℤ) := by
    intro t ht; rw [mem_singleton] at ht; subst ht; exact ⟨le_rfl, by positivity⟩
  have hp : PathOk S (X : ℤ) 0 (divide R S X {0} 0) := divide_path hS (by positivity) hTr (mem_singleton_self 0)
  refine ⟨⟨X, n, (Term.low α β).x₁ P₀ 0 X V, mid α β, (Term.low α β).z₂ P₀ 0 X V, S, G, divide R S X {0} 0, divide R S X {0} 0⟩,
    ⟨⟨hG, hGS⟩, a2, a3, by change (0:ℤ) < X; exact_mod_cast hX, hp, hp⟩, rfl, rfl, a1, a4, rfl, rfl, rfl, rfl, fun x z m => ?_⟩
  have m1 := (a5 x).1 m.1
  have m2 := (a6 z).1 m.2.1
  exact ⟨m1.1, m1.2, m2.1, m2.2⟩

end RangeLIS.PaperText.Below
