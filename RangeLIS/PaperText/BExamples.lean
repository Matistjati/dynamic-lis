import RangeLIS.PaperText.BStepMain
import RangeLIS.PaperText.BRounds
import RangeLIS.PaperText.BScreen
import RangeLIS.PaperText.BBack

set_option linter.style.longLine false

/-!
# The conditions of the lemmas can hold

A node with 2 edits over an array of length 5, an ordered list of two different requests (one with two runs), and an ordered list of four asks, two for
each request. With `exView_ok` (BDefs) these satisfy the hypotheses of lem:order, lem:neighbour, lem:test, lem:screen, lem:rounds, lem:gain-runs, lem:step,
lem:back and thm:contract.
-/

namespace RangeLIS.PaperText.B

open RangeLIS.Corridor RangeLIS.Corridor.Alg Steps V7

/-- `editedStmt` of the library with the exact number of edits. -/
theorem exists_edited (a : RangeLIS.Arr) (ch : List (ℕ × Option ℤ)) (hn : (ch.map Prod.fst).Nodup) (hl : ∀ c ∈ ch, c.1 < a.length) :
    ∃ (j : ℕ) (b : Blk (j + 1)) (v : Alg.View), Is a.length (j + 1) b v ∧ v.d = (ch.flatMap (chgOf a)).length := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := buildK_spec (by omega : 1 ≤ 2) a
  generalize (buildK 2 a).val = S at *
  have hlen : (opsApply a ch).length = a.length := length_opsApply a ch
  obtain ⟨v, g1, -, -, -, g6⟩ := put_is h4 h5 (o := 0) (cs := srtChgs a ch)
    ((srt_sorted a ch).imp fun h => by simp only [LeafLe]; omega)
    (fun c hc => ⟨Nat.zero_le _, by rw [h4.cnt, h6, Nat.zero_add]; exact leaf_lt a ch c hc⟩)
    (by rw [h6]; exact fit_gaps (good_srt a ch) (srt a) 0)
    (by rw [h6, newW_eq a hn hl, ← hlen]; exact grid_wordOf _)
  exact ⟨S.j, _, v, g1, by rw [g6, (srt_perm a ch).length_eq]⟩

/-- The array `4 1 _ 3 _`, where the entry `4` goes and an entry `2` comes: a node with `d = 2`. -/
theorem ex_node : ∃ (j : ℕ) (b : Blk (j + 1)) (v : Alg.View), Is 5 (j + 1) b v ∧ v.d = 2 := by
  obtain ⟨j, b, v, h, hd⟩ := exists_edited [some 4, some 1, none, some 3, none] [(0, none), (2, some 2)] (by decide) (by decide)
  exact ⟨j, b, v, h, by rw [hd]; simp [chgOf, get]⟩

/-- Two requests: `X = [0,1]`, `Z = [1,2]`, `y = 3`, `δ = 0`; and `X = [1,3]`, `Z = [3,5]`, `y = 5`, `δ(3) = 1`, `δ(4) = δ(5) = 0`. -/
def exReqs : List Req := [⟨⟨0, 1, 1, 2⟩, 3, [⟨1, 2, 0⟩]⟩, ⟨⟨1, 3, 3, 5⟩, 5, [⟨3, 3, 1⟩, ⟨4, 5, 0⟩]⟩]
theorem exReqs_ok : (∀ q ∈ exReqs, ReqOK 5 q) ∧ OrderedBoxes (exReqs.map Req.box) := by
  constructor
  · intro q hq
    simp only [exReqs, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> simp [ReqOK, Box.Good, Covers]
  · simp [OrderedBoxes, exReqs, Box.Before]

/-- Four asks: both requests, with two starts each. -/
def exAsks : List (Req × ℕ) := [(exReqs[0], 0), (exReqs[0], 1), (exReqs[1], 1), (exReqs[1], 3)]
theorem exAsks_ok : (∀ a ∈ exAsks, AskIn 5 a) ∧ OrderedAsks exAsks := by
  constructor
  · intro a ha
    simp only [exAsks, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> simp [AskIn, exReqs, ReqOK, Box.Good, Covers]
  · simp [OrderedAsks, exAsks, exReqs, Box.Before]

/-- The hypotheses of the lemmas about a node hold together. -/
example : ∃ (j : ℕ) (b : Blk (j + 1)) (v : Alg.View), Is 5 (j + 1) b v ∧ 1 ≤ v.d ∧
    (∀ q ∈ exReqs.map Req.box, q.Good ∧ q.z1 ≤ 5) ∧ OrderedBoxes (exReqs.map Req.box) ∧ ∀ q ∈ exReqs, ReqOK 5 q := by
  obtain ⟨j, b, v, h, hd⟩ := ex_node
  exact ⟨j, b, v, h, by omega, fun q hq => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hq
    exact ⟨(exReqs_ok.1 a ha).1, (exReqs_ok.1 a ha).2.1.trans (exReqs_ok.1 a ha).2.2.1⟩, exReqs_ok.2, exReqs_ok.1⟩

/-- Two middle asks as in lem:step: the first and the last ask of `exAsks`, when the path of the second ask is known. -/
example (rev : Bool) : ∃ m m' : MidAsk, m.OK 5 exView rev ∧ m'.OK 5 exView rev ∧ [m, m'].IsChain (MidAsk.Before exView) := by
  obtain ⟨p, hp⟩ := (canonical_exists (rev := rev) exView_ok (exAsks_ok.1 exAsks[1] (List.getElem_mem (by decide)))).1
  have h1 := mid_of_neighbour (exView_ok.good rev) exAsks_ok.2 exAsks_ok.1 (i := 0) (by decide) (.inl rfl) (.inr ⟨1, by decide, by decide, hp⟩)
  have h2 := mid_of_neighbour (exView_ok.good rev) exAsks_ok.2 exAsks_ok.1 (i := 3) (by decide) (.inr ⟨1, by decide, hp⟩) (.inl rfl)
  exact ⟨_, _, h1.1, h2.1, by
    simpa using mids_before exView_ok exAsks_ok.2 exAsks_ok.1 (i := 0) (i' := 3) (c := 1) (c' := 1) (by decide) le_rfl (by decide) (by decide) hp hp⟩

/-- The same at a node with `d = 2`, in the form of `step_text`: two middle asks, the places `0` and `3` of `exAsks`. -/
example (rev : Bool) : ∃ (j : ℕ) (b : Blk (j + 1)) (v : Alg.View) (gs : List (Fin exAsks.length × (ℕ → ℕ) × (ℕ → ℕ))), Is 5 (j + 1) b v ∧ gs.length = 2 ∧
    (∀ g ∈ gs, (g.2.1 = (fun _ => 0) ∨ ∃ (c : ℕ) (hc : c < g.1), CanP 5 v rev (exAsks[c]'(hc.trans g.1.2)) g.2.1) ∧
      (g.2.2 = (fun _ => 5) ∨ ∃ (c : ℕ) (_ : g.1 < c) (hc : c < exAsks.length), CanP 5 v rev exAsks[c] g.2.2)) ∧
    gs.IsChain fun g g' => ∃ c c' : Fin exAsks.length, g.1 < c ∧ c ≤ c' ∧ c' < g'.1 ∧ CanP 5 v rev exAsks[c] g.2.2 ∧ CanP 5 v rev exAsks[c'] g'.2.1 := by
  obtain ⟨j, b, v, h, -⟩ := ex_node
  obtain ⟨p, hp⟩ := (canonical_exists (rev := rev) (nodeOK_of_is h) (exAsks_ok.1 exAsks[1] (List.getElem_mem (by decide)))).1
  refine ⟨j, b, v, [(⟨0, by decide⟩, fun _ => 0, p), (⟨3, by decide⟩, p, fun _ => 5)], h, rfl, fun g hg => ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact ⟨.inl rfl, .inr ⟨1, Nat.zero_lt_one, by decide, hp⟩⟩
    · exact ⟨.inr ⟨1, (by decide : 1 < 3), hp⟩, .inl rfl⟩
  · exact .cons_cons ⟨⟨1, by decide⟩, ⟨1, by decide⟩, Fin.mk_lt_mk.2 (by decide), le_rfl, Fin.mk_lt_mk.2 (by decide), hp, hp⟩ (.singleton _)

/-- lem:conversion: the least best ends `ζ*(x)`, `ζ*(x')` exist for all starts up to `y`. -/
example (u w : Word) {x y : ℕ} (h : x ≤ y) : ∃ ζ, LeastBest (Set.Icc x y) (G u w y x) ζ := by
  obtain ⟨ζ, hζ⟩ := exists_isLeast (G u w y x) h
  exact ⟨ζ, leastBest_iff.2 hζ⟩

end RangeLIS.PaperText.B
