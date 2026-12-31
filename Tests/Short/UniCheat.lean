import RangeLIS.Short.ShortUniformThe

/-!
# WARNING: what the theorems of the short proof do NOT say

`the_curve`, `the_below` and `the_above` say that a program is right and that the number of its *counted* steps is small.  A step is counted only where the text of the program counts it (`tick`).  Lean has no machine here, and it does not see work that a program does without counting it.

**What this file shows.**  `cheat` keeps the set of all points and computes every answer by brute force, over all subsets.  It counts nothing.  Still it fulfils the contract `OuterClaims`, and with it **the same statements, word for word**, as the real program `theOuter`: `cheat_curve` (thm:main), `cheat_below` (thm:below), `cheat_above` (thm:above-third), with the bounds for every tape and for the first `m` assignments (`Prompt`).  The clause for the space does not see it either: it counts array cells of the frame and one word for each counted step.  So these statements are worth as much as the count in the definition of the program.  A reader of `the_curve` has to read `theOuter` and all that it calls.

**What it does not show.**
* It does not show that `theOuter` hides work, and it is no error in a proof: all theorems here are true.
* It says nothing against the right answers: that part of the theorems needs no trust in the count.
* It is not a fast algorithm: on a real machine `cheat` takes exponential time.
* The file of the array, the mirror and the limits of the frame are counted in the usual way; the cheat is only inside of the group (`Outer`).
* The hole is not special to this proof: every statement about `Steps` has it (`COST_MODEL.md`), also `RangeLIS.Curve.curve_text`.

What helps against it: programs that look for work without a count, and readers.  Nothing imports this file.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Cheat

open RangeLIS.Short RangeLIS.Curve RangeLIS.Curve.Ind RangeLIS.Curve.Above
open RangeLIS.PaperText.Below (Ev tr runEv InGrid OkRun)

/-- **The cheating program**: it keeps the set of points; an answer is the length of a longest chain, by brute force over all subsets.  Nothing is counted. -/
def cheat : Outer where
  State := ℤ × Finset PaperText.Below.Pt
  birth sd _ Z := pure ((sd.X : ℤ), Z.toFinset)
  event s _ v := pure (s.1, v.app s.2)
  ask s x z := pure (tr s.2 0 s.1 x z : ℤ)

/-- Points stay in the grid. -/
theorem grid_run {X n : ℤ} : ∀ (es : List Ev) (P : Finset PaperText.Below.Pt), InGrid X n P → (∀ v ∈ es, v.InBox 0 X 0 n) → InGrid X n (runEv P es)
  | [], _, h, _ => h
  | v :: es, P, h, hv => by
    refine grid_run es (v.app P) (fun c hc => ?_) fun u hu => hv u (List.mem_cons_of_mem _ hu)
    have b := hv v List.mem_cons_self
    unfold PaperText.Below.Ev.InBox at b
    unfold PaperText.Below.Ev.app at hc
    split at hc
    · rcases Finset.mem_insert.1 hc with e | e
      · subst e; omega
      · exact h c e
    · exact h c (Finset.mem_of_mem_erase hc)

/-- The points of the whole grid at a date. -/
theorem pop_root (W : Truth) {b : ℕ} (h : W.Ok b) (D : ℕ) : (rootPlace W D).pop W D = runEv W.P (W.es.take D) := by
  have g := grid_run (W.es.take D) W.P h.inside.1 fun v hv => h.inside.2 v (List.mem_of_mem_take hv)
  show (runEv W.P (W.es.take D)).filter _ = _
  refine Finset.filter_eq_self.2 fun c hc => ?_
  have := g c hc
  show ((0 : ℤ) < c.1 ∧ c.1 ≤ (W.X : ℤ)) ∧ (0 : ℤ) < c.2 ∧ c.2 ≤ (W.n : ℤ)
  omega

/-- The state is the true set of points. -/
theorem state (W : Truth) {b : ℕ} (h : W.Ok b) (E k : ℕ) (hk : (k + 1) * E ≤ W.es.length) : ∀ i ≤ E,
    cheat.run W E k i = ((W.X : ℤ), runEv W.P (W.es.take (k * E + i)))
  | 0, _ => by
    show ((W.X : ℤ), (ptsOf W (rootPlace W (k * E)) (k * E)).toFinset) = _
    rw [Nat.add_zero, ← pop_root W h (k * E)]
    unfold ptsOf
    congr 1
    ext c
    simp [List.mem_mergeSort]
  | i + 1, hi => by
    rw [Nat.succ_mul] at hk
    have ih := state W h E k (by rw [Nat.succ_mul]; exact hk) i (by omega)
    have l : k * E + i < W.es.length := by omega
    have e : W.es[k * E + i]? = some W.es[k * E + i] := List.getElem?_eq_getElem l
    simp only [Outer.run, e, ih]
    rw [← Nat.add_assoc, List.take_succ_eq_append_getElem l]
    unfold runEv
    rw [List.foldl_append]
    rfl

/-- **The contract of the outermost program holds, with all costs `0`.** -/
theorem cheat_claims : OuterClaims fun _ => cheat := fun b => ⟨0, fun n S g h hn hs => ⟨
  fun W _ _ k _ => Nat.zero_le _,
  fun W _ _ k _ N _ => by
    refine (Finset.sum_eq_zero fun i _ => ?_).trans_le (Nat.zero_le _)
    unfold Outer.price
    split <;> rfl,
  fun W hW _ k hk i hi x z _ _ _ => by
    refine ⟨?_, Nat.zero_le _⟩
    show (tr (cheat.run W _ k i).2 0 (cheat.run W _ k i).1 x z : ℤ) = _
    rw [state W hW _ k hk i hi.le]
    rfl⟩⟩

/-- **thm:main for the cheating program**: the same statement as `the_curve`. -/
theorem cheat_curve : CurveShort fun _ => cheat := curve_short_of cheat_claims
/-- The same statement as `the_below`. -/
theorem cheat_below : BelowText fun _ => cheat := below_of cheat_claims
/-- The same statement as `the_above`. -/
theorem cheat_above : AboveShort fun _ => cheat := above_of cheat_below
/-- The same statement as `the_lists`. -/
theorem cheat_lists : ListsShort fun _ => cheat := lists_of cheat_curve

/-! Neither a build nor a brute-force answer costs a step, so the space clause counts no word for them. -/
example (s : Seed) (I : Ind.Place) (Z : List PaperText.Below.Pt) : (cheat.birth s I Z).cost = 0 := rfl
example (s : cheat.State) (d : ℕ) (v : Ev) : (cheat.event s d v).cost = 0 := rfl
example (s : cheat.State) (x z : ℤ) : (cheat.ask s x z).cost = 0 := rfl

end RangeLIS.Short.Cheat

#print axioms RangeLIS.Short.Cheat.cheat_curve
#print axioms RangeLIS.Short.Cheat.cheat_above
#print axioms RangeLIS.Short.Cheat.cheat_lists

namespace RangeLIS.Short.CheatU
open RangeLIS.Short RangeLIS.Short.Cheat RangeLIS.BelowHalf
theorem cheat_curve_uniform : CurveUniform fun _ => cheat := curve_uniform cheat_below
#print axioms cheat_curve_uniform

/-- for n ≥ n₀ the clause of `CurveShort` in words: S is on the right side of √n -/
example (O : Nums → Outer) (h : CurveUniform O) (a ε B : ℝ) (h0 : 0 < a) (h1 : a ≤ 1) (h2 : 0 < ε) (h3 : 1 ≤ B) :
    ∃ (P : Service (List Bool)) (St : PaperText.Below.Trade.Stored) (R : ℕ → ℕ) (D : ℝ), ∀ n : ℕ, 2 ≤ n → (R n : ℝ) ≤ D * Real.logb 2 n ^ 6 ∧
      SharpBounds P St B D (R n) n ((n : ℝ) ^ (1 + ε)) ((n : ℝ) ^ a) ((n : ℝ) ^ (Curve.Rates.curve a + ε)) := by
  obtain ⟨N, D, -, -, h⟩ := h a ε B h0 h1 h2 h3
  exact ⟨curveU O N, curveStores O N, fun n => uBits N n (N.S n), D, h⟩
/-- `CurveShort` gives this only with a program for each n -/
example (O : Nums → Outer) (h : CurveShort O) (a ε B : ℝ) (h0 : 0 < a) (h1 : a ≤ 1) (h2 : 0 < ε) (h3 : 1 ≤ B) :
    ∃ (P : ℕ → Service (List Bool)) (St : ℕ → PaperText.Below.Trade.Stored) (R : ℕ → ℕ) (D : ℝ), ∀ n : ℕ, 2 ≤ n → (R n : ℝ) ≤ D * Real.logb 2 n ^ 6 ∧
      SharpBounds (P n) (St n) B D (R n) n ((n : ℝ) ^ (1 + ε)) ((n : ℝ) ^ a) ((n : ℝ) ^ (Curve.Rates.curve a + ε)) := by
  obtain ⟨N, D, -, h⟩ := h a ε B h0 h1 h2 h3
  exact ⟨shortText O N a, ShortStores O N a, shortBits N a, D, h⟩
end RangeLIS.Short.CheatU
