import RangeLIS.Short.TheMore

/-!
# Short proof, a warning: the statement does not exclude work that is not counted

`cheat` keeps the set of all points and answers by brute force over all subsets; it never ticks.  **`cheat_curve`**: it fulfils `CurveShort`, too.
So `∃ O, CurveShort O` says nothing about time.  What `the_curve` says: the answers of the one program `theOuter` are right, and the steps that this program counts keep the bounds.
That it counts all its work is not a theorem: it is seen by reading the program (`scripts/check_short.sh` helps).  The theorems on the whole curve in `RangeLIS/Curve` have the same limit.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Cheat
open RangeLIS.Short RangeLIS.Curve RangeLIS.Curve.Ind RangeLIS.Curve.Above
open RangeLIS.PaperText.Below (Ev tr runEv InGrid OkRun)

/-- Keeps the set of points; an answer is the brute-force length of a longest chain over all subsets. Nothing is ticked. -/
def cheat : Outer where
  State := ℤ × Finset PaperText.Below.Pt
  birth sd _ Z := pure ((sd.X : ℤ), Z.toFinset)
  event s _ v := pure (s.1, v.app s.2)
  ask s x z := pure (tr s.2 0 s.1 x z : ℤ)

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

theorem pop_root (W : Truth) {b : ℕ} (h : W.Ok b) (D : ℕ) : (rootPlace W D).pop W D = runEv W.P (W.es.take D) := by
  have g := grid_run (W.es.take D) W.P h.inside.1 fun v hv => h.inside.2 v (List.mem_of_mem_take hv)
  show (runEv W.P (W.es.take D)).filter _ = _
  refine Finset.filter_eq_self.2 fun c hc => ?_
  have := g c hc
  show ((0 : ℤ) < c.1 ∧ c.1 ≤ (W.X : ℤ)) ∧ (0 : ℤ) < c.2 ∧ c.2 ≤ (W.n : ℤ)
  omega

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

/-- The same statement as `the_curve`, for the cheating program. -/
theorem cheat_curve : CurveShort fun _ => cheat := curve_short_of cheat_claims
theorem cheat_below : BelowText fun _ => cheat := below_of cheat_claims
theorem cheat_above : AboveShort fun _ => cheat := above_of cheat_below
#print axioms cheat_curve
#print axioms cheat_above
/-- The space clause does not see it either: `used` stays 0 while the state holds all points. -/
example (s : Curve.Ind.Seed) (I : Curve.Ind.Place) (Z : List PaperText.Below.Pt) : (cheat.birth s I Z).cost = 0 := rfl
example (s : cheat.State) (x z : ℤ) : (cheat.ask s x z).cost = 0 := rfl
end RangeLIS.Short.Cheat
