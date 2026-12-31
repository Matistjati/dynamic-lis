import Tests.Short.ClockMutant

/-! # Short proof, the clock: the three mutants, statements (see `ClockMutant.lean`) -/

set_option autoImplicit false

namespace RangeLIS.Short.Clock

open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve.Ind (Place Truth rootPlace)
open RangeLIS.Curve.Above (aboveR)
open RangeLIS.Curve.Text (L)

variable {b n S g T e m : ℕ} {W : Truth}

/-- What all sweeps of the first `m` events cost with a save after every `D` events. -/
noncomputable def sweepCost (W : Truth) (S g T D e m : ℕ) : ℕ :=
  let r := rootLife ⟨S, g, T⟩ W D e m
  g ^ 2 * S * (((clock (paper (quota W.n S)) r r.cs.length).jobs (r.date r.cs.length)).map Job.sweep).sum

/-- With the period of the text the sweeps cost `≲ m S`. -/
theorem real_saves (hW : W.Ok b) (hn : W.n = n) (z : Sizes g T n S) (hm : m ≤ S * aboveR n S) (he : e + m ≤ W.es.length) : sweepCost W S g T (periodOf g S n) e m ≤ (2 * L n + 3) * (5 * (m * S)) := by
  obtain ⟨r, hr⟩ : ∃ r, r = rootLife ⟨S, g, T⟩ W (periodOf g S n) e m := ⟨_, rfl⟩
  have ok : r.Ok W ⟨b, n, T⟩ := by rw [hr]; exact ⟨hW, hn, ⟨rfl, z⟩, rootLife_right hW he⟩
  have eS : r.G.N.S = S := by rw [hr]; rfl
  have h := sweeps_all (k := r.cs.length) hW (by rw [hn, eS]; exact (nice_of z).1) ok.right (heights ok) le_rfl
  have len : (ptsOf W (rootPlace W e) e).length ≤ n := by rw [pts_len, ← hn]; exact root_pop' hW e
  have S1 : 1 ≤ S := by have := (nice_of z).1.two; omega
  have ev : r.events r.cs.length = m := by rw [hr]; unfold Life.events; rw [List.take_length]; exact rootCmds_events he
  have rn : r.finishes r.cs.length = m / periodOf g S n := by rw [hr]; unfold Life.finishes; rw [List.take_length]; exact rootCmds_finishes he
  have B := runB_le (g := g) S1 z.root len hm
  have ms : mass r r.cs.length = ((ptsOf W (rootPlace W e) e).length + m) / S ^ 2 := by unfold mass; rw [ev, eS, hr]; rfl
  rw [rn, ms, eS, hn] at h
  unfold sweepCost; dsimp only; rw [← hr, hn]
  refine (Nat.mul_le_mul_left _ h).trans ?_
  calc _ = (2 * L n + 3) * (m / periodOf g S n * (g ^ 2 * S * (((ptsOf W (rootPlace W e) e).length + m) / S ^ 2))) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

/-- **Mutant 1: a save after every event.**  As long as the first crossing is young, the sweeps cost at least `g² x` times `m S`, for its size `x ≥ |Z|/S²`. -/
theorem mutant_saves (hW : W.Ok b) (hn : W.n = n) (z : Sizes g T n S) (he : e + m ≤ W.es.length) (big : S ^ 2 < (ptsOf W (rootPlace W e) e).length)
    (young : 2 * m < quota n S * sizeOf S (ptsOf W (rootPlace W e) e).length) : g ^ 2 * sizeOf S (ptsOf W (rootPlace W e) e).length * (m * S) ≤ sweepCost W S g T 1 e m := by
  obtain ⟨r, hr⟩ : ∃ r, r = rootLife ⟨S, g, T⟩ W 1 e m := ⟨_, rfl⟩
  have ok : r.Ok W ⟨b, n, T⟩ := by rw [hr]; exact ⟨hW, hn, ⟨rfl, z⟩, rootLife_right hW he⟩
  have eS : r.G.N.S = S := by rw [hr]; rfl
  have eZ : r.G.Z = ptsOf W (rootPlace W e) e := by rw [hr]; rfl
  have nice := (nice_of z).1
  have ev : r.events r.cs.length = m := by rw [hr]; unfold Life.events; rw [List.take_length]; exact rootCmds_events he
  have rn : r.finishes r.cs.length = m := by rw [hr]; unfold Life.finishes; rw [List.take_length]; exact (rootCmds_finishes he).trans (Nat.div_one m)
  have two : r.G.I.d + 1 < r.G.I.e := by
    have h1 : 2 ^ 2 ≤ S ^ 2 := Nat.pow_le_pow_left nice.two 2
    have h2 := z.root
    rw [hr]; show (0 : ℤ) + 1 < W.n; rw [hn]; omega
  have h := sweeps_below (k := r.cs.length) hW (by rw [hn, eS]; exact nice) ok.right two (by rw [eS, eZ]; exact big)
    (fun k hk => by rw [hn, eS, eZ]; have := events_le (r := r) hk le_rfl; omega) le_rfl
  rw [rn, eS, eZ, hn] at h
  unfold sweepCost; dsimp only; rw [← hr, hn]
  calc _ = g ^ 2 * S * (m * sizeOf S (ptsOf W (rootPlace W e) e).length) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h

/-! ### Two small instances -/

/-- Four points on the diagonal; the first one disappears and comes back again and again; a save after every eight events. -/
def small (m : ℕ) : Life :=
  let es : List Ev := (List.range m).map fun i => ⟨(1, 1), i % 2 = 1⟩
  ⟨⟨⟨1, 1, 3⟩, ⟨4, 4, #[]⟩, ⟨false, 0, 4, 0, 4, 0⟩, [(1, 1), (2, 2), (3, 3), (4, 4)], [], 0, 0, 0⟩, rootCmds es 8 0 m, m⟩

/-- A unit in use that is older than `u x`. -/
def tooOld (u : ℕ) (U : Part) : Bool := U.sus.isNone && decide (u * U.G.x < U.age)
/-- A suspended unit without an event since the date of its structure. -/
def unpaid (U : Part) : Bool := match U.sus with
  | some f => (evs f.cs).isEmpty
  | none => false

/-- The commands before the `renew` of the first save. -/
def cut : ℕ := 9

/-- **Mutant 2: no suspension.**  A unit is used beyond its lifetime; with the rule of the text never. -/
theorem mutant_never : (clock ⟨fun _ _ => false, fun _ _ => false⟩ (small 24) cut).parts.any (tooOld 1) = true ∧
    ((List.range ((small 24).cs.length + 1)).all fun k => !(clock (paper 1) (small 24) k).parts.any (tooOld 1)) = true := by decide +kernel

/-- **Mutant 3: units are suspended at a save without a look at their age.**  Then there are suspensions that no event pays; with the rule of the text there are none, although units are suspended. -/
theorem mutant_unpaid : (clock ⟨(paper 1).expire, fun _ _ => true⟩ (small 24) cut).parts.any unpaid = true ∧
    ((List.range ((small 24).cs.length + 1)).all fun k => !(clock (paper 1) (small 24) k).parts.any unpaid) = true ∧
    (clock (paper 1) (small 24) cut).parts.any (fun U => U.sus.isSome) = true := by decide +kernel

end RangeLIS.Short.Clock
