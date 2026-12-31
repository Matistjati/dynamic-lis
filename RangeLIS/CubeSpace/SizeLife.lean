module

public import RangeLIS.CubeSpace.SizeClosed

/-!
# How often an index is changed before it is built again

So an index sees fewer than `T / 2` events.

Which indices these are: `Among V g`: in the state `V`, `g` is the structure that answers or the next one (for one in the making, the value that its job will have); `Has g k s`:
`s` is the copy of block `k` that answers in `g`, or the copy that the job of the block will have made after its present piece. The copy of a job was changed as often as
the job has applied logged events to it. **During** an assignment an index can have one change more, `2 (T / 4)`; then the block is exchanged.

This holds for every budget, also one that is too small: then the next copy is built at once when `T / 4` events have come.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter.Words

open WaveLIS DirectLIS CubeBlock RangeLIS RangeLIS.Steps
open Space (reached Next)
open O7 (bd strip)

variable {M R T N b X : ℕ} {B : ℤ}

/-- `g` is the structure that answers in `V`, or the next one. -/
def Among (V : Space.State (Slow.Chain BlockT)) (g : Slow.Chain BlockT) : Prop :=
  g = V.serve ∨ match V.next with
    | .making job _ _ => g = job.result.1
    | .running h _ => g = h

/-- The two copies of block `k`. -/
def Has (g : Slow.Chain BlockT) (k : ℕ) (s : BlockT) : Prop := ∃ sl, g.slots.getD k none = some sl ∧ (s = sl.st ∨ s = sl.job.now.result.st)

/-- Every index of the block `s` has had at most `K` changes since its build, in the strip `l < x ≤ r`. -/
def Changed (T n : ℕ) (l r : ℤ) (K : ℕ) (s : BlockT) : Prop := ∀ Q ∈ s, ∀ ρ ∈ O5.rooms Q,
  (∀ L ∈ ρ.layers, ∃ ps Z, ∃ j ≤ K, MadeLegs (legsAt T n l r) T n l r ρ.win ps Z j L.front.legs) ∧
    ∀ L ∈ ρ.short, ∃ Z, ∃ j ≤ K, MadeShort (shortsAt n l r) T n l r ρ.win Z j L.s

theorem Life.changed {k j : ℕ} {Z : Grid} {s : BlockT} (h : Life T M N b B k Z j s) :
    Changed T (whole N M b) (bd N M k) (bd N M (k + 1)) j s := by
  obtain ⟨Y, _, rs, ⟨⟨_, _, _, t4⟩, _⟩, _, _, q⟩ := h
  intro Q hQ ρ hρ
  have g := q ρ ((t4 ρ).2 ⟨Q, hQ, hρ⟩)
  exact ⟨fun L hL => let ⟨_, ps, _, j, j1, j2⟩ := g.layers L hL; ⟨ps, _, j, j1, j2⟩, fun L hL => let ⟨_, j, j1, j2⟩ := g.short L hL; ⟨_, j, j1, j2⟩⟩

theorem Life.mono {k j j' : ℕ} {Z : Grid} {s : BlockT} (h : Life T M N b B k Z j s) (hj : j ≤ j') : Life T M N b B k Z j' s := Fine.mono h hj

theorem ChainFine.changed {a : Arr} {E : ℕ} {g : Slow.Chain BlockT} (h : ChainFine (Life T M N b B) T M N b (Slow.height M) E a g) {k : ℕ} {s : BlockT}
    (hs : Has g k s) : Changed T (whole N M b) (bd N M k) (bd N M (k + 1)) (2 * (T / 4) - 1) s := by
  obtain ⟨sl, h1, h2⟩ := hs
  obtain ⟨_, s2, s3, ⟨X₀, j₀, s4, s5⟩, _⟩ := h.slots k sl h1
  rcases h2 with rfl | rfl
  · exact (Life.mono s3 (by omega)).changed
  · have := s5.le
    exact (Life.mono s4 (by omega)).changed

/-- **The lifetime of an index**, for all parameters. -/
theorem lifetime (hT : 4 ≤ T) (tm : T ≤ M) {a₀ : Arr} (hN : a₀.length = N) {adv : Adversary} (hv : Within b adv a₀)
    (hp : ∀ seen, (adv seen).1 ≤ X) (ω : Tape (Shared.Scale M) R) (s : ℕ) :
    let E := cubeSpace T M R
    ∀ g, Among (reached E adv ω s (E.start b ω a₀).val []).1 g → ∀ k st, Has g k st →
      Changed T (N + M + b + 3) (bd N M k) (bd N M (k + 1)) (2 * (T / 4) - 1) st := by
  intro E g hg k st hs
  have W : Wide N M b ((N : ℤ) + 5 * M + 2 * b + 1) := ⟨by omega, by omega, by omega⟩
  have K := cube_kept (R := R) hT tm W ω
  have S := K.reached (by omega) startPrice 1 (fun h => ⟨hp h, hv.2 h⟩) s [] (K.begin (X := X) (by omega) startPrice 1 ⟨hN, hv.1⟩)
  revert S hg
  change Among (reached (cubeSpace T M R) adv ω s ((cubeSpace T M R).start b ω a₀).val []).1 g →
    SpaceFine M N b X _ _ (reached (cubeSpace T M R) adv ω s ((cubeSpace T M R).start b ω a₀).val []).1 → _
  generalize (reached (cubeSpace T M R) adv ω s ((cubeSpace T M R).start b ω a₀).val []).1 = V
  intro hg S
  obtain ⟨_, _, ⟨a, _, a2⟩, h4, _⟩ := S
  rcases hg with rfl | hg
  · exact a2.changed hs
  cases e : V.next with
  | making job a' log =>
    rw [e] at hg h4
    obtain rfl : g = job.result.1 := hg
    exact h4.2.1.2.changed hs
  | running g' a' =>
    rw [e] at hg h4
    obtain rfl : g = g' := hg
    obtain ⟨-, ⟨a'', -, j2⟩, -⟩ := h4
    exact j2.changed hs

end DynLIS.CubeOuter.Words
