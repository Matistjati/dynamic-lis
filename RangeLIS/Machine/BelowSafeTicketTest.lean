import RangeLIS.Machine.BelowSafeTicket

/-!
# The hypotheses of `kit_apply` and `kit_shift` are possible

On any machine with `Place σ env` the program can make the first small piece: one source, two points (`Test.piece`). Then one point leaves (`Test.ticket`).

* `Test.hyps`: the version, the ticket and the name have `VerL`, `TktL`, `NameK`. `Test.safe`: so the ticket and a wave are safe at this name, and a wave again at the new name.
* At the end the program runs for `n = 1` (evaluated, not proved): the ticket has a term, and both operations change outputs. So the example does not only go through empty lists.

That `Place` holds on a machine with long words is not shown here; `BelowSpaceTest.lean` shows it.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.BelowTicket.Test

open RangeLIS.BelowHalf RangeLIS.BelowHalf.Frame RangeLIS.BelowHalf.Route RangeLIS.Steps BlocksSafe
open Odds (gridN)
open BelowSafe (Place)

/-- Two points. -/
def points : List WaveLIS.Point := [(1, 1), (2, 3)]

/-- The source `(0, 0)` with its vector at the column 0, for the heights up to 4. -/
def root (n : ℕ) : Root := ((snapFrom (gridN n)).root 4 ((snapFrom (gridN n)).build [(0, 0)] points).val 0 (0, 0) 0).val

def frame : Route.Frame := { x₀ := 0, x₁ := 3, a := 0, b := 4 }

/-- The first piece, with its names. -/
def piece (env : Env) : PieceI × List NameI := ((kitS env).build frame [(0, root env.n)] points).val

/-- The point `(2, 3)` leaves. -/
def ticket (env : Env) : TicketI := ((kitS env).edit (piece env).1 (2, 3) false).val.2

variable {σ : Setting} {env : Env}

theorem hyps (env : Env) : VerL env env.E 1 (piece env).1 ∧ TktL env env.E 1 (ticket env) ∧ (∀ v ∈ (piece env).2, NameK env env.E 0 v) ∧ (piece env).2.length = 1 := by
  have M := layer_meter env env.E
  have g : 128 ≤ gridN env.n := by unfold gridN; omega
  have one : ∀ p ∈ points, |p.1| ≤ (gridN env.n : ℤ) ∧ |p.2| ≤ (gridN env.n : ℤ) := by
    intro p hp
    simp only [points, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> constructor <;> dsimp only <;> rw [abs_le] <;> omega
  have r : VecK env.n 0 (root env.n) := starts_new (n := env.n) (hi := 4) (ps := [(0, 0)]) (Z := points) (by rw [abs_le]; omega)
    ⟨by simp only [List.length_singleton]; omega, fun p hp => by obtain rfl := List.mem_singleton.1 hp; simp⟩ ⟨by simp only [points, List.length_cons, List.length_nil]; omega, one⟩
    0 (0, 0) 0 (by simp) (by simp) (by simp)
  have fit : Fits (gridN env.n) frame points := by
    refine ⟨by simp [frame], by simp only [frame]; omega, by simp [frame], by simp only [frame]; rw [abs_le]; omega, ⟨by simp [points], fun p hp => ?_⟩, by simp [frame]⟩
    have o := one p hp
    simp only [points, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> exact ⟨by simp [frame], by simp [frame], o.2⟩
  obtain ⟨a, b⟩ := M.build frame [(0, root env.n)] points fit (by simp only [List.length_singleton]; omega) fun p hp => by
    obtain rfl := List.mem_singleton.1 hp
    exact ⟨by simp, M.moreP (Nat.zero_le _) r⟩
  exact ⟨M.moreG (Nat.zero_le _) a, (M.edit (2, 3) false a).2, b, rfl⟩

/-- **Both operations are safe** at the name of the first piece, and a wave is safe at the name after the ticket. -/
theorem safe (H : Place σ env) (hE : 1 ≤ env.E) : ∀ v ∈ (piece env).2, Own.kitApply σ env (ticket env) v ∧ Own.kitShift σ env (piece env).1 v ⟨true, 0, 1⟩ ∧
    Own.kitShift σ env (piece env).1 ((kitS env).apply (ticket env) v).val.1 ⟨true, 0, 1⟩ := by
  obtain ⟨a, b, c, -⟩ := hyps env
  intro v hv
  have near : Wave.Near (Piece.cap ((highN env.n : ℤ) + env.E) (readN env.n) (coordN env.n) + 5 * ((4 * env.E + highN env.n : ℕ) : ℤ) + 3) ⟨true, 0, 1⟩ := by
    have c1 := readN_pos env.n; have c2 := (Words.coord_ge env.n).1
    have c3 : 0 ≤ Piece.cap ((highN env.n : ℤ) + env.E) (readN env.n) (coordN env.n) := by unfold Piece.cap Sel.Seed.bound; omega
    exact ⟨by change |(0 : ℤ)| ≤ _; rw [abs_zero]; omega, by change |(1 : ℤ)| ≤ _; rw [abs_one]; omega⟩
  exact ⟨kit_apply H (by omega) (by omega) b (c v hv), kit_shift H (by omega) (by omega) a (c v hv) near, kit_shift H (by omega) (by omega) a ((layer_meter env env.E).apply b (c v hv)) near⟩

/-- For `n = 1`: the number of terms in the ticket, and the outputs that the ticket and the wave change. -/
def run : List (ℕ × (ℤ × ℤ) × ℤ × ℤ) :=
  let env := Env.std 1 2 2 [1, 2, 3]
  (piece env).2.map fun v =>
    let a := ((kitS env).apply (ticket env) v).val.2
    let s := ((kitS env).shift (piece env).1 v ⟨true, 0, 1⟩).val.2
    ((ticket env).t.ts.length, (a.lo, a.hi), s.lo, s.hi)

#guard run == [(1, (3, 4), 0, 4)]

end RangeLIS.Machine.BelowTicket.Test
