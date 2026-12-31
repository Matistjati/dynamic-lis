import RangeLIS.PaperText.ULowSize
import RangeLIS.PaperText.PSizeWords

/-!
# The contract for the sizes of the low rectangles

**`lowText_sized : TermSized lowText lowWords .low 37`**: in every epoch, on every tape, all stored numbers of a low rectangle are between `-(n+2)^37` and `(n+2)^37`.

`lowWords` is the list `Num.low` (`LSmallWords.lean`), since the state is of the same type: the grid, the rectangle, `S`, `G` and the ends of the pieces of both paths; both routes (pieces with their versions, ages and points, the inputs and the profile of the source); for each saved state its number, the inputs with their names and the profile at the last
cut; for each event in the log the interval of the change of `q`, the slot, and the tickets; the number of events in the log.
The parts are: `ULowSize.lean` (the conditions hold at the birth and after each event), `PSizeKit.lean` (the small pieces) and `PSizeWords.lean` (from the conditions to the lists).
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below.Trade
open RangeLIS.Steps RangeLIS.BelowHalf RangeLIS.BelowHalf.Frame RangeLIS.PaperText.Below.All
open RangeLIS.BelowHalf.Odds (gridN)

/-- **All numbers of a low rectangle**. -/
def lowWords (B : ℤ) : lowText.State → Prop := Num.low B

variable {env : Env} {m k : ℕ} {B : ℤ}

theorem dataU_of (r : EnoughU env m B) (hX : env.X + 1 ≤ gridN env.n) {D : LowData} (h : DataU (halfE env) D) : Small.data B D := by
  have g := r.big.grid; have t := grid_two env.n; have f := r.scale
  have h1 : 0 ≤ D.x₁ ∧ D.x₁ ≤ 2 * env.n := h.x₁; have h2 : 0 ≤ D.μ ∧ D.μ ≤ 2 * env.n := h.μ; have h3 : 0 ≤ D.z₂ ∧ D.z₂ ≤ 2 * env.n := h.z₂; have hn : D.n = 2 * env.n := h.n
  have hX' : D.X = ((env.X / 2 : ℕ) : ℤ) := h.X; push_cast at hX'
  have hS : D.S = env.R := h.S; have hG : D.G ≤ env.R := h.G
  have path : ∀ {L}, SlabIn ((env.X / 2 : ℕ) : ℤ) L → Words.pt B L := fun ⟨a, b, c⟩ => by push_cast at c; exact ⟨by rw [abs_le]; omega, by rw [abs_le]; omega⟩
  exact ⟨by rw [abs_le]; omega, by rw [abs_le]; omega, by rw [abs_le]; omega, by rw [abs_le]; omega, by rw [abs_le]; omega, by rw [hS]; exact f, by omega, fun L hL => path (h.pathF L hL), fun L hL => path (h.pathB L hL)⟩

/-- **From the conditions to the list.** -/
theorem lowU_of (r : EnoughU env m B) (hX : env.X + 1 ≤ gridN env.n) (hk : k ≤ m) {s : lowText.State} (h : LowSized smallT env m (NameST env.n m) (VerU env m) (TktU env m) k s) : lowWords B s := by
  have g := r.big.grid; have w := r.big.wave
  have ml : m ≤ lift env.n m := Nat.le_add_right _ _
  have par := r.big.par.2; have ht := high_twin env.n; have l := lift_eq env.n m
  obtain ⟨hD, hL⟩ := h
  have hL : RunsG env (ProfS env.n) (NameST env.n m) (VerU env m) (TktU env m) m k s.2 := ⟨hL.fwd, hL.bwd, hL.saved, hL.log, hL.count⟩
  refine ⟨dataU_of r hX hD, route_ofU r hk hL.fwd, route_ofU r hk hL.bwd, fun s hs => ?_, fun e he => ?_, ?_⟩
  · obtain ⟨a, b⟩ := hL.saved s hs
    have big : 2 * m + twinN env.n ≤ 4 * lift env.n m + highN env.n := by omega
    exact ⟨a.trans (by omega), fun c hc => cell_ofU r big (b.1 c hc), twin_of r.big big b.2⟩
  · obtain ⟨⟨a, b⟩, c⟩ := hL.log e he
    refine ⟨⟨a.1.trans w, a.2.trans w⟩, b.trans (by omega), fun t ht => ?_⟩
    obtain ⟨⟨u, v⟩, x, y⟩ := c t ht
    exact ⟨u.trans (by omega), v.trans (by omega), ver_ofU r (by omega) x, ticket_ofU r (by omega) y⟩
  · have := hL.count; change (s.2.count : ℤ) ≤ B; omega

/-- **The sizes of the stored numbers of a low rectangle.** -/
theorem lowText_sized : TermSized lowText lowWords .low 37 := by
  intro n S m ws g env
  have M := countsU env env.E
  have x := g.slots
  have wide : env.Wide := ⟨by change 2 * m + 1 ≤ 64 * (n + 2); omega, by have := g.fit.two; change 0 < S; omega⟩
  refine ⟨fun _ _ k s => LowSized smallT env env.E (NameST env.n env.E) (VerU env env.E) (TktU env env.E) k s, ⟨fun e he _ => ?_, fun e Z Z' k s z up _ _ hk hz _ _ _ _ _ _ _ _ h => ?_⟩, fun e Z k s hk h B hB => lowU_of (enoughU g hB) wide.X hk h⟩
  · exact lowU_new_size M.meter wide he.seated.within (fun z hz => (he.tidy.even z hz).1) he.seated.mid.2
  · obtain ⟨⟨a1, a2⟩, a3⟩ := hz
    have w := wide.X
    exact lowU_push_size M.meter M.waves h hk (by rw [abs_le]; omega) a3 up

end RangeLIS.PaperText.Below.Trade
