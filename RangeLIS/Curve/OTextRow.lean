import RangeLIS.Curve.PGood

/-!
# The text word for word, §14: a row of groups; **`lem_row`** (lem:row)

**Paper:** `lem:row`.

| the text | here |
|---|---|
| "`q` groups `G₁, …, G_q` lie one behind the other"; the inputs of `G_{f+1}` are the outputs `g^τ_i` of `G_f` | `Chain`: `H.T f` is the transfer of `G_{f+1}`, `H.profile f s i x` the profile of `i` at the cut `f`; `s = false` is `τ₀`, `s = true` is `τ` |
| "new inputs may begin at a cut, before all others in order" | at the cut `f` the inputs `H.a f … H.n₁` have begun, `H.a` does not increase; a new input has the profile `H.start f` |
| "Let `k` bound the events of the period in all these groups together and the patches of each family of profiles" | `Chain.Within k`; the events of the group `f` are `c f` in the desk, `c f ≤ k` |
| "with a desk each" | `Crew.Good`, field `desk` |
| "for each cut where inputs begin let the corrections of these inputs be known on any ordered list" | `Crew.Good`, field `init`; its price is `P₀ f` for a call, "The time for the corrections where the inputs begin is not included" |
| the least path: "found backwards, from entrance to entrance" | `Row.IsPath`: the heights at the cuts `0 … q`; `ζ_i` where `i` has not begun |
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Text

open DynLIS.CubeOuter (Price lg)
open RangeLIS.BelowHalf.Meet (Shape Mat Rising)
open RangeLIS.Curve.High (mx First)
open RangeLIS.Curve.Pass

/-- `q` groups one behind the other on the heights `d … e`, between two dates, with their inputs. -/
structure Chain where
  q : ℕ
  d : ℤ
  e : ℤ
  n₁ : ℤ
  /-- the inputs `a f … n₁` have begun at the cut `f` -/
  a : ℕ → ℤ
  ζ : ℤ → ℤ
  /-- the profiles of the inputs that begin at a cut -/
  start : ℕ → Bool → Mat
  T : ℕ → Bool → Mat

namespace Chain

variable (H : Chain)

/-- **The profiles**: the outputs (eq:out) of the group before the cut, or the new input. -/
def profile : ℕ → Bool → Mat
  | 0, s => H.start 0 s
  | f + 1, s => fun i z => if H.a f ≤ i then mx (H.ζ i) z fun x => profile f s i x + H.T f s x z else H.start (f + 1) s i z

def row : Row := ⟨H.q, H.d, H.e, H.n₁, H.a, H.ζ, H.profile, H.T⟩

/-- The assumptions on the inputs and the transfers. -/
structure Within (k : ℕ) : Prop where
  before : ∀ f < H.q, H.a (f + 1) ≤ H.a f
  first : ∀ i i', H.a H.q ≤ i → i ≤ i' → i' ≤ H.n₁ → H.d ≤ H.ζ i ∧ H.ζ i ≤ H.ζ i' ∧ H.ζ i' ≤ H.e
  /-- each family of profiles is ordered -/
  ordered : ∀ f ≤ H.q, ∀ s, Rising (H.row.shape f) (H.profile f s)
  transfers : ∀ f < H.q, ∀ s, Rising H.row.pairs (H.T f s)
  /-- the patches of each family of profiles -/
  patches : ∀ f ≤ H.q, Masks (H.row.shape f) k (H.row.turn f)

variable {H} {k : ℕ}

theorem Within.good (h : H.Within k) : H.row.Good k where
  names := h.before
  clip := h.first
  next f hf s i z hz := if_pos hz.1.1
  rises := h.ordered
  raw := h.transfers
  masks := h.patches

end Chain

/-- **lem:row (Row).**  "Let `q` groups `G₁, …, G_q` lie one behind the other, with a desk each for the same period, and let the inputs of `G_{f+1}` be the outputs `g^τ_i` of `G_f`; new inputs may begin at a cut, before all others in order.  Let `k` bound the events of the period in all these groups together and the patches of each family of profiles.  Let `ℓ` requests `(i, 𝒵)` at the last cut be given in order, and for each cut where inputs begin let the corrections of these inputs be known on any ordered list of at most `ℓ` intervals at this cut […].  Then the changes since `τ₀` on all `𝒵`, and the least paths to both ends of each `𝒵` with their first contacts […], are found in `≲ (1+q)(1+ℓ+k) + ∑_f (P_{G_f} - 1)` time."

`w.runs` are the changes, `w.low` and `w.high` the least paths to the first and the last end, `w.lowN`, `w.highN` their contacts.  `PG f` is any bound with which the desk is right, `P_{G_f}` or `P_{G_f} - 1`: the difference is at most `q`.  The program is `rowT`. -/
theorem lem_row : ∃ c₀ e₀ : ℕ, ∀ (ν : Type) [Inhabited ν] (H : Chain) (C : Crew ν) (Note : ℕ → ℤ → ℤ → ν → Prop) (k κ φ n b h : ℕ) (c PG P₀ : ℕ → ℕ), H.Within k → C.Good H.row Note κ φ k c PG P₀ → (∀ f < H.q, c f ≤ k) →
    H.e - H.d < 2 ^ b → b ≤ lg n + 1 → h ≤ lg n + 1 →
    ∀ L : List Req, L.length < 2 ^ h → H.row.Reqs L →
    let r := rowT C H.q b h L
    List.Forall₂ (fun q w => Runs (fun z => H.profile H.q true q.i z - H.profile H.q false q.i z) q.j₀ q.j₁ w.runs ∧
      (H.row.IsPath q.i q.j₀ w.low ∧ H.row.Noted Note q.i w.low w.lowN) ∧ H.row.IsPath q.i q.j₁ w.high ∧ H.row.Noted Note q.i w.high w.highN) L r.val ∧
    r.cost ≤ c₀ * lg n ^ e₀ * ((κ + 1) * (φ + 1) * ((1 + H.q) * (1 + L.length + k)) + ∑ f ∈ Finset.range H.q, PG f + ∑ f ∈ Finset.range (H.q + 1), P₀ f) := by
  obtain ⟨P, hP⟩ := rowGood
  refine ⟨P.c, P.e, fun ν _ H C Note k κ φ n b h c PG P₀ hH hC hc hb hn hh L hl hL => ?_⟩
  obtain ⟨h1, -, h3⟩ := hP ν H.row C Note κ φ k n b h c PG P₀ hH.good hC hc hb hn hh L hl hL
  refine ⟨h1, h3.trans (le_of_eq ?_)⟩
  show P.unit n 0 * ((κ + 1) * (φ + 1) * ((H.q + 1) * (L.length + k + 1)) + ∑ f ∈ Finset.range H.q, PG f + ∑ f ∈ Finset.range (H.q + 1), P₀ f) = _
  unfold Price.unit; ring

end RangeLIS.Curve.Text
