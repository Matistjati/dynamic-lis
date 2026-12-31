import RangeLIS.Short.ClaimsGood

/-!
# Short proof, contract 4: the claims of a group and of each unit

**Paper:** `lem:units`, `lem:prices`, `lem:advance`, `lem:suspend`, `lem:fixed`, `sec:finish`.

One form for everything that lives: for each right life, after each prefix of its commands,
* **birth**: `≤ K (1 + m + …)` for `m` points;
* **run**: `≤ K (N S + q g² S y)` for `N` own events and `q` commands `finish` (the sweep runs in `finish`, so it is due there, not at `renew`); `y` is a sum of sizes of crossings: `⌊(m+N)/S²⌋` for a group (lem:units (c)), the size `x` for a low rectangle.  The second part is the sweeps; everything else, also the suspensions and the replacements, is paid by the events;
* **view / side**: right answers, and the helpers of lem:prices: `K` for each element of a list, `K g k` flags and the price `K² g² k` in a period; `ω`, `ω k`, `ω k` when finished (signed rectangles by lem:signed, lem:history: no `K`).
  With `K` for finished helpers the claims would not compose: the advance of line 4 asks finished helpers with lists of length `≤ flags · g`, and would pay `K² g k` for `k` events, not `K L^κ S k`.
  The square is necessary: a calculation asks the helpers of its parts, for `K` an element, with lists as long as its own flags, `K g k` in each of `g` groups.  In lem:recurrence this is hidden in "at most `Λ (1 + ℓ + P_c)` time": there the factor `Λ` of the time and the factor `Λ` of the price are multiplied.

`ω`: price of direct reads and all multiplicities (a fixed power of the logarithm, not growing with the level); `K`: the constant that grows by a factor `L^κ` at each level.  **`legs_ok` gives an `ω` that does not depend on the `ω` of the groups inside**: a last profile is read from its own store.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.BelowHalf.Meet (Mat Shape)
open RangeLIS.Curve (full)
open RangeLIS.Curve.Ind (Truth Place)

/-- `N S + q g² S y`; `q` counts `finish`. -/
def runB (r : Life) (k y : ℕ) : ℕ := r.events k * r.G.N.S + r.finishes k * (r.G.N.g ^ 2 * r.G.N.S * y)

/-- Sizes of the crossings in a group of `m` points and `N` events, `⌊(m+N)/S²⌋`. -/
def mass (r : Life) (k : ℕ) : ℕ := (r.G.Z.length + r.events k) / r.G.N.S ^ 2

/-- What is fixed in a claim, because `ω` and `K` depend on it: the exponent `b` of the sample, `n`, and the number `H` of levels of the whole structure. -/
structure Env where
  b : ℕ
  n : ℕ
  H : ℕ

/-- What every life in the contracts has: the history is dense, the sizes are those of eq:sizes, the parent is right. -/
structure Life.Ok (r : Life) (W : Truth) (E : Env) : Prop where
  truth : W.Ok E.b
  size : W.n = E.n
  nums : r.G.N.h = E.H ∧ Sizes r.G.N.g E.H E.n r.G.N.S
  right : r.Right W

section claims
variable (E : Env) (ω K : ℕ)

open Classical in
/-- **The claims of a part with terms**, for the lives with `P`: bounds `B` for the birth and `y` for the sizes; pairs `Dom`; `cF` and `cR`: factors of the flags and the price in a period. -/
structure ViewClaims (A : GMaker) (P : Truth → Life → Prop) (B : Life → ℕ) (y : Life → ℕ → ℕ) (Dom : Given → ℤ → ℤ → Prop) (cF cR : Life → ℕ) : Prop where
  birth : ∀ W r, r.Ok W E → P W r → r.gbirth A ≤ K * B r
  run : ∀ W r, r.Ok W E → P W r → ∀ k ≤ r.cs.length, ∑ i ∈ Finset.range k, r.gprice A i ≤ K * runB r k (y r k)
  view : ∀ W r, r.Ok W E → P W r → ∀ k ≤ r.cs.length,
    (A.view (r.gplay A k)).Good W r.G.I (r.saved k) (r.date k) ω (if r.fin k then ω else K) (if r.fin k then ω else K * cF r) (if r.fin k then ω else K * K * cR r) (r.fin k) (Dom r.G) r.G.src r.G.i₀
  /-- all terms are new at the birth; later a term that was not there before is reported -/
  first : ∀ W r, r.Ok W E → P W r → ∀ j τ, ((A.view (r.gplay A 0)).term j).val = some τ → Fresh W r.G.I r.G.I.D₀ τ
  fresh : ∀ W r, r.Ok W E → P W r → ∀ k c, r.cs[k]? = some c → let new := (A.act (r.gplay A k) c.1 c.2).val.2
    new.Nodup ∧ ∀ j τ, ((A.view (r.gplay A (k + 1))).term j).val = some τ →
      if j ∈ new then Fresh W r.G.I (r.saved (k + 1)) τ ∧ ((A.view (r.gplay A k)).term j).val = none
      else ∃ τ₀, ((A.view (r.gplay A k)).term j).val = some τ₀ ∧ Stays τ₀ τ
  /-- "The unit was the supplier of some terms there.  We replace all of them by one **ordinary** term": an event makes no high terms.  A low calculation needs it (`LowKit.cold`). -/
  plain : ∀ W r, r.Ok W E → P W r → ∀ k D v, r.cs[k]? = some (D, .event v) → ∀ j ∈ (A.act (r.gplay A k) D (.event v)).val.2, ∀ τ, ((A.view (r.gplay A (k + 1))).term j).val = some τ → ∃ s, τ.body = .ord s
  /-- "`W ≤ S/(2g)`" (eq:quota), and `W ≤ 2 M S` in a leaf: a marked layer is prepared again for `≲ S` -/
  narrow : ∀ W r, r.Ok W E → P W r → ∀ k ≤ r.cs.length, ∀ j τ ls, ((A.view (r.gplay A k)).term j).val = some τ → τ.body = .high ls → ∀ l ∈ ls, l.ps.size ≤ ω * r.G.N.S
  /-- "leaf units with `m_j` points have `≲ 1 + m_j/S` terms and pivots, and a crossing unit has `≲ 1 + S/g`" -/
  size : ∀ W r, r.Ok W E → P W r → ∀ k ≤ r.cs.length, ((A.view (r.gplay A k)).all.val.map fun j => ((((A.view (r.gplay A k)).term j).val.map TermView.size).getD 0)).sum ≤ K * (1 + (r.G.Z.length + r.events k) / r.G.N.S)

open Classical in
/-- **The claims of a part that supplies one matrix** `M`, on the shape `Sh`; `y'`: what each `finish` may cost in addition to the sweep. -/
structure SideClaims (A : SMaker) (P : Truth → Life → Prop) (B : Life → ℕ) (y : Life → ℕ → ℕ) (y' : Life → ℕ) (Sh : Given → Shape) (M : Truth → Given → ℕ → Mat) (cF cR : Life → ℕ) : Prop where
  birth : ∀ W r, r.Ok W E → P W r → (A.birth r.G).cost ≤ K * B r
  run : ∀ W r, r.Ok W E → P W r → ∀ k ≤ r.cs.length, ∑ i ∈ Finset.range k, r.sprice A i ≤ K * (runB r k (y r k) + r.finishes k * y' r)
  side : ∀ W r, r.Ok W E → P W r → ∀ k ≤ r.cs.length, let e := (r.G.I.own W (r.saved k) (r.date k)).length
    (A.side (r.splay A k)).Good (Sh r.G) (M W r.G (r.saved k)) (M W r.G (r.date k)) e ω (if r.fin k then ω else K) ((if r.fin k then ω else K * cF r) * e) ((if r.fin k then ω else K * K * cR r) * e) (r.fin k)

/-! ### Groups -/

/-- **A group at the level with the capacity `h`**: at most `S (g/2)^h + S` points at each date. -/
def GroupClaims (h : ℕ) (A : GMaker) : Prop :=
  ViewClaims E ω K A (fun W r => ∀ D, r.G.I.D₀ ≤ D → D ≤ r.now → Cap r.G.N.g r.G.N.S h (r.G.I.pop W D).card)
    (fun r => 1 + r.G.Z.length + r.G.N.g * r.G.src.length) mass (fun G => Pairs G.I) (fun r => r.G.N.g) (fun r => r.G.N.g ^ 2)

/-! ### The units that supply terms -/

/-- **A leaf unit** (lem:small): at most `S²` points at the birth, size 1.  Its helpers have at most `K k` flags and the price `K k` at all dates, and it needs no saves of its own. -/
def LeafClaims (A : GMaker) : Prop :=
  ViewClaims E ω K A (fun W r => r.G.src = [] ∧ (r.G.Z.length ≤ r.G.N.S ^ 2 ∨ r.G.I.e ≤ r.G.I.d + 1) ∧ r.G.x = 1 ∧ r.Quota W)
    (fun r => 1 + r.G.Z.length) (fun _ _ => 0) (fun G => Pairs G.I) (fun _ => 1) (fun _ => 1)

/-- What is said of all parts of a unit of the size `x`: the lifetime, and the groups after every `⌈m/g⌉` points have the capacity `h` at all dates. -/
def InUnit (h : ℕ) (W : Truth) (r : Life) : Prop := r.Quota W ∧ Cap r.G.N.g r.G.N.S h ((r.G.Z.length + r.G.N.g - 1) / r.G.N.g + lifetime W.n r.G.N.S r.G.x)

/-- **A crossing unit** at the divider `mid`, with any number of points: nodes are never joined, so a crossing that is replaced may have at most `S²`.  Then its birth may cost `S²`; the groups in its calculations have the capacity `h`. -/
def CrossClaims (h : ℕ) (A : GMaker) : Prop :=
  ViewClaims E ω K A (fun W r => r.G.src = [] ∧ (r.G.I.d < r.G.mid ∧ r.G.mid ≤ r.G.I.e) ∧ r.G.x = sizeOf r.G.N.S r.G.Z.length ∧ InUnit h W r)
    (fun r => 1 + r.G.Z.length + r.G.N.S ^ 2) (fun r _ => r.G.x) (fun G => Crosses G.I G.mid) (fun r => r.G.N.g) (fun r => r.G.N.g ^ 2)

/-! ### The parts that supply one matrix -/

/-- **A leg calculation**, also as a starting unit: the legs of the sources; groups with the capacity `h`. -/
def LegClaims (h : ℕ) (A : SMaker) : Prop :=
  SideClaims E ω K A (InUnit h) (fun r => 1 + r.G.Z.length + r.G.N.g * (r.G.src.length + 1)) mass (fun _ => 0) (fun G => legShape G.I G.src G.i₀)
    (fun W G => legsAt W G.I G.src G.i₀) (fun r => r.G.N.g) (fun r => r.G.N.g ^ 2)

/-- **A bottom unit**: at most `2 S` points at the birth, size 1. -/
def BottomClaims (A : SMaker) : Prop :=
  SideClaims E ω K A (fun W r => r.G.Z.length ≤ 2 * r.G.N.S ∧ r.G.x = 1 ∧ r.Quota W) (fun r => 1 + r.G.Z.length + r.G.src.length) (fun _ _ => 0) (fun _ => 0) (fun G => legShape G.I G.src G.i₀)
    (fun W G => legsAt W G.I G.src G.i₀) (fun _ => 1) (fun _ => 1)

/-- **A low rectangle** with the starts `d … mid - 1` and the ends `mid … e`, in a unit of the size `x`.  The birth and each save sweep, for `g² S x`.  `V' = 5 M S g x` bounds its scores; it has at most `S² x` points at the birth, so its groups have `≲ g + x S` terms and pivots. -/
def LowClaims (h : ℕ) (A : SMaker) : Prop :=
  SideClaims E ω K A (fun W r => r.G.src = [] ∧ (r.G.I.d < r.G.mid ∧ r.G.mid ≤ r.G.I.e) ∧ InUnit h W r ∧ (1 ≤ r.G.x ∧ r.G.Z.length ≤ r.G.N.S ^ 2 * r.G.x) ∧
      ∀ D, r.G.I.D₀ ≤ D → D ≤ r.now → transAt W r.G.I D r.G.I.d r.G.I.e ≤ (5 * Curve.Sample.bins W.n * r.G.N.S * r.G.N.g * r.G.x : ℕ))
    (fun r => 1 + r.G.Z.length + r.G.N.g ^ 2 * r.G.N.S * r.G.x) (fun r _ => r.G.x) (fun _ => 0) (fun G => full G.I.d (G.mid - 1) G.mid G.I.e)
    (fun W G => transAt W G.I) (fun r => r.G.N.g) (fun r => r.G.N.g ^ 2)

/-- Lives of a structure for a fixed date: no `renew`; it may be asked at any later date, and one `finish` at the end. -/
def Once (r : Life) : Prop := ∀ c ∈ r.cs, c.2 ≠ .renew

/-- **lem:fixed** for the extended legs of the sources; no bound on the points, on the events or the lifetime. -/
def FixedLegClaims (A : SMaker) : Prop :=
  SideClaims E ω K A (fun _ r => Once r) (fun r => 1 + r.G.Z.length + r.G.src.length) (fun _ _ => 0) (fun r => 1 + r.G.Z.length + r.G.src.length) (fun G => legShape G.I G.src G.i₀)
    (fun W G => legsAt W G.I G.src G.i₀) (fun r => r.G.N.g) (fun r => r.G.N.g ^ 2)

/-- **lem:fixed** for the extended transfer on all heights of the place. -/
def FixedTransClaims (A : SMaker) : Prop :=
  SideClaims E ω K A (fun _ r => Once r ∧ r.G.src = []) (fun r => 1 + r.G.Z.length) (fun _ _ => 0) (fun r => 1 + r.G.Z.length) (fun G => full G.I.d G.I.e G.I.d G.I.e)
    (fun W G => transAt W G.I) (fun r => r.G.N.g) (fun r => r.G.N.g ^ 2)

end claims

end RangeLIS.Short
