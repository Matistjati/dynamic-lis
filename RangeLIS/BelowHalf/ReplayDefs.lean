module

public import RangeLIS.BelowHalf.RouteHighDefs

/-!
# Part 9: outer low terms with one replay for each query, program (definitions only)

Statements: `ReplayGood.lean` (queries), `ReplayCapture.lean`, `ReplayPush.lean`, `ReplayBuild.lean`; the whole term: `ReplayTerm.lean`. The term has the span `(l, w]` and the divider `c`: starts `l … c`, ends `c … w`.

**State** (`Low`). Two families with one source each. `fwd`: from `(0, l)` through all columns, with the points of the span; it is never installed anew between two captures. `rot`: on the
reflected grid from `(0, Y - c)`, with the points of height at most `c`; its last vector at `Y - t` is `q(t) = H(t, c)`. `saved`: one strand for each level of `q` at the last capture;
`q₀`: the last vector of `rot` at that time. `log`: the phases since then, the last one first.

* `Low.capture`: pieces of `fwd` of age `⌈T/2⌉` or more are installed anew; then `sweep` (`RouteKit.lean`), and a fresh log.
* `Low.push`: both families, one entry in the log; a capture after `D` phases.
* `Low.ask`: the strand with the number `q₀(l) - q₀(i)`, then `replay` for this one start `i`, then one reading at `j`.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Route

open Steps WaveLIS

variable {ρ γ τ ν σ : Type}

structure Low (ρ γ τ ν : Type) where
  Y : ℤ
  X : ℤ
  l : ℤ
  c : ℤ
  fwd : Family ρ γ ν
  rot : Family ρ γ ν
  saved : Array (Strand ρ γ ν)
  q₀ : ρ
  log : List (Entry γ τ)
  count : ℕ

namespace Low

/-- The change of `q` from that of the reflected vector. -/
def turnW (Y l c : ℤ) (e : Wave) : Wave := ⟨e.up, max l (Y - e.hi), min c (Y - e.lo)⟩

/-- The same for the list of all changes, which has one entry, or none if the reflected family did not change. -/
def turnsW (Y l c : ℤ) : List Wave → Wave
  | [] => .none
  | e :: _ => turnW Y l c e

/-- New installations where they are due, all strands of the present time, an empty log. -/
def capture (K : Kit ρ γ τ ν) (T : ℕ) (L : Low ρ γ τ ν) : Steps (Low ρ γ τ ν) := do
  let f ← L.fwd.refresh K ((T + 1) / 2)
  match f.lines, L.rot.lines with
  | F :: _, B :: _ =>
    let v ← K.rd B.run.out (L.Y - L.l)
    let ss ← sweep K (fun t => K.rd B.run.out (L.Y - t)) L.l L.c v.toNat F.run
    let a ← toArrayL ss
    return { L with fwd := f, saved := a, q₀ := B.run.out, log := [], count := 0 }
  | _, _ => return L

/-- The point `z` in the span comes or goes. -/
def push (K : Kit ρ γ τ ν) (T D : ℕ) (L : Low ρ γ τ ν) (z : Point) (up : Bool) : Steps (Low ρ γ τ ν) := do
  let b ← if z.2 ≤ L.c then L.rot.push K T (turnP L.X L.Y z) up [] else pure (L.rot, [])
  let f ← L.fwd.edit K z up []
  match f.2.1 with
  | none => return L
  | some e =>
    let dq := turnsW L.Y L.l L.c b.2
    let L' := { L with fwd := f.1, rot := b.1, log := ⟨dq, z.1, e.1, e.2⟩ :: L.log, count := L.count + 1 }
    if D ≤ L.count + 1 then L'.capture K T else return L'

/-- `H(i, j)` for `l ≤ i ≤ c ≤ j`. -/
def ask (K : Kit ρ γ τ ν) (L : Low ρ γ τ ν) (i j : ℤ) : Steps ℤ := do
  let v ← K.rd L.q₀ (L.Y - L.l)
  let u ← K.rd L.q₀ (L.Y - i)
  match L.saved[(v - u).toNat]? with
  | none => return 0
  | some s =>
    let s' ← replay K L.l i L.log s
    K.rd s'.out j

/-- `d` is the width of a piece; `Z` are the points of the span, by column; `c` is the divider. -/
def build (K : Kit ρ γ τ ν) (S : Start σ ρ) (T : ℕ) (d X Y l c w : ℤ) (Z : List Point) : Steps (Low ρ γ τ ν) := do
  let cuts ← cutsOf d X 0 []
  let o ← S.build [(0, l)] Z
  let f ← Family.build K (S.root w o) l w 0 cuts [(0, l)] Z
  let Z' ← filterL (fun z => decide (z.2 ≤ c)) Z
  let Zr ← turnS X Y Z'
  let o' ← S.build [(0, Y - c)] Zr
  let b ← Family.build K (S.root (Y - l) o') (Y - c) (Y - l) 0 cuts [(0, Y - c)] Zr
  let q ← S.root (Y - l) o' 0 (0, Y - c) X
  let a ← toArrayL []
  capture K T ⟨Y, X, l, c, f, b, a, q, [], 0⟩

end Low

end RangeLIS.BelowHalf.Route
