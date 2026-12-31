import RangeLIS.Curve.GRuns

/-!
# The short proof, §11.4: one column (lem:one-column), the program

"For the requests we halve the list. … the least best pivots do not decrease with `j`. So at each depth we have an ordered list of intervals `I_j` of pivots, between the results of the solved neighbours. On the segments
`{x_j} × I_j` and `I_j × {z}` we find `ΔA` and `ΔC` by runs … In each part the old selector finds the best pivot, and we compare the present values."

| text | here |
|---|---|
| the old selector, asked for the site `x` and the pivots `l … r` | `pick x l r` : the maximum and the least best pivot |
| the services of `ΔA` (sites × pivots) and `ΔC` (pivots × ends) | the screens `QA`, `QC` |
| a present interval of requests with its interval of pivots | `Ask` |
| the parts on which both are constant; comparing | `plusT`, `scanT` (the first of equal values stays, so the answer is the least pivot) |
| one depth; all depths | `colStep`; `oneColT` |

The middle request of an interval is solved and handed to the left half, so the halves are `a … m` and `m+1 … b`.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Steps
open RangeLIS.Curve
open RangeLIS.BelowHalf.Meet (Shape Mat Rising)
open RangeLIS.BelowHalf.Store (Splits)
open RangeLIS.Curve.One (plusT plusT_spec)

/-- The requests number `a … b`, whose least best pivots are in `l … r`. -/
structure Ask where
  (a b : ℕ)
  (l r : ℤ)

/-- The middle request. -/
def Ask.mid (t : Ask) : ℕ := (t.a + t.b) / 2

/-- The best value over all runs, and the first row where it is attained. -/
def scanT (pick : ℤ → ℤ → Steps (ℤ × ℤ)) : List Piece → Steps (ℤ × ℤ)
  | [] => do tick; return (0, 0)
  | [p] => do
    tick
    let u ← pick p.1 p.2.1
    return (u.1 + p.2.2, u.2)
  | p :: q :: P => do
    tick
    let u ← pick p.1 p.2.1
    let v ← scanT pick (q :: P)
    return if u.1 + p.2.2 < v.1 then v else (u.1 + p.2.2, u.2)

/-- What an interval of requests becomes, from the answer of its middle. -/
def Ask.turn (t : Ask) (u : ℤ × ℤ) : Turn Ask (List (ℤ × ℤ)) Unit :=
  if t.a = t.b then .done [u] else .split ⟨t.a, t.mid, t.l, u.2⟩ ⟨t.mid + 1, t.b, u.2, t.r⟩ ()

def askTurnT (pick : ℤ → ℤ → ℤ → Steps (ℤ × ℤ)) (X : Array ℤ) : List Ask → List (List Piece) → List (List Piece) → Steps (List (Turn Ask (List (ℤ × ℤ)) Unit))
  | t :: L, P :: As, R :: Cs => do
    tick
    let V ← plusT P R
    let u ← scanT (pick (X.getD t.mid 0)) V
    let r ← askTurnT pick X L As Cs
    return t.turn u :: r
  | _, _, _ => do tick; return []

/-- One depth. -/
def colStep (QA QC : Screen) (pick : ℤ → ℤ → ℤ → Steps (ℤ × ℤ)) (z : ℤ) (e : ℕ) (X : Array ℤ) (L : List Ask) : Steps (List (Turn Ask (List (ℤ × ℤ)) Unit)) := do
  let V ← mapL (fun t : Ask => (⟨t.l, t.r, X.getD t.mid 0⟩ : Line)) L
  let W ← mapL (fun t : Ask => (⟨t.l, t.r, z⟩ : Line)) L
  let P ← linesT QA.turn e V
  let R ← linesT QC e W
  askTurnT pick X L P R

/-- **The requests of lem:one-column**: for the sites `xs` (not decreasing) the largest `A(x,p) + C(p,z)` over the pivots `r₀ … r₁`, and the least pivot where it is attained.  `2 ℓ ≤ 2 ^ d`, `2 (r₁ - r₀) + 2 ≤ 2 ^ e`. -/
def oneColT (QA QC : Screen) (pick : ℤ → ℤ → ℤ → Steps (ℤ × ℤ)) (r₀ r₁ z : ℤ) (d e : ℕ) (xs : List ℤ) : Steps (List (ℤ × ℤ)) := do
  let X ← toArrayL xs
  tick
  if X.size = 0 then return []
  else do
    let A ← batchT (colStep QA QC pick z e X) (fun _ => appendL) d [⟨0, X.size - 1, r₀, r₁⟩]
    return A.headD []

/-! ### The scan -/

theorem first_join {l m r x y : ℤ} {f : ℤ → ℤ} (h : High.First l m f x) (h' : High.First (m + 1) r f y) (hm : l ≤ m + 1) (hr : m ≤ r) :
    (f x < f y → High.First l r f y) ∧ (¬f x < f y → High.First l r f x) := by
  obtain ⟨⟨⟨x1, x2⟩, x3⟩, x4⟩ := h
  obtain ⟨⟨⟨y1, y2⟩, y3⟩, y4⟩ := h'
  constructor <;> intro c
  · refine ⟨⟨⟨by omega, y2⟩, fun t t1 t2 => ?_⟩, fun t ht => ?_⟩
    · rcases le_or_gt t m with k | k
      · exact (x3 t t1 k).trans c.le
      · exact y3 t (by omega) t2
    · obtain ⟨⟨t1, t2⟩, t3⟩ := ht
      rcases le_or_gt t m with k | k
      · have := x3 t t1 k
        have := t3 y (by omega) y2
        omega
      · exact y4 t ⟨⟨by omega, t2⟩, fun s s1 s2 => t3 s (by omega) s2⟩
  · refine ⟨⟨⟨x1, by omega⟩, fun t t1 t2 => ?_⟩, fun t ht => ?_⟩
    · rcases le_or_gt t m with k | k
      · exact x3 t t1 k
      · exact (y3 t (by omega) t2).trans (not_lt.1 c)
    · obtain ⟨⟨t1, t2⟩, t3⟩ := ht
      rcases le_or_gt t m with k | k
      · exact x4 t ⟨⟨t1, k⟩, fun s s1 s2 => t3 s s1 (by omega)⟩
      · omega

/-- `pick` gives the maximum and the least best row of `G` on the intervals inside `l … r`. -/
def Picks (pick : ℤ → ℤ → Steps (ℤ × ℤ)) (G : ℤ → ℤ) (c : ℕ) (l r : ℤ) : Prop :=
  ∀ u v, l ≤ u → u ≤ v → v ≤ r → (High.First u v G (pick u v).val.2 ∧ (pick u v).val.1 = G (pick u v).val.2) ∧ (pick u v).cost ≤ c

theorem Picks.shift {pick : ℤ → ℤ → Steps (ℤ × ℤ)} {G D : ℤ → ℤ} {c : ℕ} {l r u v w : ℤ} (h : Picks pick G c l r) (h1 : l ≤ u) (h2 : u ≤ v) (h3 : v ≤ r) (hD : ∀ i, u ≤ i → i ≤ v → D i = w) :
    High.First u v (fun p => G p + D p) (pick u v).val.2 ∧ (pick u v).val.1 + w = G (pick u v).val.2 + D (pick u v).val.2 := by
  obtain ⟨⟨a, b⟩, -⟩ := h u v h1 h2 h3
  obtain ⟨⟨⟨x1, x2⟩, x3⟩, x4⟩ := a
  refine ⟨⟨⟨⟨x1, x2⟩, fun t t1 t2 => ?_⟩, fun t ht => x4 t ⟨ht.1, fun s s1 s2 => ?_⟩⟩, by rw [b, hD _ x1 x2]⟩
  · have := x3 t t1 t2
    simp only [hD t t1 t2, hD _ x1 x2]; omega
  · have := ht.2 s s1 s2
    simp only [hD t ht.1.1 ht.1.2, hD s s1 s2] at this; omega

theorem scan_spec {pick : ℤ → ℤ → Steps (ℤ × ℤ)} {G D : ℤ → ℤ} {c : ℕ} {r : ℤ} : ∀ (P : List Piece) (l : ℤ), l ≤ r → Picks pick G c l r → Splits D r l P →
    (High.First l r (fun p => G p + D p) (scanT pick P).val.2 ∧ (scanT pick P).val.1 = G (scanT pick P).val.2 + D (scanT pick P).val.2) ∧ (scanT pick P).cost ≤ (c + 1) * P.length
  | [], l, hl, _, H => absurd H (not_lt.2 hl)
  | [p], l, hl, h, H => by
    obtain ⟨⟨p1, p2, p3⟩, p4, p5⟩ := H
    have e : p.2.1 = r := by have : r < p.2.1 + 1 := p5; omega
    rw [e] at p4
    have := h.shift le_rfl hl le_rfl p4
    have k := (h l r le_rfl hl le_rfl).2
    simp only [scanT, val_bind, cost_bind, cost_tick, val_pure, cost_pure, p1, e, List.length_singleton]
    exact ⟨this, by omega⟩
  | p :: q :: P, l, hl, h, H => by
    obtain ⟨⟨p1, p2, p3⟩, p4, p5⟩ := H
    have lt : p.2.1 + 1 ≤ r := by have := p5.1; omega
    obtain ⟨⟨i1, i2⟩, i3⟩ := scan_spec (q :: P) (p.2.1 + 1) lt (fun u v h1 h2 h3 => h u v (by omega) h2 h3) p5
    obtain ⟨s1, s2⟩ := h.shift le_rfl p2 p3 p4
    have k := (h l p.2.1 le_rfl p2 p3).2
    obtain ⟨j1, j2⟩ := first_join s1 i1 (by omega) p3
    rw [← s2, ← i2] at j1 j2
    rw [scanT]
    simp only [val_bind, cost_bind, cost_tick, val_pure, cost_pure, p1]
    refine ⟨?_, by simp only [List.length_cons] at i3 ⊢; rw [Nat.mul_succ]; omega⟩
    split_ifs with w
    · exact ⟨j1 w, i2⟩
    · exact ⟨j2 w, s2⟩

/-! ### One turn of the list -/

/-- What the runs of `ΔA` and `ΔC` on `t.l … t.r` give for the middle request. -/
def MidOk (f : ℕ → ℤ → ℤ) (t : Ask) (T : Turn Ask (List (ℤ × ℤ)) Unit) : Prop := ∃ u, T = t.turn u ∧ High.First t.l t.r (f t.mid) u.2 ∧ u.1 = f t.mid u.2

theorem askTurn_spec {pick : ℤ → ℤ → ℤ → Steps (ℤ × ℤ)} {X : Array ℤ} {G DA DC : ℕ → ℤ → ℤ} {c : ℕ} : ∀ {L : List Ask} {As Cs : List (List Piece)},
    (∀ t ∈ L, t.l ≤ t.r ∧ Picks (pick (X.getD t.mid 0)) (G t.mid) c t.l t.r) → List.Forall₂ (fun t P => Splits (DA t.mid) t.r t.l P) L As → List.Forall₂ (fun t P => Splits (DC t.mid) t.r t.l P) L Cs →
    List.Forall₂ (MidOk fun j p => G j p + (DA j p + DC j p)) L (askTurnT pick X L As Cs).val ∧ (askTurnT pick X L As Cs).cost ≤ (c + 2) * (tot As + tot Cs) + 2 * L.length + 1
  | [], [], [], _, _, _ => ⟨List.Forall₂.nil, by simp [askTurnT]⟩
  | t :: L, P :: As, R :: Cs, h, List.Forall₂.cons a1 a2, List.Forall₂.cons c1 c2 => by
    obtain ⟨i1, i2⟩ := askTurn_spec (fun t ht => h t (List.mem_cons_of_mem _ ht)) a2 c2
    obtain ⟨h1, h2⟩ := h t List.mem_cons_self
    obtain ⟨p1, p2, p3⟩ := plusT_spec _ P R t.l rfl (by omega) a1 c1
    obtain ⟨s1, s2⟩ := scan_spec _ t.l h1 h2 p1
    have m := Nat.mul_le_mul_left (c + 1) p2
    simp only [askTurnT, val_bind, cost_bind, cost_tick, val_pure, cost_pure]
    refine ⟨List.Forall₂.cons ⟨_, rfl, s1⟩ i1, ?_⟩
    simp only [tot, List.map_cons, List.sum_cons, List.length_cons] at i2 ⊢
    have : (c + 2) * (P.length + (As.map List.length).sum + (R.length + (Cs.map List.length).sum)) = (c + 1) * (P.length + R.length) + (P.length + R.length) + (c + 2) * ((As.map List.length).sum + (Cs.map List.length).sum) := by ring
    omega

end RangeLIS.Short
