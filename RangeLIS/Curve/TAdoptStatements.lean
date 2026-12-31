import RangeLIS.Curve.TAdoptDefs
import RangeLIS.Curve.TRawStatements

/-!
# T2, across the adoptions of a fixed high cell: the statements (contracts)

**Paper:** `lem:adoptions`, `lem:edges`.

| text | here |
|---|---|
| the hypotheses: adoption dates, `c > 0` in a completed interval, entries at a date and screens inside an interval at `≲ 1+b+P`, `≲ k` flags | `Adopted.Good` with `φ k` flags inside an interval |
| (10): "This gives the same flag bound and cost `≲ 1+b+P+k`" | `AcrossGood`: at most `(φ+2) k` flags; for two dates in any order |
| "With additional cost `≲ 1+r` at every adoption of a layer with `r` pivots" | `EdgeTreeGood` |
| "one can recover … for `≲ 1+P+k` per layer" | `EdgeLineGood`, one layer: all runs of the change of the maximum |
| "more than half the layers give exactly `T_t(x_*,j)-T_u(x_*,j)` at every `j`"; "After combining layers each line has at most `2k` internal jumps" | `EdgeGood`: the runs of the true line, at most `2k+1` of them |
| "all preceding arguments apply verbatim" for a fixed terminal | `back_good`: the screens after turning; `EdgeGood` is used for both |
| the four lines (7) at the ends of `X × Z` | `EdgesGood`, from the assumptions `Standing` on a high cell through its life |

**Proved in the files `R*.lean`**: R1 `SumGood`, R2 `LineGood`, R3 `RunsGood`.  The price of R3 multiplies the additive price of the screen, here `κ (P+k)`, by `κ` once more; so the comparisons have one factor `κ + 1` more than the text, which is inside `≲`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open RangeLIS.BelowHalf.Meet (Shape Mat Rising Top)
open DynLIS.CubeOuter (Price lg)

/-! ### Any two dates -/

/-- The number of actual events after the date `u` and up to `t`; `ev s`: of those between `s` and `s+1`. -/
def evs (ev : ℕ → ℕ) (u t : ℕ) : ℕ := ∑ s ∈ Finset.Ico u t, ev s

/-- **One leg through its adoptions until the date `now`**: `at_ i` the date of the adoption `i` (`0`: the birth), `M s` the leg at the date `s`, `Pa` the allowance `P` of the cell, `H` the most events of an interval, `φ k` the most flags of a screen inside an interval. -/
structure Adopted.Good (E : Adopted) (S : Shape) (M : ℕ → Mat) (ev at_ : ℕ → ℕ) (now κ φ Pa H : ℕ) : Prop where
  dates : StrictMono at_
  find : ∀ s, at_ 0 ≤ s → s ≤ now → at_ (E.find s).val ≤ s ∧ s < at_ ((E.find s).val + 1) ∧ (E.find s).cost ≤ κ
  date : ∀ i, at_ i ≤ now → (E.date i).val = at_ i ∧ (E.date i).cost ≤ κ
  /-- "For each completed interval of `c>0` events on the cell's span store the R1 indices" -/
  index : ∀ i, at_ (i + 1) ≤ now → 1 ≤ evs ev (at_ i) (at_ (i + 1)) ∧ Exact (E.index i) S (fun p j => M (at_ (i + 1)) p j - M (at_ i) p j) κ
  /-- "At a given date find the actual entries." -/
  now_ : ∀ s, at_ 0 ≤ s → s ≤ now → ∀ L : List (ℤ × ℤ), (∀ x ∈ L, S.Feas x.1 x.2) → OrderedPts L →
    (E.now s L).val = L.map (fun x => M s x.1 x.2) ∧ (E.now s L).cost ≤ κ * (L.length + 1 + Pa)
  /-- "For any two dates there screen the difference", "within an adoption interval, including its endpoint before any renewal" -/
  near : ∀ i u t, at_ i ≤ u → u ≤ t → t ≤ at_ (i + 1) → t ≤ now → ∀ L : List Box, (∀ b ∈ L, b.In S) → Ordered L →
    List.Forall₂ (fun b o => ∀ c ∈ o, ∀ p j, b.Has p j → M t p j - M u p j = c) L (E.near u t L).val ∧
      (E.near u t L).val.countP Option.isNone ≤ φ * evs ev u t ∧ (E.near u t L).cost ≤ κ * (L.length + 1 + Pa)
  /-- "Let the maximum interval length be `H ≤ P`, also for its unfinished part." -/
  short : ∀ i t, at_ i ≤ t → t ≤ at_ (i + 1) → t ≤ now → evs ev (at_ i) t ≤ H
  allow : H ≤ Pa ∧ 1 ≤ Pa
  /-- the events are masks through matrices of increasing differences (`leg_path`) -/
  path : ∀ u t, at_ 0 ≤ u → u ≤ t → t ≤ now → Path S (evs ev u t) (M u) (M t)

/-- **T2 (10)**: the entries of the change and its screen for any two dates of the life, in any order. -/
def AcrossGood (P : Price) : Prop := ∀ (n κ φ Pa H now : ℕ) (r₀ r₁ c₀ c₁ : ℤ) (E : Adopted) (M : ℕ → Mat) (ev at_ : ℕ → ℕ), r₀ ≤ r₁ → r₁ - r₀ ≤ n → c₀ ≤ c₁ → c₁ - c₀ ≤ n →
  E.Good (full r₀ r₁ c₀ c₁) M ev at_ now κ φ Pa H → ∀ v s, at_ 0 ≤ v → v ≤ now → at_ 0 ≤ s → s ≤ now → let k := evs ev (min v s) (max v s)
    (E.between v s).Good (full r₀ r₁ c₀ c₁) (fun p j => M s p j - M v p j) (P.unit n κ) ((φ + 2) * k) (P.unit n κ * (Pa + k))

/-! ### One layer from a fixed end -/

/-- The first and the last winner of the weights `b` and the matrix `M` on every interval of pivots. -/
def EdgeTreeGood (P : Price) : Prop := ∀ (n κ : ℕ) (r₀ r₁ c₀ c₁ : ℤ) (w : ℤ → Steps ℤ) (m : Entry) (b : ℤ → ℤ) (M : Mat), r₀ ≤ r₁ → r₁ - r₀ ≤ n → c₀ ≤ c₁ → c₁ - c₀ ≤ n →
  Rising (full r₀ r₁ c₀ c₁) M → (∀ p, r₀ ≤ p → p ≤ r₁ → (w p).val = b p ∧ (w p).cost ≤ κ) → m.Reads (full r₀ r₁ c₀ c₁) M κ → let T := edgeTreeT r₀ r₁ c₀ c₁ w m
    (∀ i d, Pick.Good (edgePick r₀ r₁ c₀ c₁ w m T.val) ⟨i, i, r₀, r₁, c₀, c₁, d⟩ (fun _ => b) M (P.unit n κ)) ∧ T.cost ≤ P.unit n κ * ((r₁ - r₀).toNat + 1)

/-- **One layer for a fixed end, through its life**: `b s` the weights and `M s` the extended matrix at the date `s`; `last u` the date of the latest adoption at or before `u`, with at most `H` events in between.  Nothing is said if there is no eligible pivot. -/
structure Edge.Good (E : Edge) (b : ℕ → ℤ → ℤ) (M : ℕ → Mat) (ev last : ℕ → ℕ) (birth now n κ φ Pa H : ℕ) : Prop where
  axes : (⟨E.r₀, E.r₁, E.c₀, E.c₁, E.d⟩ : Axes).Good n
  find : ∀ u, birth ≤ u → u ≤ now → ((E.find u).val = last u ∧ (E.find u).cost ≤ κ) ∧ (birth ≤ last u ∧ last u ≤ u) ∧ evs ev (last u) u ≤ H
  allow : H ≤ Pa ∧ 1 ≤ Pa
  /-- "at an adoption `v` store a tree" -/
  tree : ∀ u, birth ≤ u → u ≤ now → (E.tree (last u)).val = (edgeTreeT E.r₀ E.r₁ E.c₀ E.c₁ (E.w (last u)) (E.m (last u))).val ∧ (E.tree (last u)).cost ≤ κ
  w : ∀ u, birth ≤ u → u ≤ now → ∀ p, E.r₀ ≤ p → p ≤ E.r₁ → (E.w (last u) p).val = b (last u) p ∧ (E.w (last u) p).cost ≤ κ
  m : ∀ u, birth ≤ u → u ≤ now → (E.m (last u)).Reads (full E.r₀ E.r₁ E.c₀ E.c₁) (M (last u)) κ
  /-- the change of the weights, as a matrix with the single row `o` -/
  dw : ∀ v s, birth ≤ v → v ≤ s → s ≤ now → (E.dw v s).Good (full E.o E.o E.r₀ E.r₁) (fun _ p => b s p - b v p) κ (φ * evs ev v s) (κ * (Pa + evs ev v s)) ∧
    Masks (full E.o E.o E.r₀ E.r₁) (evs ev v s) fun _ p => b s p - b v p
  dm : ∀ v s, birth ≤ v → v ≤ s → s ≤ now → (E.dm v s).Good (full E.r₀ E.r₁ E.c₀ E.c₁) (fun p j => M s p j - M v p j) κ (φ * evs ev v s) (κ * (Pa + evs ev v s)) ∧
    Path (full E.r₀ E.r₁ E.c₀ E.c₁) (evs ev v s) (M v) (M s)

/-- **The change of the maximum of one layer** between any two dates `u ≤ t`, for `≲ 1+P+k`. -/
def EdgeLineGood (P : Price) : Prop := ∀ (n κ φ Pa H birth now : ℕ) (E : Edge) (b : ℕ → ℤ → ℤ) (M : ℕ → Mat) (ev last : ℕ → ℕ) (G : ℕ → ℤ → ℤ), E.r₀ ≤ E.r₁ →
  E.Good b M ev last birth now n κ φ Pa H → (∀ s, birth ≤ s → s ≤ now → Top (full E.r₀ E.r₁ E.c₀ E.c₁) (b s) (M s) (G s)) → ∀ u t, birth ≤ u → u ≤ t → t ≤ now → let r := E.lineT u t
    BelowHalf.Store.Splits (fun j => G t j - G u j) E.c₁ E.c₀ r.val ∧ r.val.length ≤ 8 * (Pa + evs ev u t) + 2 ∧ r.cost ≤ P.unit n κ * (κ + 1) * (φ + 1) * (Pa + evs ev u t)

/-- `v` is the greatest value of the layer at the free coordinate `j`. -/
def Edge.Gets (E : Edge) (b : ℤ → ℤ) (M : Mat) (j v : ℤ) : Prop := IsGreatest {a | ∃ p, (E.r₀ ≤ p ∧ p ≤ E.r₁) ∧ a = b p + M p j} v

/-- **The change of the true line `L`** from all layers: at each date and each `j` at least 99 of 100 layers get the value of the line. -/
def EdgeGood (P : Price) : Prop := ∀ (ι : Type) (n κ φ Pa H birth now : ℕ) (c₀ c₁ : ℤ) (Es : List ι) (e : ι → Edge) (b : ι → ℕ → ℤ → ℤ) (M : ι → ℕ → Mat) (ev : ℕ → ℕ) (last : ι → ℕ → ℕ) (L : ℕ → ℤ → ℤ), c₀ ≤ c₁ →
  (∀ i ∈ Es, ((e i).c₀ = c₀ ∧ (e i).c₁ = c₁) ∧ ((e i).r₀ ≤ (e i).r₁ → (e i).Good (b i) (M i) ev (last i) birth now n κ φ Pa H)) → 0 < Es.length →
  (∀ s j, birth ≤ s → s ≤ now → c₀ ≤ j → j ≤ c₁ → 100 * Nat.card {γ : Fin Es.length // ¬ (e (Es.get γ)).Gets (b (Es.get γ) s) (M (Es.get γ) s) j (L s j)} ≤ Es.length) →
  ∀ u t o, birth ≤ u → u ≤ t → t ≤ now → Masks (full o o c₀ c₁) (evs ev u t) (fun _ j => L t j - L u j) → 1 ≤ Pa → let r := edgeT c₀ c₁ (Es.map e) u t
    Runs (fun j => L t j - L u j) c₀ c₁ r.val ∧ r.val.length ≤ 2 * evs ev u t + 1 ∧ r.cost ≤ P.unit n κ * (κ + 1) * (φ + 1) * (Es.length + 1) ^ 2 * (Pa + evs ev u t)

/-! ### Turning -/

/-- `D' p x = D (-x) (-p)`. -/
def back (D : Mat) : Mat := fun p x => D (-x) (-p)

/-- "Reverse the orders … and use the transpose": the screens stay right. -/
def BackGood : Prop := ∀ (r₀ r₁ c₀ c₁ : ℤ) (D : Mat) (Q : Screen) (κ φ ρ : ℕ), Q.Good (full r₀ r₁ c₀ c₁) D κ φ ρ → Q.back.Good (full (-c₁) (-c₀) (-r₁) (-r₀)) (back D) (5 * κ + 20) φ ρ

/-! ### The four lines of a high cell -/

/-- **A high cell `z = X × Z` through its life**, from `birth` to `now`: `T s` its raw score; `ht l p` the height of a pivot; `A l s`, `C l s` the extended legs. -/
structure Standing (z : Box) (E : List StandLayer) (T : ℕ → Mat) (A C : StandLayer → ℕ → Mat) (ht : StandLayer → ℤ → ℤ) (ev : ℕ → ℕ) (at_ : StandLayer → ℕ → ℕ) (birth now n κ φ Pa H η : ℕ) (Λ : ℤ) : Prop where
  some : 0 < E.length ∧ z.r₁ ≤ z.r₂ ∧ z.c₁ ≤ z.c₂ ∧ z.r₂ - z.r₁ ≤ n ∧ z.c₂ - z.c₁ ≤ n
  /-- "keep duplicates and count empty layers": a layer without a pivot has `p₁ = p₀ - 1` -/
  axes : ∀ l ∈ E, (l.p₀ ≤ l.p₁ + 1 ∧ l.p₁ - l.p₀ ≤ n ∧ l.p₁ - l.p₀ < 2 ^ l.d) ∧ z.r₂ - z.r₁ < 2 ^ l.d ∧ z.c₂ - z.c₁ < 2 ^ l.d ∧ l.d ≤ lg n + 1
  legs : ∀ l ∈ E, at_ l 0 = birth ∧ l.A.Good (full z.r₁ z.r₂ l.p₀ l.p₁) (A l) ev (at_ l) now κ φ Pa H ∧ l.C.Good (full l.p₀ l.p₁ z.c₁ z.c₂) (C l) ev (at_ l) now κ φ Pa H
  reads : ∀ l ∈ E, ∀ i, at_ l i ≤ now → (l.rA (at_ l i)).Reads (full z.r₁ z.r₂ l.p₀ l.p₁) (A l (at_ l i)) κ ∧ (l.rC (at_ l i)).Reads (full l.p₀ l.p₁ z.c₁ z.c₂) (C l (at_ l i)) κ
  /-- the eligible pivots: "Restrict to pivots below or at the terminal" -/
  first : ∀ l ∈ E, ∀ s p, l.p₀ ≤ p → p ≤ l.p₁ → (ends z false s ≤ ht l p ↔ l.end_ false s ≤ p) ∧ (ht l p ≤ ends z true s ↔ p ≤ l.end_ true s)
  bounds : ∀ l ∈ E, ∀ s, l.p₀ ≤ l.end_ false s ∧ l.end_ true s ≤ l.p₁
  /-- the trees of the two kinds of ends, stored at the adoptions -/
  trees : ∀ l ∈ E, ∀ s i, at_ l i ≤ now → let v := at_ l i; (∀ e, e = l.fromStart z s ∨ e = l.fromEnd z s → (e.tree v).val = (edgeTreeT e.r₀ e.r₁ e.c₀ e.c₁ (e.w v) (e.m v)).val ∧ (e.tree v).cost ≤ κ)
  /-- "the steep extension guarantees that a feasible maximum wins": for every layer every pivot gives at most the raw score, and a pivot that is not eligible gives less (`legs_offer`) -/
  offer : ∀ l ∈ E, ∀ s x j p, birth ≤ s → s ≤ now → z.Has x j → l.p₀ ≤ p → p ≤ l.p₁ → A l s x p + C l s p j ≤ T s x j ∧ (¬ (x ≤ ht l p ∧ ht l p ≤ j) → A l s x p + C l s p j < T s x j)
  /-- H continues the inputs below their clips with the slope `Λ`, the same for all cells of a group; no first leg falls faster (`leg_slope`) -/
  slope : 1 ≤ Λ ∧ ∀ l ∈ E, ∀ s x p, birth ≤ s → s ≤ now → z.r₁ ≤ x → x < z.r₂ → l.p₀ ≤ p → p ≤ l.p₁ → A l s x p - Λ ≤ A l s (x + 1) p
  /-- "By coverage more than half the layers give exactly …": at most the part `1/η` misses, `η ≥ 100` here and a power of the logarithm in H -/
  sample : 100 ≤ η
  cover : ∀ s x j, birth ≤ s → s ≤ now → z.Has x j → η * Nat.card {γ : Fin E.length // ¬ ∃ p, ((E.get γ).p₀ ≤ p ∧ p ≤ (E.get γ).p₁) ∧ (x ≤ ht (E.get γ) p ∧ ht (E.get γ) p ≤ j) ∧
    A (E.get γ) s x p + C (E.get γ) s p j = T s x j} ≤ E.length
  masks : ∀ u t, birth ≤ u → u ≤ t → t ≤ now → Masks (full z.r₁ z.r₂ z.c₁ z.c₂) (evs ev u t) fun x j => T t x j - T u x j

/-- **T2, the edge comparisons**: all four lines (7) between any two dates of the life, as S4 asks for them (`RawS.Good.edges`). -/
def EdgesGood (P : Price) : Prop := ∀ (n κ φ Pa H η birth now : ℕ) (Λ : ℤ) (z : Box) (E : List StandLayer) (T : ℕ → Mat) (A C : StandLayer → ℕ → Mat) (ht : StandLayer → ℤ → ℤ) (ev : ℕ → ℕ) (at_ : StandLayer → ℕ → ℕ),
  Standing z E T A C ht ev at_ birth now n κ φ Pa H η Λ → ∀ u t, birth ≤ u → u ≤ t → t ≤ now → ∀ s,
    (Runs (fun x => T t x (ends z true s) - T u x (ends z true s)) z.r₁ z.r₂ (edgesT z E u t false s).val ∧
      Runs (fun j => T t (ends z false s) j - T u (ends z false s) j) z.c₁ z.c₂ (edgesT z E u t true s).val) ∧
    ∀ a, (edgesT z E u t a s).val.length ≤ 2 * evs ev u t + 1 ∧ (edgesT z E u t a s).cost ≤ P.unit n κ * (κ + 1) * (φ + 3) * (E.length + 1) ^ 2 * (Pa + evs ev u t)

end RangeLIS.Curve
