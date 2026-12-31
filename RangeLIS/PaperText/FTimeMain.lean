import RangeLIS.PaperText.FTimeReal

/-!
# `lem:route` with its times

`lem_route_time`: the procedure `Route` of the text as a counted program, with the small piece, the stores and the static scores of the library.
`lem_route_time_event` (what one event returns) is in `FTimeTiling.lean`, `lem_route_time_tiling` (the times for the division of `lem:tiling`) in `FTimeFit.lean`, and `layer_routes_time` (both routes of a layer) in `FTimeLayer.lean`.
-/

namespace RangeLIS.PaperText.Below
open Finset RangeLIS.Steps
open RangeLIS.BelowHalf.Route (Kit KitInv Wave)
open RangeLIS.BelowHalf.Piece (pieceGood)
open DynLIS.CubeOuter (lg)

/-- `Õ(1)`: a constant times a power of the logarithm of `n`, with the number `Q` of random numbers and the number `c₀` of pieces in a slot. -/
def polylog (c e n Q c₀ : ℕ) : ℕ := c * lg n ^ e * (Q + 1) ^ 2 * (c₀ + 1)

theorem polylog_mono {c e n Q c₀ c₀' : ℕ} (h : c₀ ≤ c₀') : polylog c e n Q c₀ ≤ polylog c e n Q c₀' := Nat.mul_le_mul_left _ (by omega)

/-- The price of an operation is polylogarithmic. -/
theorem kitPrice_le (Pr : DynLIS.CubeOuter.Price) : ∃ c e : ℕ, ∀ n Q c₀, 20 * kitPrice Pr n Q * (c₀ + 1) + 1 ≤ polylog c e n Q c₀ := by
  refine ⟨20 * (8 * (Pr.c * (rootPrice.1.c + 1) + rootPrice.1.c + 1) + 5) + 1, Pr.e + rootPrice.1.e + 1, fun n Q c₀ => ?_⟩
  have l1 : 1 ≤ lg n := by unfold DynLIS.CubeOuter.lg; omega
  unfold kitPrice polylog DynLIS.CubeOuter.Price.unit
  generalize lg n = l at *
  generalize Pr.c = a
  generalize rootPrice.1.c = b
  generalize Pr.e = x
  generalize rootPrice.1.e = y
  have p1 : l ^ x * l ^ y ≤ l ^ (x + y + 1) := by rw [← pow_add]; exact Nat.pow_le_pow_right l1 (by omega)
  have p2 : l ^ x ≤ l ^ (x + y + 1) := Nat.pow_le_pow_right l1 (by omega)
  have p3 : l ^ y ≤ l ^ (x + y + 1) := Nat.pow_le_pow_right l1 (by omega)
  have p4 : l ≤ l ^ (x + y + 1) := by calc l = l ^ 1 := (pow_one l).symm
                                       _ ≤ _ := Nat.pow_le_pow_right l1 (by omega)
  have p5 : 1 ≤ l ^ (x + y + 1) := Nat.one_le_pow _ _ l1
  have q1 : 1 ≤ (Q + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  generalize l ^ (x + y + 1) = L at *
  generalize (Q + 1) ^ 2 = q at *
  have h1 : a * l ^ x * (b * l ^ y * (0 + 1) + 1) * q ≤ a * (b + 1) * (L * q) := by
    calc a * l ^ x * (b * l ^ y * (0 + 1) + 1) * q = (a * b * (l ^ x * l ^ y) + a * l ^ x) * q := by ring
      _ ≤ (a * b * L + a * L) * q := by gcongr
      _ = _ := by ring
  have h2 : b * l ^ y * (0 + 1) ≤ b * (L * q) := by
    calc b * l ^ y * (0 + 1) = b * (l ^ y * 1) := by ring
      _ ≤ b * (L * q) := by gcongr
  have h3 : l ≤ L * q := p4.trans (Nat.le_mul_of_pos_right _ q1)
  have h4 : 1 ≤ L * q := Nat.mul_pos p5 q1
  have k : 8 * (a * l ^ x * (b * l ^ y * (0 + 1) + 1) * q + b * l ^ y * (0 + 1) + 1) + (2 * l + 3) ≤ (8 * (a * (b + 1) + b + 1) + 5) * (L * q) := by nlinarith
  calc 20 * (8 * (a * l ^ x * (b * l ^ y * (0 + 1) + 1) * q + b * l ^ y * (0 + 1) + 1) + (2 * l + 3)) * (c₀ + 1) + 1
      ≤ 20 * ((8 * (a * (b + 1) + b + 1) + 5) * (L * q)) * (c₀ + 1) + (L * q) * (c₀ + 1) :=
        Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ k)) (Nat.mul_pos h4 (by omega))
    _ = _ := by ring

/-- What is given to the program: a route, its pieces listed by their right ends, points and slots as the text has them, and the test "is this piece on the path of this source?" (at most `2 lg n + 3` steps; for the division of the text: `onT_spec` in `FTimeOn.lean`). -/
structure Given {r : ℕ} (D : RouteData r) (n c₀ : ℕ) (Ps : List (ℤ × ℤ)) (P : Finset Pt) (on : ℕ → ℤ × ℤ → Steps Bool) : Prop extends Plan D n c₀ Ps where
  order : Ps.Pairwise fun L L' => L.2 ≤ L'.2
  size' : D.S ≤ n
  one : OneEach P
  slots : InSlots D P n
  test : Knows D Ps (2 * lg n + 3) on

/-- The program for the birth is `buildT`.  This notation writes its input: the random numbers and the sources with their numbers, as lists. -/
scoped notation:max "birthT " n:max χ:max D:max Ps:max on:max Z:max =>
  buildT (kitT n (RouteData.S D) χ) (staticT n) on (RouteData.xm D) (RouteData.xp D) (RouteData.X D) Ps (List.map (fun i => (Fin.val i, RouteData.v D i)) (nums _)) Z

/-- **`lem:route` with its times**, for the procedure of the text.  With `u = Õ(1)` steps, if all high rectangles of the pieces are good at all dates while they are in use:
(birth) "If the route has `m` points at birth and `g` pieces, and each slot is in `O(1)` of them, then the route is built in `Õ(m+gS)` time";
(events) "An event in a slot `c` takes `Õ(S+Π_c)` time on average, in every sequence of events since the birth";
(reading) "A value `ch(v,(X,z))` is read in `Õ(1)` time", and it is right.
The rebuilds, the stores of the profiles, the static scores and the inputs of new pieces are all counted.  The sources are any grid vertices, also turned pivots.
The points are given in the order of their slots.  Who pays for that: the file keeps the slots in order and an epoch lists its points once, in `Õ(n)` steps; the partition hands them on in this order.
Differences.  1. An event also looks at each of the `g` pieces once, to find those with the slot; the text does not say how they are found (a search structure would remove this term).  In all uses `g = O(S)`, so
the bounds there are those of the text (`lem_route_time_tiling`).  2. In the build, `(g+1)S` for `gS`.  3. The sources have different heights: true for pivots, turned pivots, and a single
source (`layer_given`, `turned_given`, `low_given`).  4. The pieces (by their right ends) and the test `on` are parameters; `divideT` computes both for the division of the text (`lem_route_time_tiling`,
`layer_routes_time`).  5. The random numbers are given as a list, and the sources as a list with their numbers.  `sideT` makes the second list and pays for it (`lem_route_time_tiling`); the whole program draws
the first one (`drawS`). -/
theorem lem_route_time : ∃ c e : ℕ, ∀ (Q : ℕ) (χ : Fin Q → ℕ) (r : ℕ) (D : RouteData r) (n c₀ : ℕ) (Ps : List (ℤ × ℤ)) (P : Finset Pt) (on : ℕ → ℤ × ℤ → Steps Bool),
    Given D n c₀ Ps P on → D.GoodAt χ (D.start P) P → let u := polylog c e n Q c₀; let b := birthT n χ D Ps on (D.points P);
    b.cost ≤ u * ((D.points P).length + (Ps.length + 1) * D.S) ∧
    ∀ es : List Ev, OkRun P es → D.AllGood χ (D.start P) es → (∀ e ∈ es, e.c.1 ≤ D.X) → let q := runT (kitT n D.S χ) D.S D.xm D.xp b.val es;
      q.cost ≤ 1 + (es.map fun e => u * (D.S + Ps.length + D.pairs e.c.1)).sum ∧
      ∀ (i : Fin r), ∃ l, q.val.lines[(i : ℕ)]? = some l ∧ ∀ z, (D.v i).2 ≤ z → z ≤ D.xp → ((kitT n D.S χ).rd l.out z).val = ch (runEv P es) (D.v i) (D.X, z) ∧ ((kitT n D.S χ).rd l.out z).cost ≤ u := by
  obtain ⟨Pr, V, hV⟩ := pieceGood
  obtain ⟨c, e, hce⟩ := kitPrice_le Pr
  refine ⟨c, e, ?_⟩
  intro Q χ r D n c₀ Ps P on H hg u b
  have hu : 20 * kitPrice Pr n Q * (c₀ + 1) + 1 ≤ u := hce n Q c₀
  have G := kitT_good hV H.ok.size H.size' χ
  have hκ : 2 * lg n + 3 ≤ kitPrice Pr n Q := Nat.le_add_left _ _
  have hc := covers (n := n) H.ok (fun L hL => (H.pieces L).1 hL) χ
  have hW := staticT_good (κ := kitPrice Pr n Q) V D.S χ H.ok H.one H.low H.high H.slots (by unfold kitPrice; omega)
  have ht : Knows D Ps (kitPrice Pr n Q) on := fun i L hL => (H.test i L hL).imp id (·.trans (by omega))
  obtain ⟨b1, b2⟩ := buildT_spec H.toPlan H.order G hκ hc H.one hg hW ht
  refine ⟨b2.trans ?_, ?_⟩
  · unfold birthPrice; exact Nat.mul_le_mul_right _ (by omega)
  intro es ok good hX q
  obtain ⟨q1, q2⟩ := runT_spec H.toPlan G hκ hc (RouteData.start_inv H.ok H.one) ok good hX b1
  have a0 : ages Ps (D.start P).age = 0 := by unfold ages RouteData.start; simp
  rw [a0, Nat.mul_zero, Nat.zero_add] at q2
  refine ⟨?_, fun i => ?_⟩
  · have s : (es.map fun e => eventPrice (kitPrice Pr n Q) c₀ Ps.length D e.c.1 + 1).sum ≤ (es.map fun e => u * (D.S + Ps.length + D.pairs e.c.1)).sum := by
      refine List.sum_le_sum fun e _ => ?_
      have S1 := H.ok.size
      unfold eventPrice
      refine le_trans ?_ (Nat.mul_le_mul_right _ hu)
      rw [Nat.add_mul, Nat.one_mul]; omega
    have : q.cost ≤ (es.map fun e => eventPrice (kitPrice Pr n Q) c₀ Ps.length D e.c.1 + 1).sum + 1 := (Nat.le_add_right _ _).trans q2
    omega
  · obtain ⟨vs, -, hl⟩ := q1
    have li : (i : ℕ) < (nums r).length := by rw [List.length_finRange]; exact i.2
    have lj := hl.length_eq ▸ li
    have := (List.forall₂_iff_get.1 hl).2 i li lj
    refine ⟨q.val.lines[(i : ℕ)], List.getElem?_eq_getElem lj, fun z z1 z2 => ?_⟩
    simp only [List.get_eq_getElem, List.getElem_finRange, Fin.cast_mk, Fin.eta] at this
    obtain ⟨r1, r2⟩ := G.rd this.out z1 z2
    rw [RouteData.run_P] at r1
    refine ⟨r1, r2.trans ?_⟩
    have := Nat.le_mul_of_pos_right (20 * kitPrice Pr n Q) (show 0 < c₀ + 1 by omega)
    omega

end RangeLIS.PaperText.Below
