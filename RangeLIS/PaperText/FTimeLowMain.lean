import RangeLIS.PaperText.FTimeLowStart
import RangeLIS.PaperText.FTimeMain
import RangeLIS.PaperText.FCost

/-!
# `lem:replay` with its times

`lem_replay_time`: the procedures `Save` and `LowQuery` and the events of a low rectangle as counted programs, with the small piece of the library.
`lem_replay_time_sizes`: the bounds of the text, `Õ(S)` for a query and for an event on average, for the sizes of a section of an earlier version of the text.
-/

namespace RangeLIS.PaperText.Below
open Finset RangeLIS.Steps
open RangeLIS.BelowHalf.Piece (pieceGood)
open DynLIS.CubeOuter (lg)

variable {κ n g W G : ℕ}

theorem lg_pos (n : ℕ) : 1 ≤ lg n := by unfold DynLIS.CubeOuter.lg; omega

theorem savePrice_le (hκ : 2 * lg n + 3 ≤ κ) : savePrice κ n g W ≤ 12 * (κ * lg n) * ((W + 1) * (g + 1)) := by
  have l1 := lg_pos n
  have d : dropPrice κ n g ≤ 8 * (κ * lg n) * (g + 1) := by
    unfold dropPrice
    generalize lg n = l at *
    have a : κ ≤ κ * l := Nat.le_mul_of_pos_right _ l1
    have b : κ * g ≤ κ * l * g := Nat.mul_le_mul_right _ a
    have c : 3 * g ≤ κ * g := Nat.mul_le_mul_right _ (by omega)
    have d : 3 * l ≤ κ * l := Nat.mul_le_mul_right _ (by omega)
    nlinarith [Nat.zero_le (κ * l * g)]
  have e : (W + 1) * dropPrice κ n g ≤ 8 * (κ * lg n) * ((W + 1) * (g + 1)) := (Nat.mul_le_mul_left _ d).trans (le_of_eq (by ring))
  have k : κ ≤ κ * lg n := Nat.le_mul_of_pos_right _ l1
  have f : W + g + 1 ≤ (W + 1) * (g + 1) := by nlinarith
  have x1 : 1 ≤ (W + 1) * (g + 1) := Nat.mul_pos (by omega) (by omega)
  have h1 : (W + 1) * (g + 1) ≤ (κ * lg n) * ((W + 1) * (g + 1)) := Nat.le_mul_of_pos_left _ (by omega)
  have h2 : κ * lg n ≤ (κ * lg n) * ((W + 1) * (g + 1)) := Nat.le_mul_of_pos_right _ x1
  unfold savePrice
  nlinarith

theorem share_le (hκ : 2 * lg n + 3 ≤ κ) (hG : 1 ≤ G) : share' κ n g W G ≤ 12 * (κ * lg n) * ((W + 1) * (g + 1) / G + 1) + 1 := by
  unfold share'
  refine Nat.succ_le_succ (Nat.div_le_of_le_mul ?_)
  refine (savePrice_le (g := g) (W := W) hκ).trans ?_
  have := (Nat.lt_mul_of_div_lt (Nat.lt_succ_self ((W + 1) * (g + 1) / G)) hG).le
  calc 12 * (κ * lg n) * ((W + 1) * (g + 1)) ≤ 12 * (κ * lg n) * (((W + 1) * (g + 1) / G + 1) * G) := Nat.mul_le_mul_left _ this
    _ = _ := by ring

/-! The three sums, with `k = κ lg n` and `u ≥ 200 k`. -/

theorem start_sum {D : LowData} {u m : ℕ} (hκ : 2 * lg n + 3 ≤ κ) (hu : 200 * (κ * lg n) ≤ u) (hS : 1 ≤ D.S) :
    startPrice D κ n W m ≤ u * (m + (D.pathF.length + D.pathB.length + 2) * D.S + (W + 1) * (D.pathF.length + 1)) := by
  have l1 := lg_pos n
  have kl : κ ≤ κ * lg n := Nat.le_mul_of_pos_right _ l1
  have sv := savePrice_le (g := D.pathF.length) (W := W) hκ
  unfold startPrice birthPrice
  generalize (W + 1) * (D.pathF.length + 1) = Y at *
  refine le_trans ?_ (Nat.mul_le_mul_right _ hu)
  generalize κ * lg n = k at *
  have t1 : 20 * κ * (1 + 1) * (m + (D.pathF.length + 1) * D.S) ≤ 40 * k * (m + (D.pathF.length + 1) * D.S) := by
    rw [show 20 * κ * (1 + 1) = 40 * κ by ring]; exact Nat.mul_le_mul_right _ (by omega)
  have t2 : 20 * κ * (1 + 1) * (m + (D.pathB.length + 1) * D.S) ≤ 40 * k * (m + (D.pathB.length + 1) * D.S) := by
    rw [show 20 * κ * (1 + 1) = 40 * κ by ring]; exact Nat.mul_le_mul_right _ (by omega)
  have t3 : 3 * m + 3 ≤ k * (m + D.S) := by nlinarith
  nlinarith [Nat.zero_le (k * m), Nat.zero_le (k * D.S), Nat.zero_le (k * D.pathF.length * D.S), Nat.zero_le (k * D.pathB.length * D.S), Nat.zero_le (k * Y)]

theorem event_sum {D : LowData} {u : ℕ} (hκ : 2 * lg n + 3 ≤ κ) (hu : 200 * (κ * lg n) ≤ u) (hG : 1 ≤ D.G) :
    lowPrice D κ n W + 1 ≤ u * (D.S + D.pathF.length + D.pathB.length + (W + 1) * (D.pathF.length + 1) / D.G + 1) := by
  have l1 := lg_pos n
  have kl : κ ≤ κ * lg n := Nat.le_mul_of_pos_right _ l1
  have sh := share_le (g := D.pathF.length) (W := W) hκ hG
  unfold lowPrice
  generalize (W + 1) * (D.pathF.length + 1) / D.G = Y at *
  refine le_trans ?_ (Nat.mul_le_mul_right _ hu)
  generalize κ * lg n = k at *
  have t1 : 40 * κ * (D.S + D.pathF.length + 1) ≤ 40 * k * (D.S + D.pathF.length + 1) := Nat.mul_le_mul_right _ (by omega)
  have t2 : 40 * κ * (D.S + 2 * D.pathB.length) ≤ 40 * k * (D.S + 2 * D.pathB.length) := Nat.mul_le_mul_right _ (by omega)
  nlinarith [Nat.zero_le (k * D.S), Nat.zero_le (k * D.pathF.length), Nat.zero_le (k * D.pathB.length), Nat.zero_le (k * Y)]

theorem query_sum {u j : ℕ} (hκ : 2 * lg n + 3 ≤ κ) (hu : 200 * (κ * lg n) ≤ u) (hj : j < G) : lg n + κ + 2 + j * roundPrice κ g ≤ u * (G * (g + 1)) := by
  have l1 := lg_pos n
  have kl : κ ≤ κ * lg n := Nat.le_mul_of_pos_right _ l1
  have t1 : j * roundPrice κ g ≤ 9 * κ * (G * (g + 1)) := by
    unfold roundPrice
    calc j * (9 * κ * (g + 1)) ≤ G * (9 * κ * (g + 1)) := Nat.mul_le_mul_right _ hj.le
      _ = _ := by ring
  have y1 : 1 ≤ G * (g + 1) := Nat.mul_pos (by omega) (by omega)
  refine le_trans ?_ (Nat.mul_le_mul_right _ hu)
  generalize G * (g + 1) = Y at *
  generalize κ * lg n = k at *
  have t2 : 9 * κ * Y ≤ 9 * k * Y := Nat.mul_le_mul_right _ (by omega)
  have t3 : k ≤ k * Y := Nat.le_mul_of_pos_right _ y1
  nlinarith

/-- What is given: the grid, the rectangle with its two divisions, and the points at the start of the epoch.  `n` bounds all slots, all heights and `S`. -/
structure LowGiven (D : LowData) (n : ℕ) (P : Finset Pt) : Prop extends LowPlan D n where
  size : D.S ≤ n
  one : OneEach P
  slots : ∀ c ∈ P, 1 ≤ c.1 ∧ c.1 ≤ D.X

/-- The program for the start is `startT`, with the small piece of the library.  A notation for its input. -/
scoped notation:max "startReal " n:max χ:max D:max Z:max => startT (kitT n (LowData.S D) χ) (staticT n) D Z

/-- **`lem:replay` with its times.**  With `u = Õ(1)`, `g`, `g'` the numbers of pieces of the two routes, `m` the points of the rectangle at the start of the epoch, and `W` a bound of `T(x₁,μ)` in the epoch
(`257H` in the text, "in an epoch `q(x₁) ≤ 256H+E ≤ 257H`"), if "since the start of the epoch all high rectangles of the pieces of *both* routes were good at all dates while they were in use":
(start) both routes and the first `Save` take `u (m + (g+g'+2)S + (W+1)(g+1))` steps;
(events) each event in the span takes `u (S + g + g' + (W+1)(g+1)/G + 1)` steps on average, in every sequence of events since then ("the two routes themselves take `Õ(S)` time for an event on
average"; "Building a piece again at a date of `Save` … is paid by the at least `S/2` events in it"; "The waves of `Save` take `Õ(HR)` time, which is … `Õ(HR/G)` for each of the `G` events before it");
an event outside of the span takes one step;
(query) "`LowQuery(x,z)` returns `T(x,z)`.  It takes `Õ(RG)` time": `u G (g+1)` steps.
Differences: 1. A saved state has also a version of the output behind its last piece.  2. A piece stands in a list, and an event looks at each piece once.  3. Events have slots in `1,…,X`.  4. The points are given in the order of their slots: the file and the
partition keep this order, and an epoch lists its points once, in `Õ(n)` steps.  5. The lists `pathF`, `pathB` are given; `singleT` computes them (`low_rectangle_time`, which also shows that every low rectangle of a partition has these properties).
6. The random numbers are given as a list.
`D.AllGood` is the hypothesis of `lem_replay`. -/
theorem lem_replay_time : ∃ c e : ℕ, ∀ (Q : ℕ) (χ : Fin Q → ℕ) (D : LowData) (n W : ℕ) (P : Finset Pt), LowGiven D n P →
    let u := polylog c e n Q 0; let b := startReal n χ D (D.fwd.points P); let g := D.pathF.length; let g' := D.pathB.length;
    ∀ es : List Ev, OkRun P es → D.AllGood χ (D.start χ P) es → (∀ e ∈ es, 0 < e.c.1 ∧ e.c.1 ≤ D.X) → tr P 0 D.X D.x₁ D.μ + es.length ≤ W →
      let q := runL (kitT n D.S χ) D b.val es;
      b.cost ≤ u * ((D.fwd.points P).length + (g + g' + 2) * D.S + (W + 1) * (g + 1)) ∧
      q.cost ≤ 1 + (es.map fun e => if D.fwd.inRange e then u * (D.S + g + g' + (W + 1) * (g + 1) / D.G + 1) else 1).sum ∧
      ∀ x z, D.x₁ ≤ x → x < D.μ → D.μ ≤ z → z ≤ D.z₂ → let a := queryT (kitT n D.S χ) D.x₁ q.val x z; a.val = tr (runEv P es) 0 D.X x z ∧ a.cost ≤ u * (D.G * (g + 1)) := by
  obtain ⟨Pr, V, hV⟩ := pieceGood
  obtain ⟨c, e, hce⟩ := kitPrice_le Pr
  refine ⟨10 * c, e + 1, ?_⟩
  intro Q χ D n W P H u b g g' es ok good hs hW q
  have hκ : 2 * lg n + 3 ≤ kitPrice Pr n Q := Nat.le_add_left _ _
  have hD := H.ok
  have G := kitT_good hV (show 1 ≤ D.S from H.fwd.ok.size) H.size χ
  have hcF := covers (n := n) (Ps := D.pathF) H.fwd.ok (fun L hL => (H.fwd.pieces L).1 hL) χ
  have hcB := covers (n := n) (Ps := D.pathB) H.bwd.ok (fun L hL => (H.bwd.pieces L).1 hL) χ
  have hroot : rootPrice.1.unit n 0 + 2 ≤ kitPrice Pr n Q := by unfold kitPrice; omega
  have wF := staticT_good (κ := kitPrice Pr n Q) V D.S χ H.fwd.ok H.one H.fwd.low H.fwd.high
    ⟨fun c hc => ⟨by have := H.slots c hc; omega, (H.slots c hc).2.trans H.wide⟩, fun _ => le_rfl, H.wide, fun i i' h => absurd h (by rw [Subsingleton.elim i i']; exact lt_irrefl _)⟩ hroot
  have wB := staticT_good (κ := kitPrice Pr n Q) (P := turn D.X D.n P) V D.S χ H.bwd.ok (turn_one H.one) H.bwd.low H.bwd.high
    ⟨fun c hc => by
        obtain ⟨d, hd, rfl⟩ := mem_image.1 hc
        have := H.slots d hd; have := H.wide
        change 0 ≤ D.X + 1 - d.1 ∧ D.X + 1 - d.1 ≤ n; omega, fun _ => by change 0 ≤ D.X - D.X; omega, H.wide, fun i i' h => absurd h (by rw [Subsingleton.elim i i']; exact lt_irrefl _)⟩ hroot
  have hgood0 : D.AllGood χ (D.start χ P) [] := LowData.allGood_head good
  obtain ⟨s1, s2, s3⟩ := startT_spec (W := W) H.toLowPlan G hκ hcF hcB H.one hgood0 (by omega) wF wB
  obtain ⟨r1, r2⟩ := runL_spec (W := W) H.toLowPlan G hκ hcF hcB s1 ok good hs hW
  have hu : 200 * (kitPrice Pr n Q * lg n) ≤ u := by
    have h := Nat.mul_le_mul_left (10 * lg n) (hce n Q 0)
    calc 200 * (kitPrice Pr n Q * lg n) ≤ 10 * lg n * (20 * kitPrice Pr n Q * (0 + 1) + 1) := by nlinarith
      _ ≤ 10 * lg n * polylog c e n Q 0 := h
      _ = u := by change _ = polylog (10 * c) (e + 1) n Q 0; unfold polylog; ring
  refine ⟨s3.trans (start_sum hκ hu H.fwd.ok.size), ?_, fun x z x1 x2 z1 z2 => ?_⟩
  · rw [s2, Nat.zero_add] at r2
    refine ((Nat.le_add_right _ _).trans r2).trans (Nat.add_le_add_left (List.sum_le_sum fun e' _ => ?_) _)
    split_ifs
    · exact event_sum hκ hu hD.gap.1
    · exact le_rfl
  · obtain ⟨⟨Ps, I⟩, -, ⟨P₀, vs₀, vs, -, -, f3, f4⟩, f5, f6, f7⟩ := r1
    have one : OneEach (D.run χ (D.start χ P) es).P := I.one
    obtain ⟨a1, a2⟩ := queryT_spec hD G (by omega) one x1 x2 z1 z2 f3 f5 f6 f4
    have hP : (D.run χ (D.start χ P) es).P = runEv P es := LowData.run_P _ _
    rw [hP] at a1
    have short := I.short
    rw [← f7.2] at short
    exact ⟨a1, a2.trans (query_sum hκ hu short)⟩

end RangeLIS.PaperText.Below
