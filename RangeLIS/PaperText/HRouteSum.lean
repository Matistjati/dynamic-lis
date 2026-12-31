import RangeLIS.PaperText.LRow
import RangeLIS.PaperText.KText
import RangeLIS.PaperText.HDates

/-!
# `lem:route` with its times for the small piece of the text, for the first `k` events

`lem_route_time` (`FTimeMain.lean`) has these times for the small piece of the library.  `RouteTime O c e` is the statement for any small piece `O`, with the dates written out; `routeTime_of`: every small piece with the contract has it.
**`lem_route_text`**: the small piece of the text, `pieceT innerT`, has it, without a hypothesis.  **`lem_route_text_side`**: the same for the program `sideT`, which finds the division of `lem:tiling` itself; the routes of the whole program `textT` are born by it.
-/

namespace RangeLIS.PaperText.Below
open Finset RangeLIS.Steps
open RangeLIS.BelowHalf.Route (Kit KitInv Wave)
open RangeLIS.BelowHalf.Piece (PieceInv PieceGood PieceOps)
open DynLIS.CubeOuter (lg Price)
open RouteData (meets)
open scoped All
open All (kitG kitO_good)

/-- The program for the birth of a route with the pieces `Ps` and the small piece `O`: `buildT` with the sources as a list.  A notation for its input, as `birthT`. -/
scoped notation:max "birthO " O:max n:max χ:max D:max Ps:max on:max Z:max =>
  buildT (kitO O n (RouteData.S D) χ) (staticT n) on (RouteData.xm D) (RouteData.xp D) (RouteData.X D) Ps (List.map (fun i => (Fin.val i, RouteData.v D i)) (nums _)) Z

/-- **The statement of `lem:route` with its times**, for the small piece `O`.  `u = Õ(1)`, `m` points at the birth, `g` pieces, each slot in at most `c₀` of them.
"Suppose that since the birth of the route all high rectangles of the pieces are good at all dates while they are in use" is `D.AllGood` (`allGood_dates` says it date by date).
"If the route has `m` points at birth and `g` pieces, and each slot is in `O(1)` of them, then the route is built in `Õ(m+gS)` time."
"For every `k`, the first `k` events since the birth, in the slots `j_1,…,j_k`, take `Õ(Σ_{i≤k}(S+g+Π_{j_i}))` time together."  (One step more, for the end of the list.)
"Then all profiles are right after every event."  "A value `ch(v,(X,z))` is read in `Õ(1)` time": after the first `k` events, for every `k`; so for a source in the slot `X` the value is `0`.
"The event also returns its tickets, with their pieces, and for each source the interval on which its profile at `X` changes, with the sign": for the event `k+1`.  `w.2.1` are the intervals (`Wave.at` is `±1` on the interval and `0` elsewhere), `w.2.2` the tickets.
Differences: those of `lem_route_time`; for `g = 0` the bound of the build is `u(m+S)`. -/
def RouteTime {ι γ τ ν : Type} (O : PieceOps ι γ τ ν) (c e : ℕ) : Prop := ∀ (Q : ℕ) (χ : Fin Q → ℕ) (r : ℕ) (D : RouteData r) (n c₀ : ℕ) (Ps : List (ℤ × ℤ)) (P : Finset Pt) (on : ℕ → ℤ × ℤ → Steps Bool) (es : List Ev),
    Given D n c₀ Ps P on → OkRun P es → D.AllGood χ (D.start P) es → (∀ e ∈ es, e.c.1 ≤ D.X) →
    let K := kitO O n D.S χ; let u := polylog c e n Q c₀; let m := (D.points P).length; let g := Ps.length; let b := birthO O n χ D Ps on (D.points P);
    b.cost ≤ u * (m + (g + 1) * D.S) ∧ (1 ≤ g → b.cost ≤ u * (m + g * D.S)) ∧
    ∀ k ≤ es.length, let q := runT K D.S D.xm D.xp b.val (es.take k);
      q.cost ≤ 1 + ((es.take k).map fun e => u * (D.S + g + D.pairs e.c.1)).sum ∧
      (∀ i : Fin r, ∃ l, q.val.lines[(i : ℕ)]? = some l ∧ ∀ z, (D.v i).2 ≤ z → z ≤ D.xp →
        (K.rd l.out z).val = ch (runEv P (es.take k)) (D.v i) (D.X, z) ∧ (K.rd l.out z).cost ≤ u) ∧
      ∀ h : k < es.length, D.inRange es[k] → let w := (eventT K D.S D.xm D.xp q.val es[k].c es[k].ins).val;
        (∀ i : Fin r, ∃ v, w.2.1[(i : ℕ)]? = some v ∧ ∀ z, (D.v i).2 ≤ z → z ≤ D.xp →
          (ch (runEv P (es.take (k + 1))) (D.v i) (D.X, z) : ℤ) = ch (runEv P (es.take k)) (D.v i) (D.X, z) + v.at z) ∧
        w.2.2.map (fun t => (t.a, t.b)) = Ps.filter fun L => meets es[k] L

theorem polylog_two (c e n Q c₀ : ℕ) : polylog (2 * c) e n Q c₀ = 2 * polylog c e n Q c₀ := by unfold polylog; ring

/-- **Every small piece with its contract has these times.**  The proof is that of `lem_route_time` and `lem_route_time_event`, for `O` in place of the small piece of the library. -/
theorem routeTime_of {ι γ τ ν : Type} {O : PieceOps ι γ τ ν} {Pr : Price} {V : PieceInv ι γ τ ν} (hV : PieceGood O V Pr) : ∃ c e : ℕ, RouteTime O c e := by
  obtain ⟨c, e, hce⟩ := kitPrice_le Pr
  refine ⟨2 * c, e, ?_⟩
  intro Q χ r D n c₀ Ps P on es H ok good hX K u m g b
  have hu : 2 * (20 * kitPrice Pr n Q * (c₀ + 1) + 1) ≤ u := by
    change _ ≤ polylog (2 * c) e n Q c₀
    rw [polylog_two]; exact Nat.mul_le_mul_left _ (hce n Q c₀)
  have G := kitO_good hV H.ok.size H.size' χ
  have hκ : 2 * lg n + 3 ≤ kitPrice Pr n Q := Nat.le_add_left _ _
  have hc := covers (n := n) H.ok (fun L hL => (H.pieces L).1 hL) χ
  have hW := staticT_good (κ := kitPrice Pr n Q) V D.S χ H.ok H.one H.low H.high H.slots (by unfold kitPrice; omega)
  have ht : Knows D Ps (kitPrice Pr n Q) on := fun i L hL => (H.test i L hL).imp id (·.trans (by omega))
  obtain ⟨b1, b2⟩ := buildT_spec H.toPlan H.order G hκ hc H.one (allGood_head good) hW ht
  have I0 := RouteData.start_inv (D := D) H.ok H.one
  have b3 : b.cost ≤ (20 * kitPrice Pr n Q * (c₀ + 1)) * (m + (g + 1) * D.S) := b2
  refine ⟨b3.trans (Nat.mul_le_mul_right _ (by omega)), fun hg => b3.trans ?_, fun k hk => ?_⟩
  · have a1 : (g + 1) * D.S ≤ 2 * (g * D.S) := by
      calc (g + 1) * D.S ≤ (2 * g) * D.S := Nat.mul_le_mul_right _ (by omega)
        _ = _ := by ring
    calc _ ≤ (20 * kitPrice Pr n Q * (c₀ + 1)) * (2 * (m + g * D.S)) := Nat.mul_le_mul_left _ (by omega)
      _ = (2 * (20 * kitPrice Pr n Q * (c₀ + 1))) * (m + g * D.S) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  -- the first `k` events
  obtain ⟨ok1, ok2⟩ := okRun_take ok k
  have good' := good
  rw [← List.take_append_drop k es] at good'
  have good1 := allGood_front good'
  have hX1 : ∀ e ∈ es.take k, e.c.1 ≤ D.X := fun e he => hX e (List.mem_of_mem_take he)
  obtain ⟨q1, q2⟩ := runT_spec H.toPlan G hκ hc I0 ok1 good1 hX1 b1
  have a0 : ages Ps (D.start P).age = 0 := by unfold ages RouteData.start; simp
  rw [a0, Nat.mul_zero, Nat.zero_add] at q2
  have hP := RouteData.run_P (D := D) (χ := χ) (es.take k) (D.start P)
  intro q
  refine ⟨?_, fun i => ?_, fun h hr => ?_⟩
  · have s : ((es.take k).map fun e => eventPrice (kitPrice Pr n Q) c₀ Ps.length D e.c.1 + 1).sum ≤ ((es.take k).map fun e => u * (D.S + g + D.pairs e.c.1)).sum := by
      refine List.sum_le_sum fun e _ => ?_
      have S1 := H.ok.size
      unfold eventPrice
      refine le_trans ?_ (Nat.mul_le_mul_right _ (show 20 * kitPrice Pr n Q * (c₀ + 1) + 1 ≤ u by omega))
      rw [Nat.add_mul, Nat.one_mul, show g = Ps.length from rfl]; omega
    have : q.cost ≤ ((es.take k).map fun e => eventPrice (kitPrice Pr n Q) c₀ Ps.length D e.c.1 + 1).sum + 1 := (Nat.le_add_right _ _).trans q2
    omega
  · obtain ⟨vs, -, hl⟩ := q1
    have li : (i : ℕ) < (nums r).length := by rw [List.length_finRange]; exact i.2
    have lj := hl.length_eq ▸ li
    have := (List.forall₂_iff_get.1 hl).2 i li lj
    refine ⟨q.val.lines[(i : ℕ)], List.getElem?_eq_getElem lj, fun z z1 z2 => ?_⟩
    simp only [List.get_eq_getElem, List.getElem_finRange, Fin.cast_mk, Fin.eta] at this
    obtain ⟨r1, r2⟩ := G.rd this.out z1 z2
    rw [hP] at r1
    refine ⟨r1, r2.trans ?_⟩
    have := Nat.le_mul_of_pos_right (20 * kitPrice Pr n Q) (show 0 < c₀ + 1 by omega)
    omega
  · have I := RouteData.run_inv H.ok I0 ok1 good1
    have g0 := RouteData.allGood_append good'
    rw [List.drop_eq_getElem_cons h] at g0
    obtain ⟨-, a2, a3, -⟩ := eventT_spec H.toPlan G hκ hc I (by rw [hP]; exact ok2 h) (hX _ (List.getElem_mem h)) g0.2.1
      (by have := allGood_head g0.2.2; rw [RouteData.step_P] at this; exact this) q1
    refine ⟨fun i => ?_, a3 hr⟩
    have hl := a2 hr
    have li : (i : ℕ) < (nums r).length := by rw [List.length_finRange]; exact i.2
    have lj := hl.length_eq ▸ li
    have := (List.forall₂_iff_get.1 hl).2 i li lj
    refine ⟨_, List.getElem?_eq_getElem lj, fun z z1 z2 => ?_⟩
    simp only [List.get_eq_getElem, List.getElem_finRange, Fin.cast_mk, Fin.eta] at this
    have := this z z1 z2
    rw [hP] at this
    rw [runEv_take h]
    exact this

/-- **`lem:route` with its times, for the small piece of the text.**  No hypothesis is left. -/
theorem lem_route_text : ∃ c e : ℕ, RouteTime (pieceT innerT) c e := by
  obtain ⟨Pr, V, hV⟩ := pieceT_text
  exact routeTime_of hV

/-- "If `v_1 = X`, the path is empty and the profile at `X` is `0`." -/
theorem source_last {r : ℕ} {D : RouteData r} (hD : D.Ok) {i : Fin r} (h : (D.v i).1 = D.X) (P : Finset Pt) (z : ℤ) : D.path i = [] ∧ ch P (D.v i) (D.X, z) = 0 := by
  constructor
  · have := hD.paths i
    cases e : D.path i with
    | nil => rfl
    | cons L Ls =>
      have g := RouteData.pathOk_ge (hD.paths i) L (by rw [e]; exact List.mem_cons_self)
      omega
  · exact ch_zero fun k => absurd k.1 (by change ¬ (D.v i).1 < D.X; omega)

/-- **The routes of the whole program** (`textT`, `highA`): `sideT` with the small piece of the text finds the division of `lem:tiling` itself.  `Ps` are its pieces.  The first `k` events take `Õ(Σ_{i≤k}(S+g+Π_{j_i}))` steps together, for every `k`.
With `Row.given` and `lem_tiling` this gives `Õ(S)` for an event on average, `rowAt_event` in `LRow.lean`. -/
theorem lem_route_text_side : ∃ c e : ℕ, ∀ (Q : ℕ) (χ : Fin Q → ℕ) (R S n : ℕ) (lo hi X : ℤ) (vs : List Pt) (P : Finset Pt) (es : List Ev), Row R S n lo hi X vs → OneEach P → (∀ c ∈ P, 0 ≤ c.1 ∧ c.1 ≤ n) →
    let D := rowD R S lo hi X vs; let K := kitO (pieceT innerT) n S χ; OkRun P es → D.AllGood χ (D.start P) es → (∀ e ∈ es, e.c.1 ≤ X) →
    ∃ Ps : List (ℤ × ℤ), (∀ L, L ∈ Ps ↔ D.isPiece L) ∧ Ps.Nodup ∧ ∀ k ≤ es.length,
      (runT K S lo hi (sideT K (staticT n) R S lo hi X vs (D.points P)).val (es.take k)).cost ≤ 1 + ((es.take k).map fun x => polylog c e n Q 2 * (S + Ps.length + D.pairs x.c.1)).sum := by
  obtain ⟨c, e, T⟩ := lem_route_text
  refine ⟨c, e, ?_⟩
  intro Q χ R S n lo hi X vs P es h hP hs D K ok good hX
  obtain ⟨A, Ps, d, q1, -⟩ := sideT_spec K (staticT n) h (D.points P)
  obtain ⟨H, -, -⟩ := h.given d hP hs
  refine ⟨Ps, H.pieces, H.nodup, fun k hk => ?_⟩
  rw [show (sideT K (staticT n) R S lo hi X vs (D.points P)).val = _ from q1]
  exact ((T Q χ _ D n 2 Ps P _ es H ok good hX).2.2 k hk).1

end RangeLIS.PaperText.Below
