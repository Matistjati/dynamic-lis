import RangeLIS.PaperText.VOn
import RangeLIS.PaperText.LRow

/-!
# One route with the division of `VTree.lean`, and its times

`sideV`: the list of the pieces, the array for the test whether a piece is on the path of a source, the numbers of the sources, and then the birth of `lem:route` (`buildT` of the library, for any small piece `O` with `PieceGood O V Pr`).
`RowV`: what is asked of the sources: at most `S`, and at most `12 S / k` for `k` main pieces ("this is at most `n/H`, so `rR ≤ S`", a section of an earlier version of the text).
* `rowV_birth`: `Õ(m + (k + r) S)` for `m` points, `k` main pieces and `r` sources.
* `rowV_event`: `Õ(S)` with the account, and for each source the interval in which its profile changes.
* `rowV_read`: `Õ(1)`.
-/

namespace RangeLIS.PaperText.Below.All
open Finset RangeLIS.Steps
open RangeLIS.BelowHalf.Route (Kit KitInv Wave Start)
open RangeLIS.BelowHalf.Piece (PieceInv PieceGood PieceOps)
open DynLIS.CubeOuter (lg Price)

/-- **The birth of a route from its sources** "with the division of `lem:tiling`"; they are "listed by increasing heights".  `f` levels of the halving trees, `k` main pieces. -/
def sideV {ρ γ τ ν σ : Type} (K : Kit ρ γ τ ν) (W : Start σ ρ) (f k S : ℕ) (lo hi X : ℤ) (vs : List Pt) (Z : List Pt) : Steps (TRoute ρ γ ν) := do
  let a ← mapL Prod.fst vs
  let Ps ← divideV f k ((S * S : ℕ) : ℤ) X a
  let A ← toArrayL a
  let ns ← numT 0 vs
  buildT K W (onV f ((S * S : ℕ) : ℤ) X A) lo hi X Ps ns Z

/-- The route with these sources and the paths of the division. -/
def rowV (f k S : ℕ) (lo hi X : ℤ) (vs : List Pt) : RouteData vs.length := ⟨lo, hi, X, S, fun i => vs[i], fun i => pathV f k ((S * S : ℕ) : ℤ) X vs[i].1⟩

/-- What is asked of the sources and the sizes. -/
structure RowV (f k S n : ℕ) (lo hi X : ℤ) (vs : List Pt) : Prop where
  scale : 1 ≤ S
  size : S ≤ n
  width : 0 ≤ X ∧ X ≤ k * ((S * S : ℕ) : ℤ) ∧ X ≤ n
  levels : X ≤ 2 ^ f ∧ f ≤ lg n
  range : 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ n
  few : vs.length * k ≤ 12 * S ∧ vs.length ≤ S
  main : k ≤ 96 * S
  order : vs.Pairwise fun p q => q.1 < p.1 ∧ p.2 < q.2
  slot : ∀ p ∈ vs, 0 ≤ p.1 ∧ p.1 ≤ X
  inside : ∀ p ∈ vs, lo ≤ p.2 ∧ p.2 ≤ hi

variable {Q f k S n : ℕ} {χ : Fin Q → ℕ} {lo hi X : ℤ} {vs : List Pt} {P : Finset Pt} {es : List Ev} {e : Ev} {φ : ℕ} {Pr : Price} {ι γ τ ν : Type} {O : PieceOps ι γ τ ν} {V : PieceInv ι γ τ ν}

namespace RowV

theorem pos (h : RowV f k S n lo hi X vs) : (0 : ℤ) < ((S * S : ℕ) : ℤ) := by have := Nat.mul_pos h.scale h.scale; exact_mod_cast this

theorem mono (h : RowV f k S n lo hi X vs) (i j : Fin vs.length) (hij : i < j) : (vs[j]).1 < (vs[i]).1 ∧ (vs[i]).2 < (vs[j]).2 :=
  List.pairwise_iff_getElem.1 h.order i j i.2 j.2 hij

theorem path (h : RowV f k S n lo hi X vs) (i : Fin vs.length) : PathOk S X (vs[i]).1 (pathV f k ((S * S : ℕ) : ℤ) X vs[i].1) := by
  have := h.slot _ (List.getElem_mem i.2)
  exact pathV_ok h.pos (by push_cast; rw [pow_two]) h.levels.1 h.width.2.1 this.1 this.2

theorem ok (h : RowV f k S n lo hi X vs) : (rowV f k S lo hi X vs).Ok where
  size := h.scale
  few := h.few.2
  range := h.range.2.1
  sources := ⟨fun i j hij => by
    rcases hij.eq_or_lt with rfl | hij
    · exact le_rfl
    · exact (h.mono _ _ hij).2.le, fun i j hij => (h.mono _ _ hij).1⟩
  inside i := h.inside _ (List.getElem_mem i.2)
  paths := h.path

theorem pieces {Ps : List (ℤ × ℤ)} (d : DividedV f k ((S * S : ℕ) : ℤ) X (vs.map Prod.fst) Ps) (L : ℤ × ℤ) : L ∈ Ps ↔ (rowV f k S lo hi X vs).isPiece L := by
  rw [d.mem]
  constructor
  · rintro ⟨s, h1, h2⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h1
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    exact ⟨⟨i, hi⟩, h2⟩
  · rintro ⟨i, hi⟩
    exact ⟨_, List.mem_map_of_mem (List.getElem_mem i.2), hi⟩

/-- **All conditions of `lem_route_time` hold**: each slot is in at most `f + 1` pieces; the number of pieces, and of the pairs of an event. -/
theorem given (h : RowV f k S n lo hi X vs) {Ps : List (ℤ × ℤ)} (d : DividedV f k ((S * S : ℕ) : ℤ) X (vs.map Prod.fst) Ps) (hP : OneEach P) (hs : ∀ c ∈ P, 0 ≤ c.1 ∧ c.1 ≤ n) :
    Given (rowV f k S lo hi X vs) n (f + 1) Ps P (onV f ((S * S : ℕ) : ℤ) X (vs.map Prod.fst).toArray) ∧ Ps.length ≤ k + vs.length * (f + 1) ∧
      ∀ c, (rowV f k S lo hi X vs).pairs c ≤ vs.length * (k + f + 1) := by
  have w := h.width
  have geo : ∀ L ∈ Ps, 0 ≤ L.1 ∧ L.1 < L.2 ∧ L.2 ≤ X := fun L hL => by
    obtain ⟨i, hi⟩ := (pieces (lo := lo) (hi := hi) d L).1 hL
    have b := RouteData.pathOk_ge (h.path i) L hi
    have s0 := (h.slot _ (List.getElem_mem i.2)).1
    change (vs[i]).1 ≤ L.1 ∧ L.1 < L.2 ∧ _ ∧ L.2 ≤ X at b
    change 0 ≤ (vs[i]).1 at s0
    omega
  refine ⟨⟨⟨h.ok, h.range.1, h.range.2.2, d.nodup, pieces d, fun L hL => by have := geo L hL; omega, fun c => ?_⟩, d.order, h.size, hP,
    ⟨hs, fun i => (h.slot _ (List.getElem_mem i.2)).1, w.2.2, fun i j hij => (h.mono _ _ hij).2⟩, fun i L hL => ?_⟩, by simpa using d.len, fun c => ?_⟩
  · have sub : ∀ L ∈ Ps.filter (fun L => L.1 < c ∧ c ≤ L.2), L ∈ chainV f (leftV ((S * S : ℕ) : ℤ) (c - 1)) (min X (leftV ((S * S : ℕ) : ℤ) (c - 1) + ((S * S : ℕ) : ℤ))) c := fun L hL => by
      obtain ⟨h1, h2⟩ := List.mem_filter.1 hL
      obtain ⟨h2, h3⟩ := of_decide_eq_true h2
      obtain ⟨s, hs, hL⟩ := (d.mem L).1 h1
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hs
      exact slotV_few h.pos w.2.1 (h.slot p hp).1 hL h2 h3
    have := ((d.nodup.filter _).subperm sub).length_le
    rwa [chainV_len] at this
  · obtain ⟨g1, g2, g3⟩ := geo L hL
    have e : (vs.map Prod.fst).toArray.getD (i : ℕ) 0 = (vs[i]).1 := by simp [Array.getD]
    obtain ⟨o1, o2⟩ := onV_spec (f := f) (k := k) h.pos w.2.1 e (h.slot _ (List.getElem_mem i.2)).1 g2 (g2.trans_le g3) g1
    refine ⟨o1, o2.trans ?_⟩
    have := h.levels.2; omega
  · unfold RouteData.pairs
    refine (sum_le_card_nsmul _ _ (k + f + 1) fun i _ => (List.length_filter_le _ _).trans pathV_len).trans ?_
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((card_le_univ _).trans_eq (Fintype.card_fin _))

end RowV

/-- **The program is the birth of `lem:route`** for this division. -/
theorem sideV_spec {ρ γ τ ν σ : Type} (K : Kit ρ γ τ ν) (W : Start σ ρ) (h : RowV f k S n lo hi X vs) (Z : List Pt) : ∃ Ps, DividedV f k ((S * S : ℕ) : ℤ) X (vs.map Prod.fst) Ps ∧
    let D := rowV f k S lo hi X vs; let q := sideV K W f k S lo hi X vs Z
    let b := buildT K W (onV f ((S * S : ℕ) : ℤ) X (vs.map Prod.fst).toArray) D.xm D.xp D.X Ps ((nums vs.length).map fun i : Fin vs.length => ((i : ℕ), D.v i)) Z;
    q.val = b.val ∧ q.cost ≤ b.cost + 5 * (f + 2) ^ 2 * ((k + vs.length + 1) * S) := by
  obtain ⟨d1, d2⟩ := divideV_spec (f := f) (k := k) (A := vs.map Prod.fst) h.pos h.width.2.1 (fun s hs => by obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hs; exact h.slot p hp) h.width.1
  obtain ⟨n1, n2⟩ := numT_spec 0 vs
  rw [nums_eq] at n1
  refine ⟨_, d1, ?_, ?_⟩
  · simp only [sideV, val_bind, val_mapL, val_toArrayL, n1]; rfl
  · rw [List.length_map] at d2
    have hr := h.few.2
    have h1 := h.scale
    set r := vs.length with hr'
    set W' := (k + r + 1) * S with hW
    have w1 : k + r + 1 ≤ W' := Nat.le_mul_of_pos_right _ h1
    have t : r * (3 * (f + 1) * (k + r * (f + 1) + 2)) ≤ 3 * (f + 2) ^ 2 * W' := by
      have a : k + r * (f + 1) + 2 ≤ (f + 2) * (k + r + 1) := by nlinarith
      calc r * (3 * (f + 1) * (k + r * (f + 1) + 2)) ≤ S * (3 * (f + 2) * ((f + 2) * (k + r + 1))) := Nat.mul_le_mul hr (Nat.mul_le_mul (by omega) a)
        _ = _ := by rw [hW]; ring
    have t2 : 8 * W' ≤ 2 * (f + 2) ^ 2 * W' := Nat.mul_le_mul_right _ (by nlinarith)
    have e : 5 * (f + 2) ^ 2 * W' = 3 * (f + 2) ^ 2 * W' + 2 * (f + 2) ^ 2 * W' := by ring
    simp only [sideV, cost_bind, val_mapL, val_toArrayL, cost_mapL, cost_toArrayL, n1, n2, List.length_map]
    change _ ≤ (buildT K W _ lo hi X _ _ Z).cost + _
    dsimp only [rowV]
    omega

/-- The state `T` belongs to the route with the sources `vs`, born at the points `P`, after the events `es`.  `φ` is the account: `9κS` for each event of each piece since it was last built. -/
def RowAtV (V : PieceInv ι γ τ ν) (Pr : Price) (χ : Fin Q → ℕ) (f k S n : ℕ) (lo hi X : ℤ) (vs : List Pt) (P : Finset Pt) (es : List Ev) (T : TRoute Twin (VerO ι γ) (NmO ν)) (φ : ℕ) : Prop :=
  ∃ Ps, DividedV f k ((S * S : ℕ) : ℤ) X (vs.map Prod.fst) Ps ∧ let D := rowV f k S lo hi X vs
    RouteSim D (invT V n S χ) n Ps (D.run χ (D.start P) es) T ∧ φ = 9 * kitPrice Pr n Q * S * ages Ps (D.run χ (D.start P) es).age

/-- **Birth**: `Õ(m + (k + r) S)` for `m` points, `k` main pieces and `r` sources. -/
theorem rowV_birth (hV : PieceGood O V Pr) (h : RowV f k S n lo hi X vs) (hP : OneEach P) (hs : ∀ c ∈ P, 0 ≤ c.1 ∧ c.1 ≤ n)
    (g : (rowV f k S lo hi X vs).GoodAt χ ((rowV f k S lo hi X vs).start P) P) : let q := sideV (kitO O n S χ) (staticT n) f k S lo hi X vs ((rowV f k S lo hi X vs).points P)
    RowAtV V Pr χ f k S n lo hi X vs P [] q.val 0 ∧ q.cost ≤ 25 * kitPrice Pr n Q * (f + 2) ^ 2 * (((rowV f k S lo hi X vs).points P).length + (k + vs.length + 1) * S) := by
  intro q
  obtain ⟨Ps, d, q1, q2⟩ := sideV_spec (kitO O n S χ) (staticT n) h ((rowV f k S lo hi X vs).points P)
  obtain ⟨H, len, -⟩ := h.given d hP hs
  have G := kitO_good hV H.ok.size H.size' χ
  have hκ : 2 * lg n + 3 ≤ kitPrice Pr n Q := Nat.le_add_left _ _
  have hc := covers (n := n) H.ok (fun L hL => (H.pieces L).1 hL) χ
  have hW := staticT_good (κ := kitPrice Pr n Q) V S χ H.ok H.one H.low H.high H.slots (by unfold kitPrice; omega)
  have ht : Knows (rowV f k S lo hi X vs) Ps (kitPrice Pr n Q) (onV f ((S * S : ℕ) : ℤ) X (vs.map Prod.fst).toArray) := fun i L hL => (H.test i L hL).imp id (·.trans (by omega))
  obtain ⟨b1, b2⟩ := buildT_spec H.toPlan H.order G hκ hc H.one g hW ht
  have a0 : ages Ps ((rowV f k S lo hi X vs).start P).age = 0 := by unfold ages RouteData.start; simp
  refine ⟨⟨Ps, d, ?_, ?_⟩, ?_⟩
  · rw [show q.val = _ from q1]; exact b1
  · change 0 = _ * ages Ps ((rowV f k S lo hi X vs).start P).age
    rw [a0, Nat.mul_zero]
  · refine (show q.cost ≤ _ from q2).trans ((Nat.add_le_add_right b2 _).trans ?_)
    unfold birthPrice
    have k1 : 1 ≤ kitPrice Pr n Q := by unfold kitPrice; omega
    generalize kitPrice Pr n Q = κ at *
    generalize ((rowV f k S lo hi X vs).points P).length = m at *
    change 20 * κ * (f + 1 + 1) * (m + (Ps.length + 1) * S) + _ ≤ _
    set W' := (k + vs.length + 1) * S with hW'
    have a : (Ps.length + 1) * S ≤ (f + 2) * W' := by
      rw [hW', ← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by nlinarith)
    have b : m ≤ (f + 2) * m := Nat.le_mul_of_pos_left _ (by omega)
    calc 20 * κ * (f + 1 + 1) * (m + (Ps.length + 1) * S) + 5 * (f + 2) ^ 2 * W' ≤ 20 * κ * (f + 1 + 1) * ((f + 2) * m + (f + 2) * W') + 5 * κ * (f + 2) ^ 2 * (m + W') := by
          refine Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (by omega))
      _ = _ := by ring

/-- What an event costs: `Õ(S)`. -/
theorem eventV_price (h : RowV f k S n lo hi X vs) {κ g q : ℕ} (h1 : g ≤ k + vs.length * (f + 1)) (h2 : q ≤ vs.length * (k + f + 1)) :
    20 * κ * (f + 1 + 1) * (S + g + q) ≤ 1300 * κ * (f + 2) ^ 2 * S := by
  obtain ⟨r1, r2⟩ := h.few
  have r3 := h.main
  have a : S + g + q ≤ 65 * (f + 2) * S := by
    have e : vs.length * (k + f + 1) = vs.length * k + vs.length * (f + 1) := by ring
    have t : vs.length * (f + 1) ≤ S * (f + 1) := Nat.mul_le_mul_right _ r2
    nlinarith
  calc _ ≤ 20 * κ * (f + 1 + 1) * (65 * (f + 2) * S) := Nat.mul_le_mul_left _ a
    _ = _ := by ring

/-- **One event**: `Õ(S)` with the account, and nothing if the event is outside of the range.  For each source, the interval in which its profile changes. -/
theorem rowV_event (hV : PieceGood O V Pr) (h : RowV f k S n lo hi X vs) (hP : OneEach P) (hs : ∀ c ∈ P, 0 ≤ c.1 ∧ c.1 ≤ n)
    (ok : OkRun P (es ++ [e])) (good : (rowV f k S lo hi X vs).AllGood χ ((rowV f k S lo hi X vs).start P) (es ++ [e])) (hX : e.c.1 ≤ X) {T : TRoute Twin (VerO ι γ) (NmO ν)}
    (hT : RowAtV V Pr χ f k S n lo hi X vs P es T φ) (hr : lo < e.c.2 ∧ e.c.2 ≤ hi) : let q := eventT (kitO O n S χ) S lo hi T e.c e.ins
    (∃ φ', RowAtV V Pr χ f k S n lo hi X vs P (es ++ [e]) q.val.1 φ' ∧ q.cost + φ' ≤ φ + 1300 * kitPrice Pr n Q * (f + 2) ^ 2 * S) ∧
      List.Forall₂ (fun v w => ∀ j, v.2 ≤ j → j ≤ hi → (ch (runEv P (es ++ [e])) v (X, j) : ℤ) = ch (runEv P es) v (X, j) + w.at j) vs q.val.2.1 := by
  intro q
  obtain ⟨Ps, d, a1, rfl⟩ := hT
  obtain ⟨H, len, few⟩ := h.given d hP hs
  have G := kitO_good hV H.ok.size H.size' χ
  have hκ : 2 * lg n + 3 ≤ kitPrice Pr n Q := Nat.le_add_left _ _
  have hc := covers (n := n) H.ok (fun L hL => (H.pieces L).1 hL) χ
  obtain ⟨ok1, ok2⟩ := okRun_append.1 ok
  have I := RouteData.run_inv H.ok (RouteData.start_inv (D := rowV f k S lo hi X vs) H.ok H.one) ok1 (allGood_front good)
  have g := RouteData.allGood_append good
  have hR := RouteData.run_P (D := rowV f k S lo hi X vs) (χ := χ) es ((rowV f k S lo hi X vs).start P)
  obtain ⟨b1, b2, -, b4⟩ := eventT_spec H.toPlan G hκ hc I (by rw [hR]; exact ok2.1) hX g.2.1 (by have := allGood_head g.2.2; rw [RouteData.step_P] at this; exact this) a1
  have er : (rowV f k S lo hi X vs).run χ ((rowV f k S lo hi X vs).start P) (es ++ [e]) = (rowV f k S lo hi X vs).step χ ((rowV f k S lo hi X vs).run χ ((rowV f k S lo hi X vs).start P) es) e := by
    unfold RouteData.run; rw [List.foldl_append]; rfl
  refine ⟨⟨_, ⟨Ps, d, by rw [er]; exact b1, rfl⟩, ?_⟩, ?_⟩
  · rw [er]
    refine le_trans b4 (Nat.add_le_add_left ?_ _)
    exact eventV_price h len (few e.c.1)
  · have b := b2 hr
    rw [hR] at b
    have l := b.length_eq
    rw [show (nums vs.length).length = vs.length from List.length_finRange] at l
    refine List.forall₂_iff_get.2 ⟨l, fun i h1 h2 j j1 j2 => ?_⟩
    have := (List.forall₂_iff_get.1 b).2 i (by rw [show (nums vs.length).length = vs.length from List.length_finRange]; exact h1) h2 j
    simp only [List.get_eq_getElem, List.getElem_finRange, Fin.cast_mk] at this ⊢
    rw [runEv_append]
    exact this j1 j2

/-- An event outside of the range changes nothing. -/
theorem rowV_out (hV : PieceGood O V Pr) (h : RowV f k S n lo hi X vs) (hP : OneEach P) (hs : ∀ c ∈ P, 0 ≤ c.1 ∧ c.1 ≤ n)
    (ok : OkRun P (es ++ [e])) (good : (rowV f k S lo hi X vs).AllGood χ ((rowV f k S lo hi X vs).start P) (es ++ [e])) (hX : e.c.1 ≤ X) (hr : ¬ (lo < e.c.2 ∧ e.c.2 ≤ hi))
    {T : TRoute Twin (VerO ι γ) (NmO ν)} (hT : RowAtV V Pr χ f k S n lo hi X vs P es T φ) : RowAtV V Pr χ f k S n lo hi X vs P (es ++ [e]) T φ := by
  obtain ⟨Ps, d, a1, rfl⟩ := hT
  obtain ⟨H, -, -⟩ := h.given d hP hs
  have G := kitO_good hV H.ok.size H.size' χ
  have hκ : 2 * lg n + 3 ≤ kitPrice Pr n Q := Nat.le_add_left _ _
  have hc := covers (n := n) H.ok (fun L hL => (H.pieces L).1 hL) χ
  obtain ⟨ok1, ok2⟩ := okRun_append.1 ok
  have I := RouteData.run_inv H.ok (RouteData.start_inv (D := rowV f k S lo hi X vs) H.ok H.one) ok1 (allGood_front good)
  have g := RouteData.allGood_append good
  have hR := RouteData.run_P (D := rowV f k S lo hi X vs) (χ := χ) es ((rowV f k S lo hi X vs).start P)
  obtain ⟨b1, -, -, -⟩ := eventT_spec H.toPlan G hκ hc I (by rw [hR]; exact ok2.1) hX g.2.1 (by have := allGood_head g.2.2; rw [RouteData.step_P] at this; exact this) a1
  have hq : eventT (kitO O n S χ) S lo hi T e.c e.ins = pure (T, [], []) := by unfold eventT; exact ite_eq_right hr
  have b1' : RouteSim (rowV f k S lo hi X vs) (invT V n S χ) n Ps ((rowV f k S lo hi X vs).step χ ((rowV f k S lo hi X vs).run χ ((rowV f k S lo hi X vs).start P) es) e) (eventT (kitO O n S χ) S lo hi T e.c e.ins).val.1 := b1
  rw [hq] at b1'
  have er : (rowV f k S lo hi X vs).run χ ((rowV f k S lo hi X vs).start P) (es ++ [e]) = (rowV f k S lo hi X vs).step χ ((rowV f k S lo hi X vs).run χ ((rowV f k S lo hi X vs).start P) es) e := by
    unfold RouteData.run; rw [List.foldl_append]; rfl
  refine ⟨Ps, d, by rw [er]; exact b1', ?_⟩
  have hr' : ¬ (rowV f k S lo hi X vs).inRange e := hr
  rw [er]
  unfold RouteData.step; rw [ite_eq_right hr']

/-- **Reading**: `Õ(1)`, and right. -/
theorem rowV_read (hV : PieceGood O V Pr) (h : RowV f k S n lo hi X vs) {T : TRoute Twin (VerO ι γ) (NmO ν)} (hT : RowAtV V Pr χ f k S n lo hi X vs P es T φ) :
    List.Forall₂ (fun v l => l.src = v ∧ ∀ z, v.2 ≤ z → z ≤ hi → ((kitO O n S χ).rd l.out z).val = ch (runEv P es) v (X, z) ∧ ((kitO O n S χ).rd l.out z).cost ≤ kitPrice Pr n Q) vs T.lines := by
  obtain ⟨Ps, -, ⟨ws, -, a1⟩, -⟩ := hT
  have G := kitO_good hV h.scale h.size χ
  have len := a1.length_eq
  rw [show (nums vs.length).length = vs.length from List.length_finRange] at len
  refine List.forall₂_iff_get.2 ⟨len, fun i h1 h2 => ?_⟩
  have := (List.forall₂_iff_get.1 a1).2 i (by rw [show (nums vs.length).length = vs.length from List.length_finRange]; exact h1) h2
  simp only [List.get_eq_getElem, List.getElem_finRange, Fin.cast_mk] at this ⊢
  refine ⟨this.src, fun z z1 z2 => ?_⟩
  obtain ⟨r1, r2⟩ := G.rd this.out z1 z2
  rw [RouteData.run_P] at r1
  exact ⟨r1, r2⟩

end RangeLIS.PaperText.Below.All
