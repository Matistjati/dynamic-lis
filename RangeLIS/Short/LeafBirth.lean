import RangeLIS.Short.LeafCmds

/-!
# Leaf units, part 14: what is made of each term at the birth

**Paper (short proof):** `lem:small`, `lem:cold-desk` ("the sites `x` such that `x + 1` is the height of a point of the span"), `lem:prices` ("terms and pivots").

`rows_spec`, `info_spec`; `ps_same`: the pivots of a term are the same at all dates; `infoOf`: the fixed part of the term `e`.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Leaf

open RangeLIS.Steps WaveLIS
open RangeLIS.Curve hiding Place Term
open RangeLIS.Curve.Little
open RangeLIS.Curve.Ind (Truth Place)
open DynLIS.CubeOuter (Price lg)
open RangeLIS.BelowHalf (Term band)
open RangeLIS.BelowHalf.Piece (Keep)

variable {σs σl : Type} {K : Kit σs σl} {V : Keep σs σl} {P : Little.Parts} {b : ℕ} {W : Truth} {I : Place} {q : Site} {s₀ now : ℕ}

theorem pivots_spec : ∀ B : List Lay, (pivotsT B).val = (B.map fun l => l.ps.size).sum ∧ (pivotsT B).cost = B.length + 1
  | [] => ⟨rfl, rfl⟩
  | l :: B => by
    obtain ⟨a, b⟩ := pivots_spec B
    simp only [pivotsT, val_bind, cost_bind, cost_tick, val_pure, cost_pure, a, b, List.map_cons, List.sum_cons, List.length_cons]
    exact ⟨trivial, by omega⟩

/-- The price of the sorted sites, for one point. -/
def rowUnit (n : ℕ) : ℕ := 12 * lg n + 20

theorem rows_spec {Z : List Point} {l h : ℤ} (hh : l ≤ h) (hk : (Z.map Prod.snd).Nodup) {n : ℕ} (hn : Z.length ≤ n) : (rowsT l h Z).val.Pairwise (· < ·) ∧ (∀ x, x ∈ (rowsT l h Z).val ↔ (l ≤ x ∧ x ≤ h) ∧ (x = h ∨ ∃ c ∈ Z, c.2 = x + 1)) ∧
    (rowsT l h Z).cost ≤ rowUnit n * (Z.length + 1) := by
  simp only [rowsT, val_bind, cost_bind, val_mapL, cost_mapL, val_filterL, cost_filterL, val_appendL, cost_appendL, List.length_map]
  set ys := (Z.map fun c : Point => c.2 - 1).filter fun x : ℤ => decide (l ≤ x ∧ x < h) with hys
  have ly : ys.length ≤ Z.length := (List.length_filter_le _ _).trans (by rw [List.length_map])
  have my : ∀ x, x ∈ ys ↔ (l ≤ x ∧ x < h) ∧ ∃ c ∈ Z, c.2 = x + 1 := fun x => by
    rw [hys, List.mem_filter, List.mem_map, decide_eq_true_iff, and_comm]
    exact and_congr_right fun _ => exists_congr fun c => and_congr_right fun _ => by constructor <;> intro h <;> omega
  have ny : ys.Nodup := by
    refine List.Nodup.filter _ ?_
    have : (Z.map fun c : Point => c.2 - 1) = (Z.map Prod.snd).map fun x => x - 1 := by rw [List.map_map]; rfl
    rw [this]; exact hk.map fun a b h => by simpa using h
  obtain ⟨s1, s2, s3⟩ := sortT_spec (fun x y : ℤ => decide (x ≤ y)) ys
  have s2' := s2 (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; omega) (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
  have s3' := s3 n (ly.trans hn)
  have ns := s1.nodup_iff.2 ny
  have st : (Curve.sortT (fun x y : ℤ => decide (x ≤ y)) ys).val.Pairwise (· < ·) := (s2'.and ns).imp fun ⟨a, b⟩ => lt_of_le_of_ne (of_decide_eq_true a) b
  refine ⟨List.pairwise_append.2 ⟨st, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩, fun x => ?_, ?_⟩
  · rw [List.mem_singleton.1 hy]; exact ((my x).1 (s1.mem_iff.1 hx)).1.2
  · rw [List.mem_append, s1.mem_iff, my, List.mem_singleton]
    constructor
    · rintro (⟨a, b⟩ | rfl)
      · exact ⟨⟨a.1, a.2.le⟩, Or.inr b⟩
      · exact ⟨⟨hh, le_rfl⟩, Or.inl rfl⟩
    · rintro ⟨a, b⟩
      by_cases c : x = h
      · exact Or.inr c
      · exact Or.inl ⟨⟨a.1, lt_of_le_of_ne a.2 c⟩, b.resolve_left c⟩
  · have ls := s1.length_eq
    have m : (12 * lg n + 13) * (ys.length + 1) ≤ (12 * lg n + 13) * (Z.length + 1) := Nat.mul_le_mul_left _ (by omega)
    have e : rowUnit n * (Z.length + 1) = (12 * lg n + 13) * (Z.length + 1) + 7 * (Z.length + 1) := by unfold rowUnit; ring
    rw [e]; omega

/-- **The pivots never change.** -/
theorem ps_same {e : Little.Item} {D D' : ℕ} {c c' : High σl} (h : CellIs P K V q (listOf W I) (actOn W I) s₀ D e (.high c)) (h' : CellIs P K V q (listOf W I) (actOn W I) s₀ D' e (.high c')) :
    c'.lays.map Lay.ps = c.lays.map Lay.ps := by
  obtain ⟨-, a, _, _, _, u⟩ := h
  obtain ⟨-, a', _, _, _, u'⟩ := h'
  have x := u.draws
  have y := u'.draws
  rw [a'] at y; rw [a, ← y] at x
  have key : ∀ L : List Lay, L.map Lay.ps = (L.map fun l => l.ps.toList).map List.toArray := fun L => by rw [List.map_map]; exact List.map_congr_left fun l _ => (Array.toArray_toList).symm
  rw [key, key, x]

/-- The number of pivots of a cell. -/
def cellPs : Cell σs σl → ℕ
  | .ord _ => 0
  | .high c => ((c.lays.map Lay.ps).map Array.size).sum

theorem cellPs_high (c : High σl) : cellPs (.high c : Cell σs σl) = ((c.lays.map Lay.ps).map Array.size).sum := rfl

theorem cellPs_same {e : Little.Item} {D D' : ℕ} {x x' : Cell σs σl} (h : CellIs P K V q (listOf W I) (actOn W I) s₀ D e x) (h' : CellIs P K V q (listOf W I) (actOn W I) s₀ D' e x') : cellPs x' = cellPs x := by
  match x, x', h, h' with
  | .ord _, .ord _, _, _ => rfl
  | .high c, .high c', h, h' => rw [cellPs_high, cellPs_high, ps_same h h']
  | .ord _, .high _, h, h' => exact absurd h'.1 h.1
  | .high _, .ord _, h, h' => exact absurd h.1 h'.1

/-- The fixed part of the term `e`, whose cell at the birth is `x`. -/
def infoOf (e : Little.Item) (w : ℕ) : Info := ⟨⟨e.term.l, e.term.h, e.term.v, e.term.w⟩, decide (e.term.kind = .leaf), (rowsT e.term.l e.term.h e.pts).val, 1 + w, e.pts.length⟩

/-- The price for one point of a term. -/
def infoUnit (q : Site) : ℕ := rowUnit q.n + q.look + q.ws.length + 2

theorem info_spec (S : Sit b W I q s₀ now) (hP : P.Good K V) {e : Little.Item} (he : e ∈ ents q W I s₀) : ∃ x, (triOf K q W I s₀ s₀).cell e = some x ∧ CellIs P K V q (listOf W I) (actOn W I) s₀ s₀ e x ∧
    (infoT (triOf K q W I s₀ s₀) e).val = infoOf e (cellPs x) ∧ (infoT (triOf K q W I s₀ s₀) e).cost ≤ infoUnit q * (e.pts.length + 1) := by
  obtain ⟨x, x1, x2, x3, x4⟩ := cell_get S hP le_rfl S.given.story.span he
  have T := term_in S.given he
  have hh := S.given.story.holds le_rfl S.given.story.span
  have len : e.pts.length ≤ q.n := by rw [T.pts]; exact (List.length_filter_le _ _).trans hh.size
  have nk : (e.pts.map Prod.snd).Nodup := by rw [T.pts]; exact hh.heights.sublist (List.filter_sublist.map _)
  obtain ⟨-, -, r3⟩ := rows_spec T.site.1 nk len
  have cp : (cellPivotsT (some x)).val = cellPs x ∧ (cellPivotsT (some x)).cost ≤ q.ws.length + 1 := by
    match x, x4 with
    | .ord o, _ => exact ⟨rfl, Nat.zero_le _⟩
    | .high c, x4 =>
      obtain ⟨-, -, _, _, _, u⟩ := x4
      obtain ⟨p1, p2⟩ := pivots_spec c.lays
      refine ⟨?_, ?_⟩
      · change (pivotsT c.lays).val = _; rw [p1, cellPs_high, List.map_map]; rfl
      · change (pivotsT c.lays).cost ≤ _; rw [p2, u.count]
  refine ⟨x, x1, x4, ?_, ?_⟩
  · simp only [infoT, val_bind, val_pure, val_lenL, x2, cp.1]; rfl
  · simp only [infoT, cost_bind, cost_pure, cost_lenL, val_lenL, x2]
    have := cp.2
    have e1 : infoUnit q * (e.pts.length + 1) = rowUnit q.n * (e.pts.length + 1) + (q.look + q.ws.length + 2) * (e.pts.length + 1) := by unfold infoUnit; ring
    have e2 : (q.look + q.ws.length + 2) * (e.pts.length + 1) = (q.look + q.ws.length + 1) * e.pts.length + e.pts.length + (q.look + q.ws.length + 2) := by ring
    rw [e1, e2]
    have := Nat.zero_le ((q.look + q.ws.length + 1) * e.pts.length)
    omega

end RangeLIS.Short.Leaf
