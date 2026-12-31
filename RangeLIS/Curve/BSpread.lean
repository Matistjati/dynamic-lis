import RangeLIS.Curve.BTriEvent

/-!
# B4, the retirement: the points of each term, and the solvers of T3

**Paper:** `lem:small`, `lem:small-lists`, `lem:endpoints`.

"At retirement an additional T3 selector and T1 index cost `≲ 1+m+Q_s`, by (11)."

* `spread_spec`: `spreadT` gives every term the present points of its span, `≲ m + number of splits`.
* `retire_spec`: the solvers of T3 of one high cell at the last date.
* `close_spec`: all of them.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Little

open Steps WaveLIS
open DynLIS.CubeOuter (Price lg)
open RangeLIS.BelowHalf (Term band IsPart band_band band_add halves)
open RangeLIS.BelowHalf.Piece (Turns Keep)
open RangeLIS.BelowHalf.Store (Table tableGood)

variable {σs σl : Type} {K : Kit σs σl} {V : Keep σs σl} {P : Parts} {q : Site} {Z : ℕ → List Point} {act : ℕ → Act} {s₀ now : ℕ}

/-- **Every term gets the points of its span**, for any points `Y`. -/
theorem spread_spec {W : List Point} {x₀ x₁ a b : ℤ} {B S P Q : ℕ} {p : BelowHalf.Part} (Y : List Point) (h : IsPart W x₀ x₁ B S P Q a b p) : ∀ (k : ℕ) (L : List (Item × List Point)), b - a < 2 ^ k →
    (spreadT p (band Y a b) L).val = p.entries.map (fun e => (e, band Y e.term.l e.term.w)) ++ L ∧
      (spreadT p (band Y a b) L).cost ≤ (3 * Q + 9) * ((k + 1) * (band Y a b).length + 2 * p.splits + 1) := by
  induction h with
  | @leaf a b e h1 h2 h3 h4 =>
    intro k L _
    refine ⟨by simp [spreadT, BelowHalf.Part.entries, h2], ?_⟩
    simp only [spreadT, cost_bind, cost_tick, cost_pure]
    exact Nat.mul_pos (by omega) (Nat.succ_pos _)
  | @node a b es A B h1 h2 h3 h4 h5 hL hR ihL ihR =>
    intro k L hk
    obtain ⟨k', rfl, k1, k2⟩ := halves h1 hk
    set c := (a + b + 1) / 2 with hc
    have f1 : (band Y a b).filter (fun z : Point => decide (z.2 ≤ c - 1)) = band Y a (c - 1) := by
      unfold band; rw [List.filter_filter]; exact List.filter_congr fun z _ => by simp only [Bool.decide_and]; rw [Bool.eq_iff_iff]; simp; omega
    have f2 : (band Y a b).filter (fun z : Point => decide (c < z.2)) = band Y c b := by
      unfold band; rw [List.filter_filter]; exact List.filter_congr fun z _ => by simp only [Bool.decide_and]; rw [Bool.eq_iff_iff]; simp; omega
    obtain ⟨b1, b2⟩ := ihR k' L k2
    obtain ⟨a1, a2⟩ := ihL k' (spreadT B (band Y c b) L).val k1
    obtain ⟨e1, e2⟩ := each_spec (C := (band Y a b).length + 1) (fun e : Item => (do
      let Y' ← filterL (fun z : Point => decide (e.term.l < z.2 ∧ z.2 ≤ e.term.w)) (band Y a b)
      return (e, Y') : Steps (Item × List Point))) es fun e _ => by simp only [cost_bind, cost_filterL, cost_pure]; omega
    have ev : (traverseL (fun e : Item => (do
        let Y' ← filterL (fun z : Point => decide (e.term.l < z.2 ∧ z.2 ≤ e.term.w)) (band Y a b)
        return (e, Y') : Steps (Item × List Point))) es).val = es.map fun e => (e, band Y e.term.l e.term.w) := by
      rw [e1]
      refine List.map_congr_left fun e he => ?_
      have := h3.shape _ (List.mem_map_of_mem (f := BelowHalf.Entry.term) he)
      simp only [val_bind, val_filterL, val_pure]
      exact congrArg (Prod.mk e) (band_band Y this.2.1 this.2.2.2.2.2.2)
    simp only [spreadT, val_bind, val_filterL, cost_bind, cost_tick, cost_filterL, val_appendL, cost_appendL, f1, f2]
    refine ⟨by rw [ev, a1, b1]; simp [BelowHalf.Part.entries], ?_⟩
    rw [ev, List.length_map]
    have add := band_add Y (a := a) (u := c - 1) (v := c) (b := b) (by omega) (by omega) (by omega)
    simp only [BelowHalf.Part.splits]
    generalize (band Y a b).length = m at *
    generalize (band Y a (c - 1)).length = m₁ at *
    generalize (band Y c b).length = m₂ at *
    have g1 : (m + 1 + 1) * (es.length + 1) ≤ 2 * (m + 1) * (Q + 1) := Nat.mul_le_mul (by omega) (by omega)
    have g2 : es.length + 1 ≤ (m + 1) * (Q + 1) := (Nat.succ_le_succ h4).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    have g3 : (k' + 1) * (m₁ + m₂) ≤ (k' + 1) * m := Nat.mul_le_mul_left _ add
    have g4 : (3 * Q + 9) * ((k' + 1) * m₁ + 2 * A.splits + 1) + (3 * Q + 9) * ((k' + 1) * m₂ + 2 * B.splits + 1) + (3 * Q + 9) * (m + 1) ≤ (3 * Q + 9) * ((k' + 1 + 1) * m + 2 * (A.splits + B.splits + 1) + 1) := by
      rw [← Nat.mul_add, ← Nat.mul_add]
      refine Nat.mul_le_mul_left _ ?_
      have : (k' + 1 + 1) * m = (k' + 1) * m + m := by ring
      rw [Nat.mul_add] at g3
      omega
    have g5 : (3 * Q + 9) * (m + 1) = 2 * (m + 1) * (Q + 1) + (m + 1) * (Q + 1) + 6 * (m + 1) := by ring
    omega

/-! ### The solvers of T3 at the last date -/

/-- The words of `EndGood` for one high cell. -/
def Ends (q : Site) (c : High σl) (Y : List Point) (κ : ℕ) (F : List Fixed) : Prop :=
  List.Forall₂ (fun (l : Lay) (f : Fixed) => f.p₀ = 0 ∧ f.p₁ = l.last ∧ f.Good l.ht c.t.l c.t.h c.t.v c.t.w (l.one q c.t Y) (l.two q c.t Y) κ q.n) c.lays F

/-- **The retirement of one high cell** with the points `Y`. -/
theorem retire_spec (hF : FixedGood P.PF) (hq : q.Good) {Y Z₀ : List Point} (hY : q.spot.Holds Y) (hZ : q.spot.Holds Z₀) {c : High σl} {k κ : ℕ} (hl : ∀ l ∈ c.lays, LayIs q c.t Z₀ k l κ)
    (ht : (c.t.l ≤ c.t.h ∧ c.t.v ≤ c.t.w ∧ c.t.l ≤ c.t.v ∧ c.t.h ≤ c.t.w) ∧ q.d ≤ c.t.l ∧ c.t.w ≤ q.e) :
    Ends q c Y (P.PF.unit q.n 0) (highRetireT q c (band Y c.t.l c.t.w)).val ∧
      (highRetireT q c (band Y c.t.l c.t.w)).cost ≤ (P.PF.unit q.n 0 * ((band Y c.t.l c.t.w).length + 8 * q.M * (band Z₀ c.t.l c.t.w).length + 1) + 1) * (c.lays.length + 1) := by
  have one : ∀ l ∈ c.lays, _ := fun l h => lay_fixed (PF := P.PF) (l := l) (Y := Y) (P := l.ps.toList) hF hq hY ht (by rw [Array.length_toList]; exact (hl l h).some)
    (fun p hp => ⟨let i := (hZ.inside p ((hl l h).points p hp).1).1; ⟨le_of_lt i.1, i.2⟩, ((hl l h).points p hp).2⟩) (hl l h).strict (by simp)
  have small : ∀ l ∈ c.lays, l.ps.size ≤ 8 * q.M * (band Z₀ c.t.l c.t.w).length := fun l h => by
    have w := (hl l h).wide
    have M1 := hq.bins.1
    have S1 : 1 ≤ q.S := hq.spot.scale.1
    calc l.ps.size ≤ (l.ps.size + 1) * (1 + 2 ^ k) * q.S := ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (by positivity))).trans (Nat.le_mul_of_pos_right _ S1)
      _ ≤ _ := w
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨e1, e2⟩ := each_spec (C := P.PF.unit q.n 0 * ((band Y c.t.l c.t.w).length + 8 * q.M * (band Z₀ c.t.l c.t.w).length + 1)) (fun l : Lay => fixedT q.a q.b c.t.l c.t.w c.t.l c.t.h c.t.v c.t.w (band Y c.t.l c.t.w) l.ps.toList) c.lays fun l h => by
    have a := (one l h).2.2
    have b := small l h
    rw [Array.length_toList] at a
    exact a.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.add_le_add_left b _)))
  refine ⟨?_, e2⟩
  change List.Forall₂ _ _ (traverseL _ _).val
  rw [e1, List.forall₂_map_right_iff]
  exact List.forall₂_same.2 fun l h => ⟨(one l h).1.1, (one l h).1.2, (one l h).2.1⟩

/-- **All solvers**: `W e` are the points given with the term `e`; `C` is a price for one point. -/
theorem close_spec {N A : ℕ} {C : Table (Cell σs σl)} {F : ℤ → Option (Cell σs σl)} (hC : Table.Is 0 N C F) (W : Item → List Point) (w : Item → ℕ) (Q : Item → High σl → List Fixed → Prop) : ∀ (es : List Item) (T : Table (List Fixed)) (G : ℤ → Option (List Fixed)),
    Table.Is 0 N T G → Listed N es → (∀ e ∈ es, ∀ c, F e.id = some (.high c) → Q e c (highRetireT q c (W e)).val ∧ (highRetireT q c (W e)).cost ≤ A * (w e + 1)) →
    let r := closeT q C (es.map fun e => (e, W e)) T
    ∃ G', Table.Is 0 N r.val G' ∧ (∀ e ∈ es, ∀ c, F e.id = some (.high c) → ∃ f, G' e.id = some f ∧ Q e c f) ∧ (∀ i, (∀ e ∈ es, (e.id : ℤ) ≠ i) → G' i = G i) ∧
      r.cost ≤ A * (es.map w).sum + es.length * (A + 2 * tableGood.1.unit N 0 + 1) + 1
  | [], T, G, hT, _, _ => ⟨G, hT, fun e he => absurd he List.not_mem_nil, fun i _ => rfl, by simp [closeT]⟩
  | e :: es, T, G, hT, hl, hc => by
    obtain ⟨l1, l2⟩ := hl.tail
    have i1 : (e.id : ℤ) ≤ N := by exact_mod_cast hl.small e List.mem_cons_self
    obtain ⟨⟨g1, g2⟩, -⟩ := (tableGood.2 (Cell σs σl) N 0 N (Int.natCast_nonneg _) (by omega)).2 C F hC e.id (Int.natCast_nonneg _) i1
    have ev : closeT q C ((e :: es).map fun e => (e, W e)) T = (do
        tick
        let c ← C.get e.id
        match c with
        | some (.high c) => do
          let F ← highRetireT q c (W e)
          let T' ← T.put e.id F
          closeT q C (es.map fun e => (e, W e)) T'
        | _ => closeT q C (es.map fun e => (e, W e)) T) := rfl
    have rest := fun x hx => hc x (List.mem_cons_of_mem _ hx)
    have cst : ∀ m : ℕ, A * (w e + m) + (es.length + 1) * (A + 2 * tableGood.1.unit N 0 + 1) + 1 = A * (w e + 1) + (2 * tableGood.1.unit N 0 + 1) + (A * m + es.length * (A + 2 * tableGood.1.unit N 0 + 1) + 1) := fun m => by ring
    dsimp only
    rw [ev]
    by_cases hh : ∃ c, F e.id = some (.high c)
    · obtain ⟨c, hF⟩ := hh
      obtain ⟨q1, q2⟩ := hc e List.mem_cons_self c hF
      obtain ⟨-, p⟩ := (tableGood.2 (List Fixed) N 0 N (Int.natCast_nonneg _) (by omega)).2 T G hT e.id (Int.natCast_nonneg _) i1
      obtain ⟨p1, p2⟩ := p (highRetireT q c (W e)).val
      obtain ⟨G', f1, f2, f3, f4⟩ := close_spec hC W w Q es _ _ p1 l1 rest
      simp only [val_bind, cost_bind, cost_tick, g1, hF]
      refine ⟨G', f1, fun x hx c' hc' => ?_, fun i hi => ?_, ?_⟩
      · rcases List.mem_cons.1 hx with rfl | hx
        · rw [hF] at hc'; cases hc'
          exact ⟨_, by rw [f3 _ l2]; exact if_pos rfl, q1⟩
        · exact f2 x hx c' hc'
      · rw [f3 i fun x hx => hi x (List.mem_cons_of_mem _ hx)]; exact if_neg fun c => hi e List.mem_cons_self c.symm
      · rw [List.map_cons, List.sum_cons, List.length_cons, cst]
        omega
    · push_neg at hh
      obtain ⟨G', f1, f2, f3, f4⟩ := close_spec hC W w Q es _ _ hT l1 rest
      have ans : ∀ r : Steps (Table (List Fixed)), r.val = (closeT q C (es.map fun e => (e, W e)) T).val → r.cost ≤ 1 + (tableGood.1.unit N 0 + (closeT q C (es.map fun e => (e, W e)) T).cost) →
          ∃ G', Table.Is 0 N r.val G' ∧ (∀ x ∈ e :: es, ∀ c, F x.id = some (.high c) → ∃ f, G' x.id = some f ∧ Q x c f) ∧ (∀ i, (∀ x ∈ e :: es, (x.id : ℤ) ≠ i) → G' i = G i) ∧
            r.cost ≤ A * ((e :: es).map w).sum + (e :: es).length * (A + 2 * tableGood.1.unit N 0 + 1) + 1 := fun r r1 r2 => by
        rw [r1]
        refine ⟨G', f1, fun x hx c' hc' => ?_, fun i hi => f3 i fun x hx => hi x (List.mem_cons_of_mem _ hx), ?_⟩
        · rcases List.mem_cons.1 hx with rfl | hx
          · exact absurd hc' (hh c')
          · exact f2 x hx c' hc'
        · rw [List.map_cons, List.sum_cons, List.length_cons, cst]
          omega
      cases hF : F e.id with
      | none => exact ans _ (by simp only [val_bind, g1, hF]) (by simp only [cost_bind, cost_tick, g1, hF]; omega)
      | some x => cases x with
        | ord o => exact ans _ (by simp only [val_bind, g1, hF]) (by simp only [cost_bind, cost_tick, g1, hF]; omega)
        | high c => exact absurd hF (hh c)

end RangeLIS.Curve.Little
