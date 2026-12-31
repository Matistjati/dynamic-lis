import RangeLIS.Curve.OCell

/-!
# The birth of a low crossing

**Paper:** `lem:low-step`.

`born_spec`: both divisions, the births of all groups, their tables, and the first opening.  The births of the groups are kept in `allWk`; the rest is linear in the number of points and groups, and **one** opening.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Low

open Steps
open RangeLIS.Curve.Ind
open RangeLIS.Curve.Rates (divideT)
open RangeLIS.PaperText.Below (Ev turnPt bits)
open RangeLIS.BelowHalf.Store (Table)

variable {A : Maker} {Y : Spec A} {B : ℕ} {W : Truth} {I : Ind.Place} {N : Ind.Num} {C : Box} {p u now : ℕ} {Z : List PaperText.Below.Pt}

/-- The groups at their birth. -/
def kidsOf (A : Maker) (sd : Seed) (o : Bool) (d e : ℤ) (D : ℕ) (R : List Rates.Range) : List (Kid A) :=
  R.map fun r => ⟨⟨o, r.a, r.b, d, e, D⟩, (A.birth sd ⟨o, r.a, r.b, d, e, D⟩ r.pts).val⟩

theorem kidsT_spec (sd : Seed) (o : Bool) (d e : ℤ) (D : ℕ) (R : List Rates.Range) : (kidsT A sd o d e D R).val = kidsOf A sd o d e D R ∧
    (kidsT A sd o d e D R).cost = (R.map fun r => (A.birth sd ⟨o, r.a, r.b, d, e, D⟩ r.pts).cost).sum + R.length + 1 := by
  constructor
  · unfold kidsT; rw [val_traverseL]; rfl
  · unfold kidsT; rw [cost_traverseL]; simp only [cost_bind, cost_pure, Nat.add_zero]

theorem sum_row_eq {α : Type} (f : α → ℕ) : ∀ (L : List α) (q : ℕ → ℕ), (∀ k c, L[k]? = some c → f c = q k) → (L.map f).sum = ∑ k ∈ Finset.range L.length, q k
  | [], q, _ => by simp
  | x :: L, q, h => by
    rw [List.map_cons, List.sum_cons, List.length_cons, Finset.sum_range_succ', Nat.add_comm]
    exact congrArg₂ (· + ·) (sum_row_eq f L (fun k => q (k + 1)) fun k c e => h (k + 1) c (by simpa using e)) (h 0 x rfl)

/-- One row at the birth. -/
theorem row_born {x : Cross A} {g g' : ℕ} {cut cut' : ℕ → ℤ} {S κ₀ : ℕ} (back : Bool) {R : List Rates.Range} (hl : R.length = ar g g' back) (E : ∀ k < ar g g' back, (seat W I C cut cut' u back k).Ok W)
    {o : Bool} {d e : ℤ} (hs : ∀ k (hk : k < R.length), (⟨o, R[k].a, R[k].b, d, e, u⟩ : Ind.Place) = seat W I C cut cut' u back k ∧ (∀ c, c ∈ R[k].pts ↔ c ∈ (seat W I C cut cut' u back k).pop W u) ∧ R[k].pts.Pairwise fun c c' => c.1 < c'.1) :
    ∃ r : ℕ → Script A, (∀ k, k < ar g g' back → ∃ d', (kidsOf A W.seed o d e u R)[k]? = some d' ∧ d'.I = seat W I C cut cut' u back k ∧ Follows Y W S κ₀ (r k) (seat W I C cut cut' u back k) (famOf W I C g g' cut cut' back k) u (x.lent back k) d'.st []) ∧
      (R.map fun r => (A.birth W.seed ⟨o, r.a, r.b, d, e, u⟩ r.pts).cost).sum = rowWk W r (ar g g' back) := by
  have D0 : ∀ k, (seat W I C cut cut' u back k).D₀ = u := fun k => by cases back <;> rfl
  have one : ∀ k, ∃ r : Script A, ∀ hk : k < R.length, Follows Y W S κ₀ r (seat W I C cut cut' u back k) (famOf W I C g g' cut cut' back k) u (x.lent back k) (A.birth W.seed ⟨o, R[k].a, R[k].b, d, e, u⟩ R[k].pts).val [] ∧
      wk W r = (A.birth W.seed ⟨o, R[k].a, R[k].b, d, e, u⟩ R[k].pts).cost := fun k => by
    by_cases hk : k < R.length
    · obtain ⟨h1, h2, h3⟩ := hs k hk
      have := Follows.born (Y := Y) (S := S) (κ₀ := κ₀) (φ := famOf W I C g g' cut cut' back k) (E k (by rw [← hl]; exact hk)) (Z := R[k].pts) ⟨by rw [D0]; exact h2, h3⟩ (x.lent back k)
      refine ⟨⟨seat W I C cut cut' u back k, famOf W I C g g' cut cut' back k, fun _ => x.lent back k, R[k].pts, [], u⟩, fun _ => ?_⟩
      rw [h1]
      rw [D0] at this
      exact this
    · exact ⟨⟨seat W I C cut cut' u back k, famOf W I C g g' cut cut' back k, fun _ => x.lent back k, [], [], u⟩, fun a => absurd a hk⟩
  choose r hr using one
  refine ⟨r, fun k hk => ?_, ?_⟩
  · have hk' : k < R.length := by rw [hl]; exact hk
    refine ⟨_, by unfold kidsOf; rw [List.getElem?_map, List.getElem?_eq_getElem hk']; rfl, (hs k hk').1, (hr k hk').1⟩
  · rw [← hl]
    exact sum_row_eq _ R _ fun k c e => by
      obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 e
      exact (hr k hk).2.symm

/-- The price of a birth without the groups. -/
noncomputable def birthU (nn : ℕ) : ℕ := 40 * (tp nn + 1)

theorem birth_total {z z₁ f₀ f₁ s₀ s₁ g g' τ t₀ t₁ t₂ a₀ a₁ o p : ℕ} (h1 : z ≤ p) (h2 : z₁ ≤ p) (f0 : f₀ ≤ z + 2) (f1 : f₁ ≤ z₁ + 2) (ht : t₀ ≤ τ ∧ t₁ ≤ τ ∧ t₂ ≤ τ) (ha : a₀ ≤ (τ + 1) * (g + 1) ∧ a₁ ≤ (τ + 1) * (g' + 1)) :
    f₀ + ((z + 1) + ((z₁ + 1) + (f₁ + ((s₀ + g + 1) + ((s₁ + g' + 1) + ((g + 1) + ((g' + 1) + (t₀ + (a₀ + (t₁ + (a₁ + (t₂ + o)))))))))))) ≤ s₀ + s₁ + o + 40 * (τ + 1) * (p + g + g' + 1) := by
  have e : 40 * (τ + 1) * (p + g + g' + 1) = (τ + 1) * (g + 1) + (τ + 1) * (g' + 1) + 3 * (τ + 1) + ((τ + 1) * (40 * p) + (τ + 1) * (39 * g) + (τ + 1) * (39 * g') + 35 * (τ + 1)) := by ring
  have x1 : 40 * p ≤ (τ + 1) * (40 * p) := Nat.le_mul_of_pos_left _ (Nat.succ_pos τ)
  have x2 : 39 * g ≤ (τ + 1) * (39 * g) := Nat.le_mul_of_pos_left _ (Nat.succ_pos τ)
  have x3 : 39 * g' ≤ (τ + 1) * (39 * g') := Nat.le_mul_of_pos_left _ (Nat.succ_pos τ)
  omega

/-- **The birth of a low crossing.** -/
theorem born_spec (h : Cell W I N C p u now Z) (hL : 1 ≤ N.L) (hS : 2 ≤ N.S) (hD : 1 ≤ N.D) {M' : Ind.Num} {V S κ₀ K κ nn : ℕ}
    (E : Env Y W I C (rowG W I N C p Z false) (rowG W I N C p Z true) (rowC W I N C p Z false) (rowC W I N C p Z true) M' u now V S κ₀ K) (hK : 1 ≤ K) (hM : M'.S = S ∧ 1 ≤ S ∧ 1 ≤ M'.save)
    (hn : W.n ^ 4 ≤ nn ∧ W.n ≤ nn ∧ rowG W I N C p Z false ≤ nn ∧ rowG W I N C p Z true ≤ nn) (hn' : p + 1 ≤ nn) (hκ : openGood.1.unit nn 0 ≤ κ) (hκ₀ : ap nn + tp nn + κ ≤ κ₀) : let x := bornT A N W.seed (bits W.n) p I C u Z
    ∃ O kl rs, Live Y W I C (rowG W I N C p Z false) (rowG W I N C p Z true) (rowC W I N C p Z false) (rowC W I N C p Z true) u V S κ₀ (bits W.n) (period N p) (p + 1) κ (periodGood.1.unit nn 0) u x.val O kl rs ∧ O.length = 1 ∧
      x.cost ≤ allWk W (rowG W I N C p Z false) (rowG W I N C p Z true) rs + opU W I C (rowC W I N C p Z false) (rowC W I N C p Z true) u now S M'.save K (rowG W I N C p Z false) (rowG W I N C p Z true) V nn + birthU nn * (p + rowG W I N C p Z false + rowG W I N C p Z true + 1) := by
  intro x
  obtain ⟨d1, d2⟩ := h.division hL hS
  have pH : 1 ≤ period N p := by
    unfold period
    have l := h.large
    have s : 1 ≤ N.S ^ 2 := Nat.one_le_pow _ _ (by omega)
    have dp : p ≤ N.D * p := Nat.le_mul_of_pos_left _ hD
    rw [Nat.one_le_div_iff s]; omega
  set g := rowG W I N C p Z false with eg
  set g' := rowG W I N C p Z true with eg'
  set cut := rowC W I N C p Z false with ecut
  set cut' := rowC W I N C p Z true with ecut'
  set R := rowR W I N C p Z false with eR
  set R' := rowR W I N C p Z true with eR'
  set F := kidsOf A W.seed I.g C.r₁ C.c₂ u R with eF
  set F' := kidsOf A W.seed (!I.g) (W.n - C.c₁) (W.n - C.r₁) u R' with eF'
  have lF : F.length = g := by rw [eF]; unfold kidsOf; rw [List.length_map]; rfl
  have lF' : F'.length = g' := by rw [eF']; unfold kidsOf; rw [List.length_map]; rfl
  obtain ⟨s0, s1⟩ := rep_start (α := Kid A) (c := g) (n := nn) hn.2.2.1
  obtain ⟨s0', s1'⟩ := rep_start (α := Kid A) (c := g') (n := nn) hn.2.2.2
  obtain ⟨so, so'⟩ := rep_start (α := Begin) (c := p + 1) (n := nn) hn'
  obtain ⟨t0, t1⟩ := fill_spec hn.2.2.1 F (by omega) s0
  obtain ⟨t0', t1'⟩ := fill_spec hn.2.2.2 F' (by omega) s0'
  -- the state before the first opening
  set x₀ : Cross A := ⟨W.X, W.n, C.r₁, C.c₁, C.c₂, bits W.n, period N p, g, g', (fillT 0 F (Table.start 0 g).val).val, (fillT 0 F' (Table.start 0 g').val).val, 0, 0, (Table.start 0 (p + 1)).val⟩ with ex₀
  obtain ⟨r₀, a1, a2⟩ := row_born (x := x₀) (S := S) (κ₀ := κ₀) (Y := Y) false (R := R) (g := g) (g' := g') rfl (fun k hk => E.seat_ok hk) (o := I.g) (d := C.r₁) (e := C.c₂) fun k hk => by
    obtain ⟨e1, e2, -⟩ := (d2 false).2 k hk
    exact ⟨by rw [e1.1, e1.2]; rfl, e2⟩
  obtain ⟨r₁, b1, b2⟩ := row_born (x := x₀) (S := S) (κ₀ := κ₀) (Y := Y) true (R := R') (g := g) (g' := g') rfl (fun k hk => E.seat_ok hk) (o := !I.g) (d := W.n - C.c₁) (e := W.n - C.r₁) fun k hk => by
    obtain ⟨e1, e2, -⟩ := (d2 true).2 k hk
    exact ⟨by rw [e1.1, e1.2]; rfl, e2⟩
  have i₀ : Inv Y W I C g g' cut cut' u V S κ₀ (bits W.n) (period N p) (p + 1) κ u x₀ [] (fun b => if b then F' else F) (fun b => if b then r₁ else r₀) :=
    ⟨⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨so, rfl, List.Pairwise.nil⟩, fun back => by cases back; exacts [⟨t0, lF⟩, ⟨t0', lF'⟩], fun back k hk => by cases back; exacts [a1 k hk, b1 k hk], fun o ho => absurd ho List.not_mem_nil, fun o ho => absurd ho List.not_mem_nil⟩
  obtain ⟨o, kl, rs, c1, c2, c3, -, c5, c6⟩ := open_spec i₀ E hK hM ⟨le_rfl, h.dates.1⟩ (fun o ho => absurd ho List.not_mem_nil) (Nat.zero_le _) hn hn' hκ hκ₀
  -- the program
  have f1 := kidsT_spec (A := A) W.seed I.g C.r₁ C.c₂ u R
  have f2 := kidsT_spec (A := A) W.seed (!I.g) (W.n - C.c₁) (W.n - C.r₁) u R'
  obtain ⟨tp1, tp2⟩ := turnPts_spec W.X W.n (Z.filter fun c => decide (c.2 ≤ C.c₁)) []
  have tp1 : (turnPtsT W.X W.n (Z.filter fun c => decide (c.2 ≤ C.c₁)) []).val = backPts W C Z := by rw [tp1, List.append_nil]; rfl
  have xv : x.val = (x₀.openT u).val := by
    show ((do
      let F₁ ← kidsT A W.seed I.g C.r₁ C.c₂ u R
      let B₁ ← kidsT A W.seed (!I.g) (W.n - C.c₁) (W.n - C.r₁) u (divideT N.S N.L p (W.X - I.b) (W.X - I.a) (turnPtsT W.X W.n (Z.filter fun c => decide (c.2 ≤ C.c₁)) []).val).val
      let g ← lenL F₁
      let g' ← lenL B₁
      let T₀ ← Table.start 0 g
      let T ← fillT 0 F₁ T₀
      let T₀' ← Table.start 0 g'
      let T' ← fillT 0 B₁ T₀'
      let O ← Table.start 0 (p + 1)
      let x : Cross A := ⟨W.X, W.n, C.r₁, C.c₁, C.c₂, bits W.n, period N p, g, g', T, T', 0, 0, O⟩
      x.openT u : Steps (Cross A))).val = _
    rw [tp1]
    show ((do
      let F₁ ← kidsT A W.seed I.g C.r₁ C.c₂ u R
      let B₁ ← kidsT A W.seed (!I.g) (W.n - C.c₁) (W.n - C.r₁) u R'
      let g ← lenL F₁
      let g' ← lenL B₁
      let T₀ ← Table.start 0 g
      let T ← fillT 0 F₁ T₀
      let T₀' ← Table.start 0 g'
      let T' ← fillT 0 B₁ T₀'
      let O ← Table.start 0 (p + 1)
      let x : Cross A := ⟨W.X, W.n, C.r₁, C.c₁, C.c₂, bits W.n, period N p, g, g', T, T', 0, 0, O⟩
      x.openT u : Steps (Cross A))).val = _
    simp only [val_bind, f1.1, f2.1, val_lenL]
    rw [← eF, ← eF', lF, lF']
  have xc : x.cost = (divideT N.S N.L p I.a I.b Z).cost + ((Z.length + 1) + (((Z.filter fun c => decide (c.2 ≤ C.c₁)).length + 1) + ((divideT N.S N.L p (W.X - I.b) (W.X - I.a) (backPts W C Z)).cost + ((kidsT A W.seed I.g C.r₁ C.c₂ u R).cost + ((kidsT A W.seed (!I.g) (W.n - C.c₁) (W.n - C.r₁) u R').cost + ((g + 1) + ((g' + 1) +
      ((Table.start (α := Kid A) 0 g).cost + ((fillT 0 F (Table.start 0 g).val).cost + ((Table.start (α := Kid A) 0 g').cost + ((fillT 0 F' (Table.start 0 g').val).cost + ((Table.start (α := Begin) 0 (p + 1)).cost + (x₀.openT u).cost)))))))))))) := by
    show (divideT N.S N.L p I.a I.b Z).cost + ((Z.length + 1) + ((turnPtsT W.X W.n (Z.filter fun c => decide (c.2 ≤ C.c₁)) []).cost + ((do
      let R' ← divideT N.S N.L p (W.X - I.b) (W.X - I.a) (turnPtsT W.X W.n (Z.filter fun c => decide (c.2 ≤ C.c₁)) []).val
      let F₁ ← kidsT A W.seed I.g C.r₁ C.c₂ u R
      let B₁ ← kidsT A W.seed (!I.g) (W.n - C.c₁) (W.n - C.r₁) u R'
      let g ← lenL F₁
      let g' ← lenL B₁
      let T₀ ← Table.start 0 g
      let T ← fillT 0 F₁ T₀
      let T₀' ← Table.start 0 g'
      let T' ← fillT 0 B₁ T₀'
      let O ← Table.start 0 (p + 1)
      let x : Cross A := ⟨W.X, W.n, C.r₁, C.c₁, C.c₂, bits W.n, period N p, g, g', T, T', 0, 0, O⟩
      x.openT u : Steps (Cross A))).cost)) = _
    rw [tp1, tp2]
    have e : (divideT N.S N.L p (W.X - I.b) (W.X - I.a) (backPts W C Z)).val = R' := rfl
    simp only [val_bind, cost_bind, e, f1.1, f2.1, val_lenL, cost_lenL]
    rw [← eF, ← eF', lF, lF']
  have wk0 : allWk W g g' rs = rowWk W r₀ g + rowWk W r₁ g' := by
    unfold allWk
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun k hk => c5 false k (Finset.mem_range.1 hk)) (Finset.sum_congr rfl fun k hk => c5 true k (Finset.mem_range.1 hk))
  have own0 : (span I C u).own W u u = [] := by
    unfold Ind.Place.own PaperText.Below.evsAt
    have : (W.es.take u).drop u = [] := List.drop_eq_nil_of_le (by rw [List.length_take]; omega)
    split_ifs <;> simp [this]
  refine ⟨[o], kl, rs, ⟨by rw [xv]; exact c1, by rw [List.map_singleton, c2]; rfl, fun o' ho' => ?_, by rw [xv, c3]; exact pH, fun j hj => by simp at hj, ?_⟩, rfl, ?_⟩
  · have : o = o' := by simpa using ho'
    subst this
    rw [xv, c3, c2, own0]; rfl
  · rw [xv, c3]; show 0 * _ + 0 = ((span I C u).own W u u).length
    rw [own0]; simp
  · have a2 : _ = rowWk W r₀ g := a2
    have b2 : _ = rowWk W r₁ g' := b2
    rw [xc, f1.2, f2.2, wk0, ← a2, ← b2]
    have q0 := Rates.divideT_cost N.S N.L p I.a I.b Z
    have q1 := Rates.divideT_cost N.S N.L p (W.X - I.b) (W.X - I.a) (backPts W C Z)
    have ql : (backPts W C Z).length = (Z.filter fun c => decide (c.2 ≤ C.c₁)).length := by unfold backPts; rw [List.length_reverse, List.length_map]
    rw [ql] at q1
    rw [lF] at t1
    rw [lF'] at t1'
    refine (birth_total h.held ((List.length_filter_le _ _).trans h.held) q0 q1 ⟨s1, s1', so'⟩ ⟨t1, t1'⟩).trans ?_
    unfold birthU
    exact Nat.add_le_add_right (Nat.add_le_add_left c6 _) _

end RangeLIS.Curve.Low
