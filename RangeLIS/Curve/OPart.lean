import RangeLIS.Curve.OFit

/-!
# Two dates in one period

**Paper:** `lem:low-step`.

`part_spec`: `partT` is (21) with the desks of both rows, all from the state `x` at the present date.  Its flags are at most a constant for each event **between the two dates**; its price is the one of `Price21`: `(1 + g + g') (m + 1)` for `m ≥ 3 ·` events since the opening, and the loads of the groups.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Low

open Steps
open RangeLIS.Curve.Ind
open RangeLIS.Curve.Pass
open RangeLIS.BelowHalf.Meet (Shape Mat)
open RangeLIS.PaperText.Below (Ev evsAt bits NN)
open DynLIS.CubeOuter (Price lg)

variable {A : Maker} {Y : Spec A} {W : Truth} {I : Ind.Place} {C : Box} {g g' : ℕ} {cut cut' : ℕ → ℤ} {M' : Ind.Num} {u now V S κ₀ K L H c κ D nn : ℕ} {x : Cross A} {O : List Begin} {kl : Bool → List (Kid A)} {rs : Bool → ℕ → Script A}

theorem test_moved {ν : Type} {f f' : ℕ → Factor} {Note Note' : ℕ → Bool → ℤ → ℤ → ν → Prop} {k k' N κt τ τ' : ℕ} {test : List (Case ν) → Steps (List Bool)} (h : TestGood f Note k test N κt τ) (e : f k = f' k') (n : Note k = Note' k') (ht : τ ≤ τ') : TestGood f' Note' k' test N κt τ' := by
  intro L a b
  obtain ⟨q1, q2, q3⟩ := h L (fun y hy => by
    obtain ⟨r1, r2, r3⟩ := a y hy
    exact ⟨by rw [e]; exact r1, by rw [n]; exact r2, by rw [n]; exact r3⟩) b
  exact ⟨by rw [← e]; exact q1, q2, q3.trans (Nat.add_le_add_left ht _)⟩

theorem two_pow_bits {n m : ℕ} (h : m ≤ 4 * n + 4) : m < 2 ^ bits n := by
  have a : NN n ≤ 2 ^ bits n := Nat.le_pow_clog (by norm_num) _
  unfold NN at a; omega

theorem bits_le_lg {n nn : ℕ} (h : 64 * (n + 2) ≤ nn) : bits n ≤ lg nn := by
  unfold bits lg
  refine Nat.clog_le_of_le_pow ?_
  have : NN n ≤ nn + 2 := by unfold NN; omega
  exact this.trans (Nat.lt_pow_succ_log_self (by norm_num) _).le

/-- All loads and rows of a crossing, for `m` events. -/
def rowsP (W : Truth) (I : Ind.Place) (C : Box) (cut cut' : ℕ → ℤ) (u now : ℕ) (N' : Ind.Num) (K g g' m : ℕ) : ℕ := (1 + g + g') * (m + 1) + ∑ k ∈ Finset.range g, ld W I C cut cut' u now N' K false k + ∑ k ∈ Finset.range g', ld W I C cut cut' u now N' K true k

/-- The constant of a screen in one period. -/
noncomputable def partU (nn K κ : ℕ) : ℕ := 1000 * (lowScreenGood.1.unit nn 0 + tp nn + K + 1) ^ 3 * ((K + 6 + κ) * (K + 1)) ^ 2

theorem part_num {U X K a₀ a₁ T s₁ s₂ τ : ℕ} (hK : K + 1 ≤ U) (hX : 1 ≤ X) (hτ : τ + 1 ≤ U) (h : a₀ ≤ 100 * U ^ 2 * X ^ 2 * T + U ^ 2 * (K * (2 * s₁) + 2 * s₁ + 2 * (K * (2 * s₂)))) (h' : a₁ ≤ (τ + 1) * (8 * T)) : a₀ + a₁ ≤ 1000 * U ^ 3 * X ^ 2 * (T + s₁ + s₂) := by
  have u1 : 1 ≤ U := by omega
  have x1 : 1 ≤ X ^ 2 := Nat.one_le_pow _ _ hX
  have c1 : K * (2 * s₁) + 2 * s₁ + 2 * (K * (2 * s₂)) ≤ U * (4 * (s₁ + s₂)) := by
    calc _ ≤ (K + 1) * (4 * (s₁ + s₂)) := by nlinarith
      _ ≤ _ := Nat.mul_le_mul_right _ hK
  have c2 : U ^ 2 * (K * (2 * s₁) + 2 * s₁ + 2 * (K * (2 * s₂))) ≤ U ^ 3 * X ^ 2 * (4 * (s₁ + s₂)) := by
    calc _ ≤ U ^ 2 * (U * (4 * (s₁ + s₂))) := Nat.mul_le_mul_left _ c1
      _ = U ^ 3 * (4 * (s₁ + s₂)) := by ring
      _ ≤ U ^ 3 * X ^ 2 * (4 * (s₁ + s₂)) := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ x1)
  have c3 : 100 * U ^ 2 * X ^ 2 * T ≤ U ^ 3 * X ^ 2 * (100 * T) := by
    calc _ = U ^ 2 * X ^ 2 * (100 * T) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right u1 (by norm_num)))
  have c4 : (τ + 1) * (8 * T) ≤ U ^ 3 * X ^ 2 * (8 * T) := Nat.mul_le_mul_right _ (hτ.trans ((Nat.le_self_pow (by norm_num) U).trans (Nat.le_mul_of_pos_right _ x1)))
  calc _ ≤ U ^ 3 * X ^ 2 * (100 * T) + U ^ 3 * X ^ 2 * (4 * (s₁ + s₂)) + U ^ 3 * X ^ 2 * (8 * T) := by omega
    _ = U ^ 3 * X ^ 2 * (108 * T + 4 * (s₁ + s₂)) := by ring
    _ ≤ U ^ 3 * X ^ 2 * (1000 * (T + s₁ + s₂)) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

/-! ### The program with its lists -/

/-- The desks of the turned row, from the opening `π` to the date `v`. -/
def backs (x : Cross A) (δ : ℤ) (B : List (Kid A)) (π v : ℕ) : List (Desk (Notes ℕ)) := ((List.range' 0 B.length).zip B).map fun e : ℕ × Kid A => (A.desk (x.lent true e.1) e.2.st π v).move δ

/-- The desks of the forward row. -/
def fronts (x : Cross A) (F : List (Kid A)) (π v k : ℕ) : Desk (Notes ℕ) := match F.toArray[k]? with
  | none => noDesk
  | some c => A.desk (x.lent false k) c.st π v

/-- The raw tests of the forward row. -/
def raws (A : Maker) (F : List (Kid A)) (s t k : ℕ) (L : List (Case (Notes ℕ))) : Steps (List Bool) := match F.toArray[k]? with
  | none => return []
  | some c => A.test c.st s t L

/-- (21) for the lists `F`, `B` of groups. -/
def askT (x : Cross A) (a μ b δ : ℤ) (L g : ℕ) (F B : List (Kid A)) (old : Entry) (π s t : ℕ) : Steps Screen :=
  lowScreenT L g L L a μ b (fun d => if d then backs x δ B π t else backs x δ B π s) (fun Qs => walkT (fun d => lowCrew a b (Qs d) L (fronts x F π (if d then t else s))) (fun _ => return a) (fun _ => old) g L L) (raws A F s t)

theorem part_eq (h : Inv Y W I C g g' cut cut' u V S κ₀ L H c κ D x O kl rs) (hn : g ≤ nn ∧ g' ≤ nn) (hn' : c ≤ nn) {j s t : ℕ} (hj : j < O.length) : let r := x.partT j s t; let q := askT x C.r₁ C.c₁ C.c₂ (W.n - C.c₁) L g (kl false) (kl true) (famReadT O[j].exit) O[j].date s t
    r.val = q.val ∧ r.cost ≤ q.cost + (tp nn + 1) * (8 * (1 + g + g')) := by
  intro r q
  obtain ⟨x1, x2, x3⟩ := h.ends
  have dl : x.δ = W.n - C.c₁ := by unfold Cross.δ; rw [h.grid.2, x2]
  have ln : ∀ back, (kl back).length = ar g g' back := fun back => (h.rows back).2
  have l0 : (kl false).length = g := ln false
  have l1 : (kl true).length = g' := ln true
  obtain ⟨o1, o2⟩ := h.book.rep.get hn' (k := j) (by have := h.book.rep.len; omega)
  rw [List.getElem?_eq_getElem hj] at o1
  obtain ⟨f1, f2⟩ := all_spec (h.rows false).1 (n := nn) (show ar g g' false ≤ nn from hn.1) (k := g) l0.symm
  obtain ⟨b1, b2⟩ := all_spec (h.rows true).1 (n := nn) (show ar g g' true ≤ nn from hn.2) (k := g') l1.symm
  obtain ⟨n1, n2⟩ := numT_spec (kl true) 0
  have f1 : (allT x.fwd g []).val = kl false := f1
  have b1 : (allT x.bwd g' []).val = kl true := b1
  have lZ : ((List.range' 0 (kl true).length).zip (kl true)).length = g' := by rw [List.length_zip, List.length_range', l1]; exact Nat.min_self _
  have f2 : (allT x.fwd g []).cost ≤ (tp nn + 1) * (g + 1) := by rw [l0] at f2; exact f2
  have b2 : (allT x.bwd g' []).cost ≤ (tp nn + 1) * (g' + 1) := by rw [l1] at b2; exact b2
  constructor
  · show (x.partT j s t).val = _
    unfold Cross.partT
    simp only [val_bind, o1, h.nums.1, h.nums.2.2.1, h.nums.2.2.2, f1, b1, n1, val_mapL, val_toArrayL, x1, x2, x3, dl]
    rfl
  · have e : r.cost = (x.opens.get j).cost + ((allT x.fwd g []).cost + (((kl false).length + 1) + ((allT x.bwd g' []).cost + ((numT 0 (kl true)).cost + ((g' + 1) + ((g' + 1) + q.cost)))))) := by
      show (x.partT j s t).cost = _
      unfold Cross.partT
      simp only [val_bind, cost_bind, o1, h.nums.1, h.nums.2.2.1, h.nums.2.2.2, f1, b1, n1, val_mapL, cost_mapL, val_toArrayL, cost_toArrayL, x1, x2, x3, dl, lZ]
      rfl
    rw [e, n2, l0, l1]
    have a : (tp nn + 1) * (8 * (1 + g + g')) = (tp nn + 1) * (g + 1) + (tp nn + 1) * (g' + 1) + (tp nn + 1) * (7 * g + 7 * g' + 6) := by ring
    have b : 7 * g + 7 * g' + 6 + tp nn ≤ (tp nn + 1) * (7 * g + 7 * g' + 6) := by nlinarith
    omega

theorem Desk.Good.note {ν : Type} {Q : Desk ν} {R : Row} {Note Note' : ℤ → ℤ → ν → Prop} {k κ φ D c P : ℕ} (h : Q.Good R Note k κ φ D c P) (e : ∀ x j a, Note x j a → Note' x j a) : Q.Good R Note' k κ φ D c P where
  points L ord hL := ⟨(h.points L ord hL).1.imp fun _ _ q => ⟨q.1, q.2.1, e _ _ _ q.2.2⟩, (h.points L ord hL).2⟩
  frozen L ord hL := ⟨(h.frozen L ord hL).1.imp fun _ _ q => ⟨q.1, q.2.1, e _ _ _ q.2.2⟩, (h.frozen L ord hL).2⟩
  before := h.before
  screen := h.screen

/-- **(21) for the state `x`**: any two dates `s ≤ t` in the period of the opening `j`. -/
theorem part_spec (h : Inv Y W I C g g' cut cut' u V S κ₀ L H c κ D x O kl rs) (E : Env Y W I C g g' cut cut' M' u now V S κ₀ K) (hs : 1 ≤ M'.save ∧ 1 ≤ M'.S) (hL : L = bits W.n) (hD : D ≤ now) (hn : 64 * (W.n + 2) ≤ nn ∧ g ≤ nn ∧ g' ≤ nn) (hn' : c ≤ nn)
    {j s t m : ℕ} (hj : j < O.length) (h1 : O[j].date ≤ s) (h2 : s ≤ t) (h3 : t ≤ stop O D j) (h4 : t ≤ D) (m1 : 3 * ((span I C u).own W O[j].date t).length ≤ m) (m2 : m ≤ W.n ^ 2 + W.es.length) (m3 : m ≤ nn) :
    let r := x.partT j s t; ∃ ρ, r.val.Good (full C.r₁ C.c₁ C.c₁ C.c₂) (fun i k => I.score W t i k - I.score W s i k) (lowScreenGood.1.unit nn 0) (19 * ((K + 6 + κ) * (K + 1)) * ((span I C u).own W s t).length) ρ ∧
      ρ + r.cost ≤ partU nn K κ * rowsP W I C cut cut' u now M' K g g' m := by
  intro r
  have uj := (h.past _ (List.getElem_mem hj)).1
  have pg := h.pages _ (List.getElem_mem hj)
  obtain ⟨e1, e2⟩ := part_eq (s := s) (t := t) h hn.2 hn' hj
  set π := O[j].date with eπ
  have od := E.order
  have la := E.labels
  have us : u ≤ s := uj.trans h1
  have ln : ∀ back, (kl back).length = ar g g' back := fun back => (h.rows back).2
  have l0 : (kl false).length = g := ln false
  have l1 : (kl true).length = g' := ln true
  have lb : L ≤ lg nn := by rw [hL]; exact bits_le_lg hn.1
  have pw : ∀ {a : ℤ}, a ≤ 4 * W.n + 4 → a < 2 ^ L := fun {a} ha => by
    have : ((4 * W.n + 4 : ℕ) : ℤ) < ((2 ^ L : ℕ) : ℤ) := by rw [hL]; exact_mod_cast two_pow_bits (n := W.n) (m := 4 * W.n + 4) le_rfl
    push_cast at this; omega
  have day_ : ∀ d : Bool, π ≤ (if d then t else s) ∧ (if d then t else s) ≤ stop O D j ∧ (if d then t else s) ≤ D ∧ (if d then t else s) ≤ t := fun d => by
    cases d
    · exact ⟨h1, h2.trans h3, h2.trans h4, h2⟩
    · exact ⟨h1.trans h2, h3, h4, le_rfl⟩
  have cnt : ∀ d : Bool, ((span I C u).own W π (if d then t else s)).length ≤ ((span I C u).own W π t).length := fun d => by
    rw [Ind.Place.own_split (day_ d).1 (day_ d).2.2.2, List.length_append]; omega
  -- one group
  have F' : ∀ k (hk : k < g), ∃ d, (kl false)[k]? = some d ∧ (kl false).toArray[k]? = some d := fun k hk => by
    obtain ⟨d, hd, -⟩ := h.kids false k hk
    exact ⟨d, hd, by rw [List.getElem?_toArray]; exact hd⟩
  have own_le : ∀ back k, k < ar g g' back → ∀ v w, ((seat W I C cut cut' u back k).own W v w).length ≤ ((span I C u).own W v w).length := fun back k hk v w =>
    seat_own E.cuts od.2 (fun {i m} a b => E.cut_mono a b) (fun {i m} a b => E.cut_mono' a b) hk v w
  set Nt : ℕ → Bool → ℤ → ℤ → Notes ℕ → Prop := fun k d => match k with
    | 0 => fun _ _ _ => True
    | k + 1 => (Y.of W (rs false k)).note (if d then t else s) with eNt
  set Nt' : ℕ → ℤ → ℤ → Notes ℕ → Prop := fun k y i a => (Y.of W (rs true k)).note s (y + (W.n - C.c₁)) (i + (W.n - C.c₁)) a ∨ (Y.of W (rs true k)).note t (y + (W.n - C.c₁)) (i + (W.n - C.c₁)) a with eNt'
  have sc := lowScreenGood.2 (Notes ℕ) (betw W I C g cut π s t) g' (local_ W cut') (fun d => if d then backs x (W.n - C.c₁) (kl true) π t else backs x (W.n - C.c₁) (kl true) π s) (fun d => fronts x (kl false) π (if d then t else s)) (famReadT O[j].exit) (raws A (kl false) s t)
    Nt' Nt (K + 5 + κ) K K m nn L L L L (fun k => ((seat W I C cut cut' u false k).own W π t).length) (fun k => K * (2 * ld W I C cut cut' u now M' K false k)) (fun k => K * ((seat W I C cut cut' u false k).own W s t).length)
    (fun k => K * (((seat W I C cut cut' u false k).own W s t).length + 1) + K * (2 * ld W I C cut cut' u now M' K false k)) (fun _ k => K * (2 * ld W I C cut cut' u now M' K true k))
    (fun d => by
      rw [betw_since h1 h2 d]
      refine ⟨E.ok (day_ d).1, E.turned _ _, ?_, ?_⟩
      · rw [back_count (u := u) E.cuts]
        have := flip_own (W := W) (I := I) (C := C) (u := u) (v := π) (s := if d then t else s) E.cuts od.2 (le_refl (cut' 0)) (le_refl (cut' g'))
        have := cnt d; omega
      · rw [at_count (u := u) E.cuts]; have := cnt d; omega)
    m3 (show C.c₂ - C.r₁ ≤ nn by omega) ⟨pw (show C.c₂ - C.r₁ ≤ 4 * W.n + 4 by omega), by omega⟩ ⟨pw (show C.c₁ + C.c₂ - (C.r₁ + C.r₁) + 1 ≤ 4 * W.n + 4 by omega), by omega⟩ ⟨(pw (show C.c₁ - C.r₁ + 1 ≤ 4 * W.n + 4 by omega)).le, by omega⟩ ⟨(pw (show 2 * (C.c₁ - C.r₁) + 2 * (C.c₂ - C.r₁) + 1 ≤ 4 * W.n + 4 by omega)).le, by omega⟩
    (fun d => by
      have lb' : ∀ v, (backs x (W.n - C.c₁) (kl true) π v).length = g' := fun v => by unfold backs; rw [List.length_map, List.length_zip, List.length_range', l1]; exact Nat.min_self _
      have eb : (if d then backs x (W.n - C.c₁) (kl true) π t else backs x (W.n - C.c₁) (kl true) π s) = backs x (W.n - C.c₁) (kl true) π (if d then t else s) := by cases d <;> rfl
      rw [eb]
      refine ⟨lb' _, fun k hk => ?_⟩
      have hk' : k < g' := by rw [lb'] at hk; exact hk
      obtain ⟨dk, hd, -⟩ := h.kids true k hk'
      have ek : (backs x (W.n - C.c₁) (kl true) π (if d then t else s))[k] = (A.desk (x.lent true k) dk.st π (if d then t else s)).move (W.n - C.c₁) := by
        refine Option.some.inj ?_
        rw [← List.getElem?_eq_getElem hk]
        unfold backs
        rw [List.getElem?_map]
        have : ((List.range' 0 (kl true).length).zip (kl true))[k]? = some (k, dk) := by
          rw [List.getElem?_zip_eq_some]; exact ⟨by rw [List.getElem?_range' (by rw [l1]; exact hk')]; simp, hd⟩
        rw [this]; rfl
      refine ⟨((seat W I C cut cut' u true k).own W π (if d then t else s)).length, ?_, ?_⟩
      · have := own_le true k hk' π (if d then t else s); have := cnt d; omega
      rw [ek, betw_since h1 h2 d]
      have fit := fits_back E (g' := g') hk' (day_ d).1 (m := m) (by have := cnt d; omega) m2
      have := (h.serves E hs hD (back := true) hk' hd).2 j hj _ (day_ d).1 (day_ d).2.1 (day_ d).2.2.1 _ m fit
      refine Desk.Good.note (Desk.Good.mono (Desk.Good.move this) (by omega) le_rfl le_rfl le_rfl) fun y i a q => ?_
      cases d
      · exact Or.inl q
      · exact Or.inr q)
    (fun k hk => by
      have hk : k < g := hk
      refine ⟨by have := own_le false k hk π t; omega, fun d => ?_⟩
      obtain ⟨dk, hd, hd'⟩ := F' k hk
      have ek : fronts x (kl false) π (if d then t else s) k = A.desk (x.lent false k) dk.st π (if d then t else s) := by unfold fronts; rw [hd']
      rw [betw_since h1 h2 d, ek]
      have fit := fits_front E (g := g) hk (day_ d).1 (m := m) (by have := cnt d; omega) m2
      have := (h.serves E hs hD (back := false) hk hd).2 j hj _ (day_ d).1 (day_ d).2.1 (day_ d).2.2.1 _ m fit
      refine Desk.Good.mono this (by omega) le_rfl ?_ le_rfl
      have sp : ((seat W I C cut cut' u false k).own W π t).length = ((seat W I C cut cut' u false k).own W π (if d then t else s)).length + ((seat W I C cut cut' u false k).own W (if d then t else s) t).length := by
        rw [← List.length_append, ← Ind.Place.own_split (day_ d).1 (day_ d).2.2.2]
      show ((seat W I C cut cut' u false k).own W π (if d then t else s)).length ≤ ((seat W I C cut cut' u false k).own W π t).length
      omega)
    (by
      rw [betw_since h1 h2 false]
      exact Entry.Reads.mono pg.exit (by omega))
    (fun k hk => by
      have hk : k < g := hk
      obtain ⟨dk, hd, hd'⟩ := F' k hk
      have ek : raws A (kl false) s t k = A.test dk.st s t := by funext L; unfold raws; rw [hd']
      rw [ek, betw_gap E h1]
      refine test_moved ((h.serves E hs hD (back := false) hk hd).1 s t us h2 h4) ?_ rfl le_rfl
      show (seat W I C cut cut' u false k).raw W s t = ⟨_, fun d => (at_ W I C g cut s t).row.M k d⟩
      have : (fun d => (at_ W I C g cut s t).row.M k d) = fun b : Bool => (seat W I C cut cut' u false k).score W (if b then t else s) := by
        funext d; exact at_raw (u := u) E.one E.run h2 k
      rw [this]; rfl)
  obtain ⟨s1, s2⟩ := sc
  have T0 : (betw W I C g cut π s t).gap.T false = I.score W s := by rw [betw_gap E h1]; exact at_T (d := false) E.one E.run h2 E.cuts
  have T1 : (betw W I C g cut π s t).gap.T true = I.score W t := by rw [betw_gap E h1]; exact at_T (d := true) E.one E.run h2 E.cuts
  have gc : (betw W I C g cut π s t).gap.count = ((span I C u).own W s t).length := by rw [betw_gap E h1]; exact at_count (u := u) E.cuts
  rw [T0, T1, gc] at s1
  set U := lowScreenGood.1.unit nn 0 + tp nn + K + 1 with eU
  set X := (K + 6 + κ) * (K + 1) with eX
  have X1 : K + 1 ≤ X := Nat.le_mul_of_pos_left _ (by omega)
  have cs : ∑ k ∈ Finset.range g, ((seat W I C cut cut' u false k).own W s t).length ≤ ((span I C u).own W s t).length := by
    obtain ⟨a, -⟩ := lanes_sum (W := W) (v := s) (s := t) cut g E.cuts.mono (fun a b => lane I C u a b) fun a b => ⟨rfl, rfl, rfl, rfl, rfl⟩
    refine (le_of_eq a).trans (le_of_eq ?_)
    show ((lane I C u (cut 0) (cut g)).own W s t).length = _
    rw [E.cuts.first.1, E.cuts.first.2]; rfl
  have mc : ((span I C u).own W s t).length ≤ m := by
    have : ((span I C u).own W π t).length = ((span I C u).own W π s).length + ((span I C u).own W s t).length := by rw [← List.length_append, ← Ind.Place.own_split h1 h2]
    omega
  obtain ⟨p1, p2⟩ := price21 U X m g g' ((span I C u).own W s t).length K (fun k => K * ((seat W I C cut cut' u false k).own W s t).length) (fun k => K * (((seat W I C cut cut' u false k).own W s t).length + 1) + K * (2 * ld W I C cut cut' u now M' K false k))
    (fun k => ((seat W I C cut cut' u false k).own W s t).length) (fun k => K * (2 * ld W I C cut cut' u now M' K false k)) (fun k => 2 * ld W I C cut cut' u now M' K false k) (fun _ k => K * (2 * ld W I C cut cut' u now M' K true k)) (by omega) (by omega) mc (X1.trans (Nat.le_mul_of_pos_left _ (by omega))) cs fun k _ => by
      have k1 : K ≤ X := by omega
      have k2 : K ≤ U := by omega
      refine ⟨Nat.mul_le_mul_right _ k1, ?_⟩
      show K * (((seat W I C cut cut' u false k).own W s t).length + 1) + K * (2 * ld W I C cut cut' u now M' K false k) ≤ _
      rw [Nat.mul_add U]
      refine Nat.add_le_add ?_ (Nat.mul_le_mul_right _ k2)
      exact (Nat.mul_le_mul_right _ k1).trans (Nat.le_mul_of_pos_left _ (by omega))
  have hX : (K + 5 + κ + 1) * (K + 1) = X := by rw [eX]; congr 1; omega
  rw [hX] at s1 s2
  refine ⟨_, by rw [e1]; exact s1.mono le_rfl p2, ?_⟩
  have uu : lowScreenGood.1.unit nn 0 ≤ U := by omega
  refine le_trans (Nat.add_le_add (Nat.mul_le_mul_right _ uu) (e2.trans (Nat.add_le_add_right (s2.trans (Nat.mul_le_mul_right _ uu)) _))) ?_
  rw [Nat.add_left_comm, ← Nat.add_assoc]
  refine le_trans (Nat.add_le_add_right p1 _) ?_
  refine part_num (K := K) (s₁ := ∑ k ∈ Finset.range g, ld W I C cut cut' u now M' K false k) (s₂ := ∑ k ∈ Finset.range g', ld W I C cut cut' u now M' K true k) (U := U) (X := X) (τ := tp nn) (T := (1 + g + g') * (m + 1)) (by omega) (by omega) (by omega) (le_of_eq ?_) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos m))))
  simp only [Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_bool, smul_eq_mul]

end RangeLIS.Curve.Low
