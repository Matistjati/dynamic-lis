import RangeLIS.PaperText.CTimeTables

/-! # Time, 5: what a probe does in one short window and in one layer

"A short window returns its best value at `z` and its least and greatest best row. A layer does the same as follows. The second tree gives the least and the
greatest best pivot at `z`. The first tree gives the least best row for the first of them, and the greatest best row for the second." (§"Probe".) The single
values come from programs that read the profile (`rf`), the scores `T(x,z)` of a short window (`rt`) and the first and second legs of a layer (`ra`, `rb`), each in
at most `τ` steps: "A single value is computed in `Õ(1)` time (`sec:legs`)". "The weights are not stored; `w_i` is computed from the first tree." -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText Steps

variable {Q : ℕ} {C : View Q} {W : ℕ × ℕ} {D q τ lam : ℕ}

/-! ## Single values -/

/-- `rf` reads the profile. -/
def RdF (C : View Q) (rf : ℕ → Steps ℤ) (τ : ℕ) : Prop := ∀ x ≤ C.Y, (rf x).val = (C.f x : ℤ) ∧ (rf x).cost ≤ τ
/-- `rt` reads the scores of a short window. -/
def RdT (C : View Q) (W : ℕ × ℕ) (rt : ℕ → ℕ → Steps ℤ) (τ : ℕ) : Prop :=
  ∀ x z, W.1 ≤ x → x ≤ z → z ≤ W.2 → (rt x z).val = T C.M C.P x z ∧ (rt x z).cost ≤ τ
/-- `ra j x` reads the first leg of the pivot number `j`. -/
def RdA (C : View Q) (W : ℕ × ℕ) (L : Array (ℕ × ℕ)) (ra : ℕ → ℕ → Steps ℤ) (τ : ℕ) : Prop :=
  ∀ j < L.size, ∀ x, W.1 ≤ x → x < L[j]!.2 → (ra j x).val = ch C.P (0, x) L[j]! ∧ (ra j x).cost ≤ τ
/-- `rb i z` reads the second leg of the pivot number `i`. -/
def RdB (C : View Q) (W : ℕ × ℕ) (L : Array (ℕ × ℕ)) (rb : ℕ → ℕ → Steps ℤ) (τ : ℕ) : Prop :=
  ∀ i < L.size, ∀ z, L[i]!.2 ≤ z → z ≤ W.2 → (rb i z).val = ch C.P L[i]! (C.M, z) ∧ (rb i z).cost ≤ τ

/-- `f(x) + T(x,z)`. -/
def evS (rf : ℕ → Steps ℤ) (rt : ℕ → ℕ → Steps ℤ) (x z : ℕ) : Steps ℤ := do
  let a ← rf x
  let b ← rt x z
  return a + b
/-- `f(x) + a_j(x)`. -/
def evF (rf : ℕ → Steps ℤ) (ra : ℕ → ℕ → Steps ℤ) (x j : ℕ) : Steps ℤ := do
  let a ← rf x
  let b ← ra j x
  return a + b
/-- The weight `w_j`: the value of a best row in the first tree. -/
def weight (rf : ℕ → Steps ℤ) (ra : ℕ → ℕ → Steps ℤ) (F : Duo ℕ) (j : ℕ) : Steps ℤ := do
  let a ← askD id (evF rf ra) true F j
  return a.elim 0 Prod.fst
/-- `w_i + b_i(z)`. -/
def evB (rf : ℕ → Steps ℤ) (ra rb : ℕ → ℕ → Steps ℤ) (F : Duo ℕ) (i z : ℕ) : Steps ℤ := do
  let w ← weight rf ra F i
  let b ← rb i z
  return w + b

variable {rf : ℕ → Steps ℤ} {rt ra rb : ℕ → ℕ → Steps ℤ} {L : Array (ℕ × ℕ)}

theorem evS_ok (hf : RdF C rf τ) (ht : RdT C W rt τ) (hW : W.2 ≤ C.Y) : EvE (shortTab C W) (evS rf rt) (2 * τ) := fun x hx z hz hxz => by
  have h := mem_winRows.1 (show x ∈ winRows C.K W from hx)
  change z < W.2 + 1 at hz; change x ≤ z at hxz
  have a := hf x (by omega); have b := ht x z h.1 hxz (by omega)
  simp only [evS, val_bind, val_pure, cost_bind, cost_pure]
  exact ⟨by rw [a.1, b.1]; rfl, by omega⟩

theorem evF_ok (hf : RdF C rf τ) (ha : RdA C W L ra τ) {S : Finset (ℕ × ℕ)} (hL : Listed S L) (hW : W.2 ≤ C.Y) : EvE (firstTab C W L) (evF rf ra) (2 * τ) :=
  fun x hx j hj hxj => by
  have h := mem_winRows.1 (show x ∈ winRows C.K W from hx)
  change j < L.size at hj
  have h2 := ((firstPiv_spec hL x (lam := L.size) (Nat.lt_two_pow_self).le).1 j hj).1 hxj
  have a := hf x (by omega); have b := ha j hj x h.1 h2
  simp only [evF, val_bind, val_pure, cost_bind, cost_pure]
  exact ⟨by rw [a.1, b.1]; rfl, by omega⟩

/-- **The weight, computed from the first tree.** -/
theorem weight_spec (hC : IsView C) (hW : W.2 ≤ C.Y) {R1 : Finset ℕ} {F : Duo ℕ} (hL : Listed (layer C.P0 W D q) L) (h : IsDuo (firstTab C W L) R1 lam F)
    (hf : RdF C rf τ) (ha : RdA C W L ra τ) (hl : 1 ≤ lam) {j : ℕ} (hj : j < L.size) :
    (weight rf ra F j).val = wt C.P C.K C.f W L[j]! ∧ (weight rf ra F j).cost ≤ 9 * (lam + 2 * τ) := by
  obtain ⟨a1, a2⟩ := askD_spec h (firstTab_ok hC hW hL) (evF_ok hf ha hL hW) hl hj true
  refine ⟨?_, by simp only [weight, cost_bind, cost_pure, add_zero]; exact a2⟩
  simp only [weight, val_bind, val_pure]
  change IsAns _ _ _ (askD id (evF rf ra) true F j).val at a1
  generalize (askD id (evF rf ra) true F j).val = r at *
  rcases r with _ | ⟨v, x⟩
  · obtain ⟨x, hx⟩ := legRows_nonempty hC (hL.mem hj)
    have hx' := mem_legRows.1 hx
    exact absurd (((firstPiv_spec hL x (lam := L.size) (Nat.lt_two_pow_self).le).1 j hj).2 hx'.2.2.2) (a1 x (mem_winRows.2 ⟨hx'.1, hx'.2.1, hx'.2.2.1⟩))
  · have b := (firstTab_best hL hj).1 a1.1
    rw [wt_eq b]; exact a1.2.1

theorem evB_ok (hC : IsView C) (hW : W.2 ≤ C.Y) {R1 : Finset ℕ} {F : Duo ℕ} (hL : Listed (layer C.P0 W D q) L) (h : IsDuo (firstTab C W L) R1 lam F)
    (hf : RdF C rf τ) (ha : RdA C W L ra τ) (hb : RdB C W L rb τ) (hl : 1 ≤ lam) : EvOk (secondTab C W D q) L (evB rf ra rb F) (9 * lam + 19 * τ) :=
  fun i hi z hz hiz => by
  change z < W.2 + 1 at hz; change L[i]!.2 ≤ z at hiz
  have a := weight_spec hC hW hL h hf ha hl hi; have b := hb i hi z hiz (by omega)
  simp only [evB, val_bind, val_pure, cost_bind, cost_pure]
  exact ⟨by rw [a.1, b.1]; rfl, by omega⟩

/-! ## The answer of a short window -/

/-- "A short window returns its best value at `z` and its least and greatest best row." -/
def askShort (Q : ℕ) (rf : ℕ → Steps ℤ) (rt : ℕ → ℕ → Steps ℤ) (S : Duo ℕ) (z : ℕ) : Steps (Option (Ans Q)) := do
  let a ← askD id (evS rf rt) true S z
  let b ← askD id (evS rf rt) false S z
  return a.bind fun x => b.map fun y => ⟨x.1, x.2, y.2, none⟩

/-- `b` says the same as `a`; the best pivots may be different ones. -/
def Same (a b : Ans Q) : Prop := b.val = a.val ∧ b.lo = a.lo ∧ b.hi = a.hi ∧ (b.piv = none ↔ a.piv = none)

theorem askShort_spec (hC : IsView C) (hWm : W ∈ windows C.M C.Y C.P0 C.S) {K0 : Finset ℕ} {S : Duo ℕ} (h : IsShort C K0 W lam S) (hf : RdF C rf τ)
    (ht : RdT C W rt τ) (hl : 1 ≤ lam) {z : ℕ} (h1 : W.1 ≤ z) (h2 : z ≤ W.2) :
    (∀ a ∈ (askShort Q rf rt S z).val, Answer C z a) ∧
    (∀ lo hi, IsLeast {x | BestIn ((winRows C.K W).filter (· ≤ z)) (fun x => (C.f x : ℤ) + T C.M C.P x z) x} lo →
      IsGreatest {x | BestIn ((winRows C.K W).filter (· ≤ z)) (fun x => (C.f x : ℤ) + T C.M C.P x z) x} hi →
      ∃ b ∈ (askShort Q rf rt S z).val, Same ⟨(C.f lo : ℤ) + T C.M C.P lo z, lo, hi, none⟩ b) ∧
    (askShort Q rf rt S z).cost ≤ 18 * (lam + 2 * τ) := by
  have hW := (windows_basic hC.P0 hC.hS hC.hY hWm).2.1
  have ok := shortTab_ok hC hW
  obtain ⟨a1, a2⟩ := askD_spec h ok (evS_ok hf ht hW) hl (show z < (shortTab C W).N from Nat.lt_succ_of_le h2) true
  obtain ⟨b1, b2⟩ := askD_spec h ok (evS_ok hf ht hW) hl (show z < (shortTab C W).N from Nat.lt_succ_of_le h2) false
  change IsAns _ _ _ (askD id (evS rf rt) true S z).val at a1
  change IsAns _ _ _ (askD id (evS rf rt) false S z).val at b1
  change (askD id (evS rf rt) true S z).cost ≤ _ at a2
  change (askD id (evS rf rt) false S z).cost ≤ _ at b2
  unfold askShort
  simp only [val_bind, val_pure, cost_bind, cost_pure]
  generalize askD id (evS rf rt) true S z = r1 at *
  generalize askD id (evS rf rt) false S z = r2 at *
  obtain ⟨r1, n1⟩ := r1; obtain ⟨r2, n2⟩ := r2
  dsimp only at a1 a2 b1 b2 ⊢
  refine and_assoc.1 ⟨?_, by omega⟩
  rcases r1 with _ | ⟨v, x⟩
  · refine ⟨by simp, fun lo hi hlo _ => ?_⟩
    have := mem_filter.1 hlo.1.1; exact absurd this.2 (a1 lo this.1)
  · rcases r2 with _ | ⟨w, y⟩
    · have := mem_filter.1 a1.1.1; exact absurd this.2 (b1 x this.1)
    · obtain ⟨c1, c2, c3⟩ := a1; obtain ⟨d1, d2, d3⟩ := b1
      have least : IsLeast {x | BestIn ((winRows C.K W).filter (· ≤ z)) (fun x => (C.f x : ℤ) + T C.M C.P x z) x} x := ⟨c1, fun u hu => c3 u hu⟩
      have great : IsGreatest {x | BestIn ((winRows C.K W).filter (· ≤ z)) (fun x => (C.f x : ℤ) + T C.M C.P x z) x} y := ⟨d1, fun u hu => d3 u hu⟩
      change v = (C.f x : ℤ) + T C.M C.P x z at c2
      subst c2
      constructor
      · intro a ha
        simp only [Option.bind_some, Option.map_some, Option.mem_some_iff] at ha; subst ha
        exact .short W x y hWm h1 h2 least great
      · intro lo hi hlo hhi
        have e1 := least.unique hlo; have e2 := great.unique hhi
        subst e1; subst e2
        exact ⟨_, by simp, rfl, rfl, rfl, Iff.rfl⟩

/-! ## The answer of a layer -/

/-- "The second tree gives the least and the greatest best pivot at `z`. The first tree gives the least best row for the first of them, and the greatest best row
for the second." The least best pivot is also the best pivot that is returned. -/
def askLay (rf : ℕ → Steps ℤ) (ra rb : ℕ → ℕ → Steps ℤ) (D : ℕ) (W : ℕ × ℕ) (q : Fin Q) (L : Lay) (z : ℕ) : Steps (Option (Ans Q)) := do
  let a ← askT (evB rf ra rb L.first) true L.second z
  let b ← askT (evB rf ra rb L.first) false L.second z
  match a, b with
  | some p, some p' => do
    let x ← askD id (evF rf ra) true L.first p.2
    let y ← askD id (evF rf ra) false L.first p'.2
    return x.bind fun x => y.map fun y => ⟨p.1, x.2, y.2, some (D, W, q, L.second.R[p.2]!)⟩
  | _, _ => return none

/-- The first tree has a best row for every pivot. -/
theorem first_some (hC : IsView C) {S : Array (ℕ × ℕ)} (hL : Listed (layer C.P0 W D q) S) {st : Bool} {j : ℕ} (hj : j < S.size) {r : Option (ℤ × ℕ)}
    (h : IsAns (firstTab C W S) st j r) : ∃ v x, r = some (v, x) ∧ BestIn (legRows C.K W S[j]!) (fstVal C.P C.f S[j]!) x ∧
      ∀ y, BestIn (legRows C.K W S[j]!) (fstVal C.P C.f S[j]!) y → if st then x ≤ y else y ≤ x := by
  rcases r with _ | ⟨v, x⟩
  · obtain ⟨x, hx⟩ := legRows_nonempty hC (hL.mem hj)
    have hx' := mem_legRows.1 hx
    exact absurd (((firstPiv_spec hL x (lam := S.size) (Nat.lt_two_pow_self).le).1 j hj).2 hx'.2.2.2) (h x (mem_winRows.2 ⟨hx'.1, hx'.2.1, hx'.2.2.1⟩))
  · exact ⟨v, x, rfl, (firstTab_best hL hj).1 h.1, fun y hy => h.2.2 y ((firstTab_best hL hj).2 hy)⟩

/-- **The answer of a layer** (§"Probe"), from the stored trees: it is one of the answers `Answer.layer`, it is the only one up to the choice of the best pivot,
and it takes `O(λ+τ)` steps. -/
theorem askLay_spec (hC : IsView C) (hD : IsScale C.S C.M D) (hD2 : 2 * C.S ≤ D) (hWm : W ∈ windows C.M C.Y C.P0 D) {q : Fin Q} {K0 : Finset ℕ} {L : Lay}
    (h : IsLay C K0 W D (C.χ q) lam L) (hf : RdF C rf τ) (ha : RdA C W L.second.R ra τ) (hb : RdB C W L.second.R rb τ) (hl : 1 ≤ lam) {z : ℕ} (h1 : W.1 ≤ z)
    (h2 : z ≤ W.2) :
    (∀ a ∈ (askLay rf ra rb D W q L z).val, Answer C z a) ∧
    (∀ a, Answer C z a → (∃ pb, a.piv = some (D, W, q, pb)) → ∃ b ∈ (askLay rf ra rb D W q L z).val, Same a b) ∧
    (askLay rf ra rb D W q L z).cost ≤ 100 * (lam + 2 * τ) := by
  have hW := (windows_basic hC.P0 (hD.pos hC.hS).1 hC.hY hWm).2.1
  have hL := h.listed
  have okB := secondTab_ok (W := W) (D := D) (q := C.χ q) hC hW
  have okF := firstTab_ok hC hW hL
  have eB := evB_ok hC hW hL h.first hf ha hb hl
  have eF := evF_ok hf ha hL hW
  have hz : z < (secondTab C W D (C.χ q)).N := Nat.lt_succ_of_le h2
  obtain ⟨a1, a2, a3⟩ := askT_spec h.second okB eB hl hz true
  obtain ⟨b1, b2, b3⟩ := askT_spec h.second okB eB hl hz false
  unfold askLay
  simp only [val_bind, cost_bind]
  generalize askT (evB rf ra rb L.first) true L.second z = r1 at *
  generalize askT (evB rf ra rb L.first) false L.second z = r2 at *
  obtain ⟨r1, n1⟩ := r1; obtain ⟨r2, n2⟩ := r2
  dsimp only at a1 a2 a3 b1 b2 b3 ⊢
  have empty : (∀ p ∈ layer C.P0 W D (C.χ q), ¬ p.2 ≤ z) → ∀ a, Answer C z a → ¬ ∃ pb, a.piv = some (D, W, q, pb) := by
    rintro h0 a ha ⟨pb, e⟩
    cases ha with
    | row => simp at e
    | short => simp at e
    | layer D' W' q' p p' pb' lo hi _ _ _ _ _ hp =>
      simp only [Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl, -⟩ := e
      have := mem_filter.1 hp.1; exact h0 p this.1 this.2
  rcases r1 with _ | ⟨v, i⟩
  · refine ⟨by simp, fun a ha hp => absurd hp (empty (fun p hp => a1 p hp) a ha), ?_⟩
    simp only [cost_pure]; omega
  rcases r2 with _ | ⟨v', i'⟩
  · refine ⟨by simp, fun a ha hp => absurd hp (empty (fun p hp => b1 p hp) a ha), ?_⟩
    simp only [cost_pure]; omega
  have hi : i < L.second.R.size := a2 (v, i) rfl
  have hi' : i' < L.second.R.size := b2 (v', i') rfl
  obtain ⟨c1, c2, c3⟩ := a1; obtain ⟨d1, d2, d3⟩ := b1
  dsimp only at c1 c2 c3 d1 d2 d3
  change BestIn ((layer C.P0 W D (C.χ q)).filter (·.2 ≤ z)) (sndVal C.M C.P C.K C.f W z) L.second.R[i]! at c1
  change BestIn ((layer C.P0 W D (C.χ q)).filter (·.2 ≤ z)) (sndVal C.M C.P C.K C.f W z) L.second.R[i']! at d1
  obtain ⟨x1, x2⟩ := askD_spec h.first okF eF hl (show i < (firstTab C W L.second.R).N from hi) true
  obtain ⟨y1, y2⟩ := askD_spec h.first okF eF hl (show i' < (firstTab C W L.second.R).N from hi') false
  change IsAns _ _ _ (askD id (evF rf ra) true L.first i).val at x1
  change IsAns _ _ _ (askD id (evF rf ra) false L.first i').val at y1
  change (askD id (evF rf ra) true L.first i).cost ≤ _ at x2
  change (askD id (evF rf ra) false L.first i').cost ≤ _ at y2
  obtain ⟨w, x, ex, x3, x4⟩ := first_some hC hL hi x1
  obtain ⟨w', y, ey, y3, y4⟩ := first_some hC hL hi' y1
  simp only [val_bind, val_pure, cost_bind, cost_pure, ex, ey, Option.bind_some, Option.map_some, Option.mem_some_iff, forall_eq', exists_eq_left']
  have lo : IsLeast {x | BestIn (legRows C.K W L.second.R[i]!) (fstVal C.P C.f L.second.R[i]!) x} x := ⟨x3, fun u hu => x4 u hu⟩
  have hi : IsGreatest {x | BestIn (legRows C.K W L.second.R[i']!) (fstVal C.P C.f L.second.R[i']!) x} y := ⟨y3, fun u hu => y4 u hu⟩
  have c3' : ∀ r, BestIn ((layer C.P0 W D (C.χ q)).filter (·.2 ≤ z)) (sndVal C.M C.P C.K C.f W z) r → L.second.R[i]!.2 ≤ r.2 := fun r hr => c3 r hr
  have d3' : ∀ r, BestIn ((layer C.P0 W D (C.χ q)).filter (·.2 ≤ z)) (sndVal C.M C.P C.K C.f W z) r → r.2 ≤ L.second.R[i']!.2 := fun r hr => d3 r hr
  change v = sndVal C.M C.P C.K C.f W z L.second.R[i]! at c2
  subst c2
  refine ⟨.layer D W q _ _ _ x y hD hD2 hWm h1 h2 c1 c3' d1 d3' c1 lo hi, ?_, by omega⟩
  rintro a ha ⟨pb, e⟩
  cases ha with
  | row => simp at e
  | short => simp at e
  | layer D' W' q' p p' pb' lo2 hi2 _ _ _ _ _ hp hpl hp' hpg _ hlo hhi =>
    simp only [Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl, -⟩ := e
    have inj : ∀ r s, r ∈ layer C.P0 W' D' (C.χ q') → s ∈ layer C.P0 W' D' (C.χ q') → r.2 ≤ s.2 → s.2 ≤ r.2 → r = s := fun r s hr hs h1 h2 =>
      hC.P0.inj_key r (layer_pts hr).1 s (layer_pts hs).1 (le_antisymm h1 h2)
    have e1 : p = L.second.R[i]! := inj _ _ (mem_filter.1 hp.1).1 (mem_filter.1 c1.1).1 (hpl _ c1) (c3' _ hp)
    have e2 : p' = L.second.R[i']! := inj _ _ (mem_filter.1 hp'.1).1 (mem_filter.1 d1.1).1 (d3' _ hp') (hpg _ d1)
    subst e1; subst e2
    exact ⟨rfl, lo.unique hlo, hi.unique hhi, by simp⟩

end RangeLIS.PaperText.Cube
