import RangeLIS.PaperText.CTimeLocCopy

/-! # Time, 23: step 1 of a local event: the new key (§"Changing the copy", "The new row")

"We do not insert `k*-1` into the large tree … At each local event in the window we build the companion again, once with the new row and the old scores …" `keyCopy_spec`: if `k*` is
new, then afterwards the copy is right for the keys `𝒦 + k*` with the old points. So there are two versions with the same rows, one in each state: this one, and the one after step 2
(`locCopy`). "If `k*` is already in `𝒦`, nothing is inserted": then this step is left out. -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText Steps

variable {Q τ b1 lam : ℕ} {b2 : ℕ → ℕ → ℕ} {C : View Q} {Sc : Scores C.S C.M C.Y τ b1 b2} {K0 : Finset ℕ} {ag ag1 ag2 : ℕ} {D k : ℕ}

def keyBody {σ1 σ2 : Type} (rt : σ1 → ℕ → ℕ → Steps ℤ) (ra : σ2 → ℕ → ℕ → Steps ℤ) (rf : ℕ → Steps ℤ) (k : ℕ) (w : Win Q σ1 σ2) : Steps (Win Q σ1 σ2) :=
  match w.B with
  | .short t s bs => do
    let t' ← rowShort rf (rt s) w.W.2 k t
    return ⟨w.D, w.W, .short t' s bs⟩
  | .long l => do
    let l' ← traverseL (fun e => do
      let L ← rowLay rf (ra e.2.2.1) k e.2.1
      return (e.1, L, e.2.2)) l
    return ⟨w.D, w.W, .long l'⟩

def keyCell {σ1 σ2 : Type} (rt : σ1 → ℕ → ℕ → Steps ℤ) (ra : σ2 → ℕ → ℕ → Steps ℤ) (rf : ℕ → Steps ℤ) (k : ℕ) (w : Win Q σ1 σ2) : Steps (Win Q σ1 σ2) := do
  tick
  if w.W.1 < k ∧ k ≤ w.W.2 then keyBody rt ra rf k w else return w

theorem keyBody_spec (hC : IsView C) (hD : IsScale C.S C.M D) {w : Win Q Sc.σ1 Sc.σ2} (hW : w.W ∈ windows C.M C.Y C.P0 D) (hk : w.W.1 < k ∧ k ≤ w.W.2)
    (h1 : IsBody C Sc ag K0 lam D w.W w.B) (hS : #(C.K \ K0) ≤ C.S) {rf : ℕ → Steps ℤ} (hrf : RdF C rf τ) (hl : 1 ≤ lam) (hlam : C.Y + 1 ≤ 2 ^ lam) :
    (keyBody Sc.rt Sc.ra rf k w).val.D = w.D ∧ (keyBody Sc.rt Sc.ra rf k w).val.W = w.W ∧ IsBody (C.key k) Sc ag K0 lam D w.W (keyBody Sc.rt Sc.ra rf k w).val.B ∧
    (keyBody Sc.rt Sc.ra rf k w).cost ≤ 361 * ((Q + 1) * ((C.S + 2) * (lam ^ 2 * (lam + 2 * τ)))) := by
  obtain ⟨D', W, Bd⟩ := w
  dsimp only at hW hk h1 ⊢
  have hWY := (windows_basic hC.P0 (hD.pos hC.hS).1 hC.hY hW).2.1
  have sz := size_rows (K0 := K0) (D := D) hC (lam := lam) hlam hWY
  have p := pow_facts (τ := τ) hl
  have p2 : 1 * 1 ≤ (C.S + 2) * (lam ^ 2 * (lam + 2 * τ)) := Nat.mul_le_mul (by omega) p.1
  rcases Bd with ⟨t, s, bs⟩ | l
  · obtain ⟨rfl, h2, h3⟩ := h1
    have ex := (extra_le rfl rfl h2).trans hS
    obtain ⟨u1, -, u3⟩ := rowShort_spec hC hWY hk h2 hrf (fun x z => Sc.rt_ok h3 x z) hl (sz _).1 (sz C.K).2.1
    simp only [keyBody, val_bind, val_pure, cost_bind, cost_pure, add_zero, true_and]
    refine ⟨⟨rfl, u1, h3⟩, u3.trans ?_⟩
    have e : (t.extra.length + 2) * (lam * (lam + 2 * τ)) ≤ (Q + 1) * ((C.S + 2) * (lam ^ 2 * (lam + 2 * τ))) :=
      (Nat.mul_le_mul (by omega) p.2).trans (Nat.le_mul_of_pos_left _ (by omega))
    omega
  · obtain ⟨h2, h3, h4⟩ := h1
    have hlen : l.length = Q := by have := congrArg List.length h3; simpa using this
    have q1 : lam * (lam + (2 * lam + 3 + 2 * τ)) ≤ 6 * (lam ^ 2 * (lam + 2 * τ)) := by
      calc _ ≤ lam * (6 * (lam + 2 * τ)) := Nat.mul_le_mul_left _ (by omega)
        _ = 6 * (lam * (lam + 2 * τ)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ p.2
    have lay := fun e (he : e ∈ l) => rowLay_spec hC hWY hk (h4 e he).1 hrf (fun j hj x => Sc.ra_ok (h4 e he).2 j hj x) hl (sz _).1 ((sz C.K).2.2 (h4 e he).1)
    simp only [keyBody, val_bind, val_pure, cost_bind, cost_pure, add_zero, val_traverseL, true_and]
    refine ⟨⟨h2, ?_, fun e he => ?_⟩, ?_⟩
    · rw [List.map_map]; exact h3
    · obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
      refine ⟨(lay e' he').1, ?_⟩
      change Sc.is2 C.P W D (rowLay rf (Sc.ra e'.2.2.1) k e'.2.1).val.second.R ag e'.2.2.1
      rw [(lay e' he').2.1]; exact (h4 e' he').2
    · refine (cost_traverseL_le _ l (360 * ((C.S + 2) * (lam ^ 2 * (lam + 2 * τ)))) fun e he => by
        simp only [cost_bind, cost_pure, add_zero]
        have ex := (extra_le rfl rfl (h4 e he).1.first).trans hS
        refine (lay e he).2.2.2.trans ?_
        calc _ ≤ 60 * ((C.S + 2) * (6 * (lam ^ 2 * (lam + 2 * τ)))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) q1)
          _ = _ := by ring).trans ?_
      rw [hlen]
      generalize (C.S + 2) * (lam ^ 2 * (lam + 2 * τ)) = X at *
      have e1 : (360 * X + 1) * Q = 360 * (Q * X) + Q * 1 := by ring
      have e2 : 361 * ((Q + 1) * X) = 361 * (Q * X) + 361 * X := by ring
      have e3 := Nat.mul_le_mul_left Q p2
      omega

/-- "If `k* ∉ (α,β]`", the window keeps its trees. -/
theorem body_key_not (hC : IsView C) {W : ℕ × ℕ} (hW : W.2 ≤ C.Y) (hk : ¬ (W.1 < k ∧ k ≤ W.2)) {B : Body Q Sc.σ1 Sc.σ2} (h : IsBody C Sc ag K0 lam D W B) : IsBody (C.key k) Sc ag K0 lam D W B := by
  rcases B with ⟨t, s, bs⟩ | l
  · exact ⟨h.1, h.2.1.key_not hk, h.2.2⟩
  · exact ⟨h.1, h.2.1, fun e he => ⟨(h.2.2 e he).1.key_not hC hW hk, (h.2.2 e he).2⟩⟩

theorem keyRow_spec (hC : IsView C) (hD : IsScale C.S C.M D) {a : Array (Win Q Sc.σ1 Sc.σ2)} (h1 : IsRow C Sc ag K0 lam D a) (hS : #(C.K \ K0) ≤ C.S) {rf : ℕ → Steps ℤ} (hrf : RdF C rf τ)
    (hl : 1 ≤ lam) (hlam : C.Y + 1 ≤ 2 ^ lam) :
    IsRow (C.key k) Sc ag K0 lam D (mapArr (keyCell Sc.rt Sc.ra rf k) a).val ∧
    (mapArr (keyCell Sc.rt Sc.ra rf k) a).cost ≤ 727 * ((Q + 1) * ((C.M / C.S + C.S + 2) * (lam ^ 2 * (lam + 2 * τ)))) := by
  classical
  obtain ⟨m1, m2, m3⟩ := mapArr_spec (g := keyCell Sc.rt Sc.ra rf k) (a := a)
  generalize mapArr (keyCell Sc.rt Sc.ra rf k) a = r at *
  have mem : ∀ i < a.size, a[i]!.W ∈ windows C.M C.Y C.P0 D := fun i hi => (h1.set _).2 ⟨i, hi, rfl⟩
  have hit := fun i (hi : i < a.size) hk => keyBody_spec (Sc := Sc) (k := k) hC hD (mem i hi) hk (h1.body i hi).2 hS hrf hl hlam
  have cell : ∀ i < a.size, (keyCell Sc.rt Sc.ra rf k a[i]!).val = if a[i]!.W.1 < k ∧ k ≤ a[i]!.W.2 then (keyBody Sc.rt Sc.ra rf k a[i]!).val else a[i]! := fun i _ => by
    simp only [keyCell, val_bind, val_ite, val_pure]
  have eW : ∀ i < a.size, r.val[i]!.W = a[i]!.W := fun i hi => by rw [m2 i hi, cell i hi]; split_ifs with hk; exacts [(hit i hi hk).2.1, rfl]
  refine ⟨⟨h1.arr.congr m1 eW, by rw [m1]; exact h1.size, fun W => (h1.set W).trans ?_, fun i hi => ?_⟩, ?_⟩
  · rw [m1]; constructor <;> rintro ⟨i, hi, e⟩ <;> exact ⟨i, hi, by rw [← e, eW i hi]⟩
  · rw [m1] at hi
    rw [eW i hi, m2 i hi, cell i hi]
    split_ifs with hk
    · exact ⟨(hit i hi hk).1.trans (h1.body i hi).1, (hit i hi hk).2.2.1⟩
    · exact ⟨(h1.body i hi).1, body_key_not hC (windows_basic hC.P0 (hD.pos hC.hS).1 hC.hY (mem i hi)).2.1 hk (h1.body i hi).2⟩
  · obtain ⟨s1, s2⟩ := h1.size_le hC hD
    have p := (pow_facts (τ := τ) hl).1
    set Z := (Q + 1) * ((C.M / C.S + C.S + 2) * (lam ^ 2 * (lam + 2 * τ))) with hZ
    have z0 : (Q + 1) * ((C.S + 2) * (lam ^ 2 * (lam + 2 * τ))) ≤ Z := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by generalize C.M / C.S = g; omega))
    have cc : ∀ i ∈ range a.size, (keyCell Sc.rt Sc.ra rf k a[i]!).cost =
        1 + if a[i]!.W.1 < k ∧ k ≤ a[i]!.W.2 then (keyBody Sc.rt Sc.ra rf k a[i]!).cost else 0 := fun i _ => by simp only [keyCell, cost_bind, cost_tick, cost_ite, cost_pure]
    rw [m3, sum_congr rfl cc, sum_add_distrib]
    have f := sum_few (s := range a.size) (p := fun i => a[i]!.W.1 < k ∧ k ≤ a[i]!.W.2) (b := 361 * Z)
      (g := fun i => if a[i]!.W.1 < k ∧ k ≤ a[i]!.W.2 then (keyBody Sc.rt Sc.ra rf k a[i]!).cost else 0) (s2 k)
      (fun i hi hk => by rw [ite_eq_left hk]; exact (hit i (mem_range.1 hi) hk).2.2.2.trans (Nat.mul_le_mul_left _ z0)) fun i _ hk => ite_eq_right hk
    have z1 : C.M / C.S + C.S + 2 ≤ Z := (Nat.le_mul_of_pos_right _ (by omega : 0 < lam ^ 2 * (lam + 2 * τ))).trans (Nat.le_mul_of_pos_left _ (by omega))
    have hS := hC.hS
    simp only [sum_const, card_range, smul_eq_mul, mul_one]
    clear_value Z
    generalize C.M / C.S = g at *
    omega

/-- Step 1 for all trees of the copy. -/
def keyCopy {σ1 σ2 : Type} (rt : σ1 → ℕ → ℕ → Steps ℤ) (ra : σ2 → ℕ → ℕ → Steps ℤ) (rf : ℕ → Steps ℤ) (k : ℕ) (G : List (Array (Win Q σ1 σ2))) :
    Steps (List (Array (Win Q σ1 σ2))) := traverseL (mapArr (keyCell rt ra rf k)) G

theorem keyCopy_spec (hC : IsView C) {G : List (Array (Win Q Sc.σ1 Sc.σ2))} (hG : IsCopy C Sc ag K0 lam G) (hS : #(C.K \ K0) ≤ C.S) {rf : ℕ → Steps ℤ} (hrf : RdF C rf τ) (hl : 1 ≤ lam)
    (hlam : C.Y + 1 ≤ 2 ^ lam) :
    IsCopy (C.key k) Sc ag K0 lam (keyCopy Sc.rt Sc.ra rf k G).val ∧
    (keyCopy Sc.rt Sc.ra rf k G).cost ≤ 729 * ((Q + 1) * ((C.M / C.S + C.S + 2) * (lam ^ 2 * (lam + 2 * τ))) * (Nat.log 2 C.M + 1)) := by
  have row := fun a D (hD : IsScale C.S C.M D) (hr : IsRow C Sc ag K0 lam D a) => keyRow_spec (Sc := Sc) (k := k) hC hD hr hS hrf hl hlam
  unfold keyCopy; rw [val_traverseL]
  generalize mapArr (keyCell Sc.rt Sc.ra rf k) = F at *
  refine ⟨⟨by rw [List.length_map]; exact hG.len, fun a ha => ?_, fun D hD => ?_⟩, ?_⟩
  · obtain ⟨a, haG, rfl⟩ := List.mem_map.1 ha
    obtain ⟨D, hD, hr⟩ := hG.sound a haG
    exact ⟨D, hD, (row a D hD hr).1⟩
  · obtain ⟨a, haG, hr⟩ := hG.full D hD
    exact ⟨_, List.mem_map.2 ⟨a, haG, rfl⟩, (row a D hD hr).1⟩
  · refine (cost_traverseL_le F G _ fun a ha => by obtain ⟨D, hD, hr⟩ := hG.sound a ha; exact (row a D hD hr).2).trans ?_
    have p := (pow_facts (τ := τ) hl).1
    have hG' := hG.len
    have q1 : 1 * (1 * 1) ≤ (Q + 1) * ((C.M / C.S + C.S + 2) * (lam ^ 2 * (lam + 2 * τ))) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by generalize C.M / C.S = g; omega) p)
    generalize (Q + 1) * ((C.M / C.S + C.S + 2) * (lam ^ 2 * (lam + 2 * τ))) = X at *
    calc _ ≤ (728 * X) * (Nat.log 2 C.M + 1) + 1 * 1 := Nat.add_le_add (Nat.mul_le_mul (by omega) hG') (by omega)
      _ ≤ (728 * X) * (Nat.log 2 C.M + 1) + X * (Nat.log 2 C.M + 1) := Nat.add_le_add_left (Nat.mul_le_mul (by omega) (by omega)) _
      _ = _ := by ring

end RangeLIS.PaperText.Cube
