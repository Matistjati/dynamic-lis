import RangeLIS.PaperText.CTimeLocBody

/-! # Time, 17: `Local` changes the copy (§"Changing the copy")

"At most two windows of each scale contain `k*`." The program goes through all windows of the copy and makes new arrays (the old version stays: "both versions are available
after a change"); this costs one step for each of the `O(M/S)` windows of a scale. `locCopy_spec`: **afterwards the whole copy is right for the new point set**, and the steps are `O((Q+1) log M (B + M/S + S) λ²(λ+τ))`: "a local event changes the copy in `Õ(S+M/S)` time". `Kept` says in addition that the new copy keeps
the bands of (F1) and the intervals `H_p` of (F2) for the search. -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText Steps

variable {Q τ b1 lam B : ℕ} {b2 : ℕ → ℕ → ℕ} {C : View Q} {Sc : Scores C.S C.M C.Y τ b1 b2} {K0 : Finset ℕ} {ag ag1 ag2 : ℕ} {D : ℕ} {P' : Finset (ℕ × ℕ)} {c : ℕ × ℕ}

/-- The bands and the intervals `H_p` that a window with `k*` keeps for the search. -/
def KeptB (C : View Q) (P' : Finset (ℕ × ℕ)) (k b1 : ℕ) (W : ℕ × ℕ) {σ1 σ2 : Type} : Body Q σ1 σ2 → Prop
  | .short _ _ bs => F1b C.M (C.P ∪ P') (C.P ∩ P') W k bs ∧ bs.length ≤ b1
  | .long l => ∀ e ∈ l, F2b C.M C.P P' W e.2.1.second.R e.2.2.2

/-- One window. -/
def locCell {σ1 σ2 : Type} (rt : σ1 → ℕ → ℕ → Steps ℤ) (ra rb : σ2 → ℕ → ℕ → Steps ℤ) (tg1 : σ1 → ℕ × ℕ → Steps (σ1 × List ℕ × List (ℕ × ℕ × ℕ)))
    (tg2 : σ2 → ℕ × ℕ → Steps (σ2 × List (ℕ × ℕ) × Array (ℕ × ℕ))) (rf : ℕ → Steps ℤ) (c : ℕ × ℕ) (w : Win Q σ1 σ2) : Steps (Win Q σ1 σ2) := do
  tick
  if w.W.1 < c.2 ∧ c.2 ≤ w.W.2 then locBody rt ra rb tg1 tg2 rf c w else return w

theorem locBody_spec (h : LocOk C K0 P' c) (hD : IsScale C.S C.M D) {w : Win Q Sc.σ1 Sc.σ2} (hW : w.W ∈ windows C.M C.Y C.P0 D) (hk : w.W.1 < c.2 ∧ c.2 ≤ w.W.2)
    (h1 : IsBody C Sc ag K0 lam D w.W w.B) {rf : ℕ → Steps ℤ} (hrf : RdF C rf τ) (hag : ag < C.S) (hl : 1 ≤ lam) (hlam : C.Y + 1 ≤ 2 ^ lam) (hB1 : b1 ≤ B)
    (hB : ∀ r, 2 * C.S ≤ D → r * D ≤ C.M → b2 D r ≤ B) :
    (locBody Sc.rt Sc.ra Sc.rb Sc.tg1 Sc.tg2 rf c w).val.D = w.D ∧ (locBody Sc.rt Sc.ra Sc.rb Sc.tg1 Sc.tg2 rf c w).val.W = w.W ∧
    IsBody (C.pts P') Sc (ag+1) K0 lam D w.W (locBody Sc.rt Sc.ra Sc.rb Sc.tg1 Sc.tg2 rf c w).val.B ∧
    KeptB C P' c.2 b1 w.W (locBody Sc.rt Sc.ra Sc.rb Sc.tg1 Sc.tg2 rf c w).val.B ∧
    (locBody Sc.rt Sc.ra Sc.rb Sc.tg1 Sc.tg2 rf c w).cost ≤ 1202 * ((Q + 1) * ((B + C.M / C.S + C.S + 2) * (lam ^ 2 * (lam + 2 * τ)))) := by
  obtain ⟨D', W, Bd⟩ := w
  dsimp only at hW hk h1 ⊢
  have p := (pow_facts (τ := τ) hl).1
  rcases Bd with ⟨t, s, bs⟩ | l
  · obtain ⟨rfl, h2, h3⟩ := h1
    obtain ⟨a1, a2, a3, a4, a5⟩ := locShort_all (Sc := Sc) h hW hk h2 h3 hrf hl hlam
    simp only [locBody, val_bind, val_pure, cost_bind, cost_pure, add_zero, true_and]
    refine ⟨⟨rfl, a1, a2⟩, ⟨a3, a4⟩, a5.trans ?_⟩
    have e : (b1 + C.S + 2) * (lam ^ 2 * (lam + 2 * τ)) ≤ (Q + 1) * ((B + C.M / C.S + C.S + 2) * (lam ^ 2 * (lam + 2 * τ))) :=
      (Nat.mul_le_mul_right _ (by generalize C.M / C.S = g; omega)).trans (Nat.le_mul_of_pos_left _ (by omega))
    omega
  · obtain ⟨h2, h3, h4⟩ := h1
    have hlen : l.length = Q := by have := congrArg List.length h3; simpa using this
    have lay := fun e (he : e ∈ l) => locLay_all (Sc := Sc) h hD h2 hW hk (h4 e he).1 (h4 e he).2 hag hrf hl hlam (hB · h2)
    dsimp only at lay
    simp only [locBody, val_bind, val_pure, cost_bind, cost_pure, add_zero, val_traverseL, true_and]
    refine ⟨⟨h2, ?_, fun e he => ?_⟩, fun e he => ?_, ?_⟩
    · rw [List.map_map]; exact h3
    · obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
      exact ⟨(lay e' he').1, (lay e' he').2.1⟩
    · obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
      exact (lay e' he').2.2.1
    · refine (cost_traverseL_le _ l (1201 * ((B + C.M / C.S + C.S + 2) * (lam ^ 2 * (lam + 2 * τ)))) fun e he => by
        simp only [cost_bind, cost_pure, add_zero]; exact (lay e he).2.2.2).trans ?_
      rw [hlen]
      have p2 : 1 * 1 ≤ (B + C.M / C.S + C.S + 2) * (lam ^ 2 * (lam + 2 * τ)) := Nat.mul_le_mul (by generalize C.M / C.S = g; omega) p
      generalize (B + C.M / C.S + C.S + 2) * (lam ^ 2 * (lam + 2 * τ)) = X at *
      have e1 : (1201 * X + 1) * Q = 1201 * (Q * X) + Q * 1 := by ring
      have e2 : 1202 * ((Q + 1) * X) = 1202 * (Q * X) + 1202 * X := by ring
      have e3 := Nat.mul_le_mul_left Q p2
      omega

/-- The windows of a scale in the new copy: they are right, and those with `k*` keep the results of (F1) and (F2). -/
structure IsRow' (C : View Q) (Sc : Scores C.S C.M C.Y τ b1 b2) (ag : ℕ) (K0 : Finset ℕ) (lam : ℕ) (P' : Finset (ℕ × ℕ)) (k D : ℕ) (a : Array (Win Q Sc.σ1 Sc.σ2)) : Prop where
  row : IsRow (C.pts P') Sc (ag+1) K0 lam D a
  kept : ∀ i < a.size, a[i]!.W.1 < k → k ≤ a[i]!.W.2 → KeptB C P' k b1 a[i]!.W a[i]!.B

/-- A scale has at most `1 + M/S` windows. -/
theorem IsRow.size_le (hC : IsView C) (hD : IsScale C.S C.M D) {a : Array (Win Q Sc.σ1 Sc.σ2)} (h : IsRow C Sc ag K0 lam D a) :
    a.size ≤ 1 + C.M / C.S ∧ ∀ k, #((range a.size).filter fun i => a[i]!.W.1 < k ∧ k ≤ a[i]!.W.2) ≤ 2 := by
  classical
  have lw := lem_windows hC.hS hC.hY hC.P0 hD
  have inj : ∀ i ∈ range a.size, ∀ j ∈ range a.size, a[i]!.W = a[j]!.W → i = j := fun i hi j hj e => by
    rw [mem_range] at hi hj
    rcases lt_trichotomy i j with c | c | c
    · have := h.arr.hi i j c hj; rw [e] at this; omega
    · exact c
    · have := h.arr.hi j i c hi; rw [e] at this; omega
  constructor
  · have h1 : a.size ≤ #(windows C.M C.Y C.P0 D) := by
      rw [← card_range a.size]
      exact card_le_card_of_injOn (fun i => a[i]!.W) (fun i hi => mem_coe.2 ((h.set _).2 ⟨i, mem_range.1 (mem_coe.1 hi), rfl⟩)) fun i hi j hj e => inj i hi j hj e
    have h2 := lw.2.1.1
    have h3 : C.M / (400 * D) ≤ C.M / C.S := Nat.div_le_div_left (by have := (hD.pos hC.hS).2.1; omega) hC.hS
    omega
  · intro k
    refine (card_le_card_of_injOn (fun i => a[i]!.W) (fun i hi => ?_) fun i hi j hj e => inj i (mem_filter.1 hi).1 j (mem_filter.1 hj).1 e).trans (lw.2.1.2.1 k)
    have := mem_filter.1 (mem_coe.1 hi)
    exact mem_coe.2 (mem_filter.2 ⟨(h.set _).2 ⟨i, mem_range.1 this.1, rfl⟩, this.2⟩)

theorem locRow_spec (h : LocOk C K0 P' c) (hD : IsScale C.S C.M D) {a : Array (Win Q Sc.σ1 Sc.σ2)} (h1 : IsRow C Sc ag K0 lam D a) {rf : ℕ → Steps ℤ} (hrf : RdF C rf τ) (hag : ag < C.S)
    (hl : 1 ≤ lam) (hlam : C.Y + 1 ≤ 2 ^ lam) (hB1 : b1 ≤ B) (hB : ∀ r, 2 * C.S ≤ D → r * D ≤ C.M → b2 D r ≤ B) :
    IsRow' C Sc ag K0 lam P' c.2 D (mapArr (locCell Sc.rt Sc.ra Sc.rb Sc.tg1 Sc.tg2 rf c) a).val ∧
    (mapArr (locCell Sc.rt Sc.ra Sc.rb Sc.tg1 Sc.tg2 rf c) a).cost ≤ 2409 * ((Q + 1) * ((B + C.M / C.S + C.S + 2) * (lam ^ 2 * (lam + 2 * τ)))) := by
  classical
  have hC := h.old
  obtain ⟨m1, m2, m3⟩ := mapArr_spec (g := locCell Sc.rt Sc.ra Sc.rb Sc.tg1 Sc.tg2 rf c) (a := a)
  generalize mapArr (locCell Sc.rt Sc.ra Sc.rb Sc.tg1 Sc.tg2 rf c) a = r at *
  have mem : ∀ i < a.size, a[i]!.W ∈ windows C.M C.Y C.P0 D := fun i hi => (h1.set _).2 ⟨i, hi, rfl⟩
  have hit := fun i (hi : i < a.size) hk => locBody_spec (Sc := Sc) h hD (mem i hi) hk (h1.body i hi).2 hrf hag hl hlam hB1 hB
  have cell : ∀ i < a.size, (locCell Sc.rt Sc.ra Sc.rb Sc.tg1 Sc.tg2 rf c a[i]!).val =
      if a[i]!.W.1 < c.2 ∧ c.2 ≤ a[i]!.W.2 then (locBody Sc.rt Sc.ra Sc.rb Sc.tg1 Sc.tg2 rf c a[i]!).val else a[i]! := fun i _ => by
    simp only [locCell, val_bind, val_ite, val_pure]
  have eW : ∀ i < a.size, r.val[i]!.W = a[i]!.W := fun i hi => by rw [m2 i hi, cell i hi]; split_ifs with hk; exacts [(hit i hi hk).2.1, rfl]
  refine ⟨⟨⟨h1.arr.congr m1 eW, by rw [m1]; exact h1.size, fun W => (h1.set W).trans ?_, fun i hi => ?_⟩, fun i hi k1 k2 => ?_⟩, ?_⟩
  · rw [m1]; constructor <;> rintro ⟨i, hi, e⟩ <;> exact ⟨i, hi, by rw [← e, eW i hi]⟩
  · rw [m1] at hi
    rw [eW i hi, m2 i hi, cell i hi]
    split_ifs with hk
    · exact ⟨(hit i hi hk).1.trans (h1.body i hi).1, (hit i hi hk).2.2.1⟩
    · exact ⟨(h1.body i hi).1, body_not hC h.tog (windows_basic hC.P0 (hD.pos hC.hS).1 hC.hY (mem i hi)).2.1 hk (h1.body i hi).2⟩
  · rw [m1] at hi
    rw [eW i hi] at k1 k2 ⊢
    rw [m2 i hi, cell i hi, ite_eq_left ⟨k1, k2⟩]; exact (hit i hi ⟨k1, k2⟩).2.2.2.1
  · obtain ⟨s1, s2⟩ := h1.size_le hC hD
    set Z := (Q + 1) * ((B + C.M / C.S + C.S + 2) * (lam ^ 2 * (lam + 2 * τ))) with hZ
    have cc : ∀ i ∈ range a.size, (locCell Sc.rt Sc.ra Sc.rb Sc.tg1 Sc.tg2 rf c a[i]!).cost =
        1 + if a[i]!.W.1 < c.2 ∧ c.2 ≤ a[i]!.W.2 then (locBody Sc.rt Sc.ra Sc.rb Sc.tg1 Sc.tg2 rf c a[i]!).cost else 0 := fun i _ => by
      simp only [locCell, cost_bind, cost_tick, cost_ite, cost_pure]
    rw [m3, sum_congr rfl cc, sum_add_distrib]
    have f := sum_few (s := range a.size) (p := fun i => a[i]!.W.1 < c.2 ∧ c.2 ≤ a[i]!.W.2) (b := 1202 * Z)
      (g := fun i => if a[i]!.W.1 < c.2 ∧ c.2 ≤ a[i]!.W.2 then (locBody Sc.rt Sc.ra Sc.rb Sc.tg1 Sc.tg2 rf c a[i]!).cost else 0) (s2 c.2)
      (fun i hi hk => by rw [ite_eq_left hk]; exact (hit i (mem_range.1 hi) hk).2.2.2.2) fun i _ hk => ite_eq_right hk
    have p := (pow_facts (τ := τ) hl).1
    have z1 : B + C.M / C.S + C.S + 2 ≤ Z := (Nat.le_mul_of_pos_right _ (by omega : 0 < lam ^ 2 * (lam + 2 * τ))).trans (Nat.le_mul_of_pos_left _ (by omega))
    have hS := hC.hS
    simp only [sum_const, card_range, smul_eq_mul, mul_one]
    clear_value Z
    generalize C.M / C.S = g at *
    omega

/-- **`Local` changes all trees of the copy.** -/
def locCopy {σ1 σ2 : Type} (rt : σ1 → ℕ → ℕ → Steps ℤ) (ra rb : σ2 → ℕ → ℕ → Steps ℤ) (tg1 : σ1 → ℕ × ℕ → Steps (σ1 × List ℕ × List (ℕ × ℕ × ℕ)))
    (tg2 : σ2 → ℕ × ℕ → Steps (σ2 × List (ℕ × ℕ) × Array (ℕ × ℕ))) (rf : ℕ → Steps ℤ) (c : ℕ × ℕ) (G : List (Array (Win Q σ1 σ2))) :
    Steps (List (Array (Win Q σ1 σ2))) := traverseL (mapArr (locCell rt ra rb tg1 tg2 rf c)) G

/-- **§"Changing the copy"**: the invariant holds again for the new point set; "a local event changes the copy in `Õ(S+M/S)` time". -/
theorem locCopy_spec (h : LocOk C K0 P' c) {G : List (Array (Win Q Sc.σ1 Sc.σ2))} (hG : IsCopy C Sc ag K0 lam G) {rf : ℕ → Steps ℤ} (hrf : RdF C rf τ) (hag : ag < C.S)
    (hl : 1 ≤ lam) (hlam : C.Y + 1 ≤ 2 ^ lam) (hB1 : b1 ≤ B) (hB : ∀ D r, IsScale C.S C.M D → 2 * C.S ≤ D → r * D ≤ C.M → b2 D r ≤ B) :
    IsCopy (C.pts P') Sc (ag+1) K0 lam (locCopy Sc.rt Sc.ra Sc.rb Sc.tg1 Sc.tg2 rf c G).val ∧
    (∀ a ∈ (locCopy Sc.rt Sc.ra Sc.rb Sc.tg1 Sc.tg2 rf c G).val, ∃ D, IsScale C.S C.M D ∧ IsRow' C Sc ag K0 lam P' c.2 D a) ∧
    (locCopy Sc.rt Sc.ra Sc.rb Sc.tg1 Sc.tg2 rf c G).cost ≤
      2411 * ((Q + 1) * ((B + C.M / C.S + C.S + 2) * (lam ^ 2 * (lam + 2 * τ))) * (Nat.log 2 C.M + 1)) := by
  have row := fun a D (hD : IsScale C.S C.M D) (hr : IsRow C Sc ag K0 lam D a) => locRow_spec (Sc := Sc) h hD hr hrf hag hl hlam hB1 (hB D · hD)
  unfold locCopy; rw [val_traverseL]
  generalize mapArr (locCell Sc.rt Sc.ra Sc.rb Sc.tg1 Sc.tg2 rf c) = F at *
  refine ⟨⟨by rw [List.length_map]; exact hG.len, fun a ha => ?_, fun D hD => ?_⟩, fun a ha => ?_, ?_⟩
  · obtain ⟨a, haG, rfl⟩ := List.mem_map.1 ha
    obtain ⟨D, hD, hr⟩ := hG.sound a haG
    exact ⟨D, hD, (row a D hD hr).1.row⟩
  · obtain ⟨a, haG, hr⟩ := hG.full D hD
    exact ⟨_, List.mem_map.2 ⟨a, haG, rfl⟩, (row a D hD hr).1.row⟩
  · obtain ⟨a, haG, rfl⟩ := List.mem_map.1 ha
    obtain ⟨D, hD, hr⟩ := hG.sound a haG
    exact ⟨D, hD, (row a D hD hr).1⟩
  · refine (cost_traverseL_le F G _ fun a ha => by obtain ⟨D, hD, hr⟩ := hG.sound a ha; exact (row a D hD hr).2).trans ?_
    have p := (pow_facts (τ := τ) hl).1
    have hG' := hG.len
    have q1 : 1 * (1 * 1) ≤ (Q + 1) * ((B + C.M / C.S + C.S + 2) * (lam ^ 2 * (lam + 2 * τ))) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by generalize C.M / C.S = g; omega) p)
    generalize (Q + 1) * ((B + C.M / C.S + C.S + 2) * (lam ^ 2 * (lam + 2 * τ))) = X at *
    calc _ ≤ (2410 * X) * (Nat.log 2 C.M + 1) + 1 * 1 := Nat.add_le_add (Nat.mul_le_mul (by omega) hG') (by omega)
      _ ≤ (2410 * X) * (Nat.log 2 C.M + 1) + X * (Nat.log 2 C.M + 1) := Nat.add_le_add_left (Nat.mul_le_mul (by omega) (by omega)) _
      _ = _ := by ring

end RangeLIS.PaperText.Cube
