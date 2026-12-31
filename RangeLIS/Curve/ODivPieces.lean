import RangeLIS.Curve.OEntry

/-!
# O2: lists of pieces, and (18) for a difference of dividers

**Paper:** `lem:divider`.

* `minusT_spec`, `turnRuns_spec`: subtract two lists; turn a list from heights to labels.
* `divider_units`: "the resulting difference of `q`'s has magnitude at most `k` and internal variation at most `2k` regardless of its previous age": it is a sum of `k` signed unit intervals, one for each event in the box.
* `inputRects_spec`: "Formula (18) is linear in the difference on this domain, so use it on these intervals".
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Low

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat)
open RangeLIS.BelowHalf.Store (Splits)
open RangeLIS.PaperText.Below

/-! ### Two lists -/

theorem minusT_spec {f f' : ℤ → ℤ} {h : ℤ} : ∀ (n : ℕ) (L L' : List Piece) (l : ℤ), L.length + L'.length ≤ n → Splits f h l L → Splits f' h l L' →
    Splits (fun x => f x - f' x) h l (minusT L L').val ∧ (minusT L L').val.length ≤ L.length + L'.length ∧ (minusT L L').cost ≤ L.length + L'.length + 1
  | _, [], L', l, _, H, _ => by
    rw [minusT]
    · exact ⟨H, Nat.zero_le _, by simp⟩
    · intro p L q L' h; exact absurd h (by simp)
  | _, p :: L, [], l, _, H, H' => by
    have := H.1.1; have := H.1.2.1; have := H.1.2.2
    simp only [Splits] at H'; omega
  | 0, p :: L, p' :: L', l, hn, _, _ => by simp at hn
  | n + 1, p :: L, p' :: L', l, hn, ⟨⟨a1, a2, a3⟩, a4, a5⟩, ⟨⟨b1, b2, b3⟩, b4, b5⟩ => by
    simp only [List.length_cons] at hn
    rw [minusT]
    by_cases c1 : p.2.1 < p'.2.1
    · obtain ⟨r1, r2, r3⟩ := minusT_spec n L ((p.2.1 + 1, p'.2.1, p'.2.2) :: L') (p.2.1 + 1) (by simp only [List.length_cons]; omega) a5 ⟨⟨rfl, by simp only; omega, b3⟩, fun i i1 i2 => b4 i (by omega) i2, b5⟩
      simp only [val_bind, cost_bind, cost_tick, ite_eq_left c1, val_pure, cost_pure, List.length_cons] at r2 r3 ⊢
      exact ⟨⟨⟨a1, a2, a3⟩, fun i i1 i2 => by simp only at i2 ⊢; rw [a4 i i1 i2, b4 i i1 (by omega)], r1⟩, by omega, by omega⟩
    · by_cases c2 : p'.2.1 < p.2.1
      · obtain ⟨r1, r2, r3⟩ := minusT_spec n ((p'.2.1 + 1, p.2.1, p.2.2) :: L) L' (p'.2.1 + 1) (by simp only [List.length_cons]; omega) ⟨⟨rfl, by simp only; omega, a3⟩, fun i i1 i2 => a4 i (by omega) i2, a5⟩ b5
        simp only [val_bind, cost_bind, cost_tick, ite_eq_right c1, ite_eq_left c2, val_pure, cost_pure, List.length_cons] at r2 r3 ⊢
        exact ⟨⟨⟨a1, by simp only; omega, b3⟩, fun i i1 i2 => by simp only at i2 ⊢; rw [a4 i i1 (by omega), b4 i i1 i2], r1⟩, by omega, by omega⟩
      · have e : p'.2.1 = p.2.1 := by omega
        rw [e] at b5
        obtain ⟨r1, r2, r3⟩ := minusT_spec n L L' (p.2.1 + 1) (by omega) a5 b5
        simp only [val_bind, cost_bind, cost_tick, ite_eq_right c1, ite_eq_right c2, val_pure, cost_pure, List.length_cons] at r2 r3 ⊢
        exact ⟨⟨⟨a1, a2, a3⟩, fun i i1 i2 => by simp only at i2 ⊢; rw [a4 i i1 i2, b4 i i1 (by omega)], r1⟩, by omega, by omega⟩

/-- The piece at the turned place. -/
def turnPiece (μ : ℤ) (p : Piece) : Piece := (μ - p.2.1, μ - p.1, p.2.2)

theorem turnRunsT_eq (μ : ℤ) : ∀ (P A : List Piece), (turnRunsT μ P A).val = (P.map (turnPiece μ)).reverse ++ A ∧ (turnRunsT μ P A).cost = P.length + 1
  | [], A => ⟨rfl, rfl⟩
  | p :: P, A => by
    obtain ⟨h1, h2⟩ := turnRunsT_eq μ P ((μ - p.2.1, μ - p.1, p.2.2) :: A)
    constructor
    · show (turnRunsT μ P ((μ - p.2.1, μ - p.1, p.2.2) :: A)).val = _
      rw [h1]; simp [turnPiece]
    · show 1 + (turnRunsT μ P ((μ - p.2.1, μ - p.1, p.2.2) :: A)).cost = _
      rw [h2, List.length_cons]; ring

theorem splits_turn {f : ℤ → ℤ} {μ h : ℤ} : ∀ (P : List Piece) (l : ℤ), l ≤ h + 1 → Splits f h l P → Splits (fun x => f (μ - x)) (μ - l) (μ - h) (P.map (turnPiece μ)).reverse
  | [], l, _, H => by simp only [Splits, List.map_nil, List.reverse_nil] at H ⊢; omega
  | p :: P, l, _, ⟨⟨a1, a2, a3⟩, a4, a5⟩ => by
    have ih := splits_turn (μ := μ) P (p.2.1 + 1) (by omega) a5
    rw [List.map_cons, List.reverse_cons]
    refine splits_append (m := μ - (p.2.1 + 1)) (by omega) (by omega) ih ?_
    have e : turnPiece μ p = (μ - (p.2.1 + 1) + 1, μ - l, p.2.2) := by unfold turnPiece; rw [a1]; ext <;> simp only; omega
    rw [e]
    exact splits_one (by omega) fun i i1 i2 => a4 _ (by omega) (by omega)

/-- **All runs, turned.** -/
theorem turnRuns_spec {f : ℤ → ℤ} {μ l h : ℤ} {P : List Piece} (hl : l ≤ h) (H : Runs f l h P) : Runs (fun x => f (μ - x)) (μ - h) (μ - l) (turnRunsT μ P []).val ∧ (turnRunsT μ P []).val.length = P.length ∧ (turnRunsT μ P []).cost = P.length + 1 := by
  obtain ⟨e1, e2⟩ := turnRunsT_eq μ P []
  rw [List.append_nil] at e1
  rw [e1]
  refine ⟨⟨splits_turn P l (by omega) H.1, ?_⟩, by simp, e2⟩
  rw [List.isChain_reverse, List.isChain_map]
  exact H.2.imp fun a b h => h.symm

/-! ### The events and the divider -/

theorem total_le (x : ℤ) : ∀ ws : List (Bool × ℤ × ℤ), |total ws x| ≤ ws.length
  | [] => by simp [total]
  | w :: ws => by
    have ih := total_le x ws
    rw [total_cons, List.length_cons]
    have : |(if w.2.1 ≤ x ∧ x ≤ w.2.2 then BelowHalf.Dual.sign w.1 else 0 : ℤ)| ≤ 1 := by
      split_ifs
      · cases w.1 <;> simp [BelowHalf.Dual.sign]
      · simp
    push_cast
    exact (abs_add_le _ _).trans (by omega)

variable {P : Finset PaperText.Below.Pt} {x₀ x₁ a μ b : ℤ}

theorem divider_event (hP : OneEach P) {e : Ev} (he : e.Ok P) : ∃ ws : List (Bool × ℤ × ℤ), ws.length ≤ 1 ∧ ∀ x, a ≤ x → divider (e.app P) x₀ x₁ μ x - divider P x₀ x₁ μ x = total ws x := by
  obtain ⟨c, i⟩ := e
  cases i
  · rcases divider_erase (x₀ := x₀) (x₁ := x₁) (μ := μ) hP c a with h | ⟨l, r, -, h⟩
    · exact ⟨[], Nat.zero_le _, fun x hx => by have := h x hx; simp only [Ev.app, total] at *; simp; omega⟩
    · refine ⟨[(false, l, r)], le_rfl, fun x hx => ?_⟩
      have := h x hx
      simp only [total, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, BelowHalf.Dual.sign, Ev.app] at *
      split_ifs at * <;> simp_all <;> omega
  · have hP' : OneEach (insert c P) := by simpa [Ev.Ok] using he.2
    have e' : (insert c P).erase c = P := Finset.erase_insert (by simpa [Ev.Ok] using he.1)
    rcases divider_erase (x₀ := x₀) (x₁ := x₁) (μ := μ) hP' c a with h | ⟨l, r, -, h⟩
    · rw [e'] at h
      exact ⟨[], Nat.zero_le _, fun x hx => by have := h x hx; simp only [Ev.app, total] at *; simp; omega⟩
    · rw [e'] at h
      refine ⟨[(true, l, r)], le_rfl, fun x hx => ?_⟩
      have := h x hx
      simp only [total, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, BelowHalf.Dual.sign, Ev.app] at *
      split_ifs at * <;> simp_all <;> omega

theorem divider_far (hμ : μ ≤ b) {e : Ev} (he : ¬ Ev.InBox x₀ x₁ a b e) (P : Finset PaperText.Below.Pt) {x : ℤ} (hx : a ≤ x) : divider (e.app P) x₀ x₁ μ x = divider P x₀ x₁ μ x := by
  unfold divider tr
  rcases le_total x μ with c | c
  · rw [min_eq_left c, ch_app_far fun z => he ⟨z.1.1, z.2.1, lt_of_le_of_lt hx z.1.2, z.2.2.trans hμ⟩]
  · rw [min_eq_right c]
    have t : ∀ Q : Finset PaperText.Below.Pt, ch Q (x₀, μ) (x₁, μ) = 0 := fun Q => ch_zero fun z => lt_irrefl _ z.2
    rw [t, t]

/-- **One signed unit interval for each event in the box.** -/
theorem divider_units (hμ : μ ≤ b) : ∀ (es : List Ev) (P : Finset PaperText.Below.Pt), OneEach P → OkRun P es → ∃ ws : List (Bool × ℤ × ℤ), ws.length ≤ es.countP (fun e => decide (Ev.InBox x₀ x₁ a b e)) ∧
    ∀ x, a ≤ x → divider (runEv P es) x₀ x₁ μ x - divider P x₀ x₁ μ x = total ws x
  | [], P, _, _ => ⟨[], Nat.zero_le _, fun x _ => by simp [runEv, total]⟩
  | e :: es, P, hP, ok => by
    obtain ⟨ws, w1, w2⟩ := divider_units hμ es (e.app P) (Ev.one_app hP ok.1) ok.2
    rw [List.countP_cons]
    by_cases c : Ev.InBox x₀ x₁ a b e
    · obtain ⟨vs, v1, v2⟩ := divider_event (x₀ := x₀) (x₁ := x₁) (μ := μ) (a := a) hP ok.1
      refine ⟨vs ++ ws, by rw [List.length_append, ite_eq_left (by simpa using c)]; omega, fun x hx => ?_⟩
      have h1 := w2 x hx
      have h2 := v2 x hx
      have : total (vs ++ ws) x = total vs x + total ws x := by unfold total; rw [List.map_append, List.sum_append]
      rw [this, ← h1, ← h2]
      show divider (runEv (e.app P) es) x₀ x₁ μ x - _ = _
      ring
    · exact ⟨ws, w1.trans (Nat.le_add_right _ _), fun x hx => by rw [← w2 x hx, divider_far hμ c P hx]; rfl⟩

/-! ### (18), linear in the difference -/

theorem inputRects_spec {δ : ℤ → ℤ} (haμ : a ≤ μ) : ∀ (L : List Piece) (l : ℤ), a ≤ l → Splits δ μ l L →
    (∀ x ∈ (inputRects a μ L).val, x.1.r₁ ≤ x.1.r₂ ∧ x.1.c₁ ≤ x.1.c₂) ∧ (inputRects a μ L).val.length ≤ 2 * L.length ∧ (inputRects a μ L).cost = L.length + 1 ∧
      (∀ i x, a ≤ x → i ≤ μ → rectSum (inputRects a μ L).val i x = if i ≤ x ∨ i < l then 0 else if x < l then δ i else δ i - δ x) ∧ ((∀ p ∈ L, p.2.2 = 0) → (inputRects a μ L).val = [])
  | [], l, hl, H => by
    simp only [Splits] at H
    refine ⟨by simp [inputRects], by simp [inputRects], by simp [inputRects], fun i x _ h2 => ?_, fun _ => rfl⟩
    rw [ite_eq_left (Or.inr (by omega))]; rfl
  | p :: L, l, hl, ⟨⟨a1, a2, a3⟩, a4, a5⟩ => by
    obtain ⟨r1, r2, r3, r4, r5⟩ := inputRects_spec haμ L (p.2.1 + 1) (by omega) a5
    set R := (inputRects a μ L).val with hR
    have ev : (inputRects a μ (p :: L)).val = (if p.2.2 = 0 ∨ p.1 ≤ a then (if p.2.2 = 0 ∨ μ ≤ p.2.1 then R else (⟨p.2.1 + 1, μ, p.1, p.2.1⟩, -p.2.2) :: R) else (⟨p.1, p.2.1, a, p.1 - 1⟩, p.2.2) :: (if p.2.2 = 0 ∨ μ ≤ p.2.1 then R else (⟨p.2.1 + 1, μ, p.1, p.2.1⟩, -p.2.2) :: R)) := rfl
    have ec : (inputRects a μ (p :: L)).cost = 1 + ((inputRects a μ L).cost + 0) := rfl
    set R' := (if p.2.2 = 0 ∨ μ ≤ p.2.1 then R else (⟨p.2.1 + 1, μ, p.1, p.2.1⟩, -p.2.2) :: R) with hR'
    have s1 : (∀ x ∈ R', x.1.r₁ ≤ x.1.r₂ ∧ x.1.c₁ ≤ x.1.c₂) ∧ R'.length ≤ R.length + 1 ∧ ∀ i x, i ≤ μ → rectSum R' i x = (if p.2.1 < i ∧ p.1 ≤ x ∧ x ≤ p.2.1 then -p.2.2 else 0) + rectSum R i x := by
      rw [hR']
      split_ifs with c
      · refine ⟨r1, Nat.le_succ _, fun i x h => ?_⟩
        rcases c with c | c
        · simp [c]
        · rw [ite_eq_right (by omega)]; ring
      · push Not at c
        refine ⟨fun x hx => ?_, le_rfl, fun i x h => ?_⟩
        · rcases List.mem_cons.1 hx with rfl | hx
          · exact ⟨by simp only; omega, by simp only; omega⟩
          · exact r1 x hx
        · rw [rectSum_cons]; congr 1
          exact if_congr (by simp only; omega) rfl rfl
    have s2 : (∀ x ∈ (inputRects a μ (p :: L)).val, x.1.r₁ ≤ x.1.r₂ ∧ x.1.c₁ ≤ x.1.c₂) ∧ (inputRects a μ (p :: L)).val.length ≤ R'.length + 1 ∧ ∀ i x, a ≤ x → rectSum (inputRects a μ (p :: L)).val i x = (if (p.1 ≤ i ∧ i ≤ p.2.1) ∧ x < p.1 then p.2.2 else 0) + rectSum R' i x := by
      rw [ev]
      split_ifs with c
      · refine ⟨s1.1, Nat.le_succ _, fun i x h => ?_⟩
        rcases c with c | c
        · simp [c]
        · rw [ite_eq_right (by omega)]; ring
      · push Not at c
        refine ⟨fun x hx => ?_, le_rfl, fun i x h => ?_⟩
        · rcases List.mem_cons.1 hx with rfl | hx
          · exact ⟨by simp only; omega, by simp only; omega⟩
          · exact s1.1 x hx
        · rw [rectSum_cons]; congr 1
          exact if_congr (by simp only; omega) rfl rfl
    refine ⟨s2.1, by have := s2.2.1; have := s1.2.1; rw [List.length_cons]; omega, by rw [ec, r3, List.length_cons]; ring, fun i x h1 h2 => ?_, fun h => ?_⟩
    · rw [s2.2.2 i x h1, s1.2.2 i x h2, r4 i x h1 h2]
      have v1 : l ≤ i → i ≤ p.2.1 → δ i = p.2.2 := a4 i
      have v2 : l ≤ x → x ≤ p.2.1 → δ x = p.2.2 := a4 x
      rcases le_or_gt i x with c | c
      · rw [ite_eq_left (Or.inl c), ite_eq_left (Or.inl c), ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
      · split_ifs <;> omega
    · have h0 := h p List.mem_cons_self
      have h1 := r5 fun q hq => h q (List.mem_cons_of_mem _ hq)
      have e2 : R' = [] := by rw [hR', ite_eq_left (Or.inl h0)]; exact h1
      rw [ev, ite_eq_left (Or.inl h0)]; exact e2

end RangeLIS.Curve.Low
