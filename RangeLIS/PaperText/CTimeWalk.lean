import RangeLIS.PaperText.CTimeRound

/-! # Time, 21: the walk on the stored copy (`lem:walk`)

`walkT` follows the rounds, with a cap on their number. If the cap is at least `r + g + 1` (`cap C`), then the tests of the bands and of the walk find an element of `J`
(`walkT_finds`, as `walk_finds`), and the walk takes at most the cap times the steps of one round. -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText Steps

variable {Q κr : ℕ} {C : View Q} {c : ℕ × ℕ}

/-- The walk from `q` with at most `n` rounds: the list of the columns to test. -/
def walkT (rd : ℕ → Steps (Option (List ℕ × ℕ))) (Y : ℕ) : ℕ → ℕ → Steps (List ℕ)
  | 0, _ => do tick; return []
  | n+1, q => do
    tick
    if Y < q then return []
    else do
      let r ← rd q
      match r with
      | none => return []
      | some (ts, q') => do
        let l ← walkT rd Y n q'
        appendL ts l

/-- What a round has to do; `roundT_spec` proves it for the stored copy. -/
def RoundOk (C : View Q) (c : ℕ × ℕ) (κr : ℕ) (rd : ℕ → Steps (Option (List ℕ × ℕ))) : Prop := ∀ q ≤ C.Y, c.2 ≤ q →
  ((c.2 ≤ lam C.M C.P C.K C.f q ∧ (rd q).val = none) ∨
  (∃ (v : Piv Q) (q' : ℕ) (ts : List ℕ), v ∈ allPiv C.S C.M C.Y C.P0 C.χ ∧ q ≤ v.2.1.2 ∧ v.2.2.2.2 ≤ q ∧ sndVal C.M C.P C.K C.f v.2.1 q v.2.2.2 = fo C.M C.P C.f q ∧
    q ≤ q' ∧ (∀ y, q' < y → y ≤ v.2.1.2 → sndVal C.M C.P C.K C.f v.2.1 y v.2.2.2 ≠ fo C.M C.P C.f y) ∧
    (rd q).val = some (ts, q' + 1) ∧ ts.length ≤ 3 ∧ (∀ t ∈ ts, t ≤ C.Y) ∧ ∀ z, q ≤ z → z ≤ q' → InJ C c z → ∃ t ∈ ts, InJ C c t) ∨
  (∃ W ∈ windows C.M C.Y C.P0 C.S, W.1 ≤ lam C.M C.P C.K C.f q ∧ q ≤ W.2 ∧ (rd q).val = some ([], W.2 + 1))) ∧ (rd q).cost ≤ κr

/-- "The cap on the number of rounds keeps this bound": the steps, the number of the columns, and that all of them are at most `Y`. -/
theorem walkT_cost {rd : ℕ → Steps (Option (List ℕ × ℕ))} (h : RoundOk C c κr rd) : ∀ n q, c.2 ≤ q →
    (walkT rd C.Y n q).cost ≤ n * (κr + 5) + 1 ∧ (walkT rd C.Y n q).val.length ≤ 3 * n ∧ ∀ t ∈ (walkT rd C.Y n q).val, t ≤ C.Y := by
  intro n; induction n with
  | zero => intro q _; simp [walkT]
  | succ n ih =>
    intro q hk
    simp only [walkT, val_bind, cost_bind, cost_tick, val_ite, cost_ite]
    rw [add_mul, one_mul]
    by_cases hq : C.Y < q
    · simp only [ite_eq_left hq, val_pure, cost_pure]; exact ⟨by omega, by simp, by simp⟩
    simp only [ite_eq_right hq]
    obtain ⟨h1, h2⟩ := h q (not_lt.1 hq) hk
    generalize rd q = r at *
    rcases h1 with ⟨-, e⟩ | ⟨v, q', ts, -, -, -, -, h3, -, e, h4, h5, -⟩ | ⟨W, -, -, h3, e⟩ <;> rw [e]
    · simp only [val_pure, cost_pure]; exact ⟨by omega, by simp, by simp⟩
    · obtain ⟨i1, i2, i3⟩ := ih (q' + 1) (by omega)
      simp only [val_bind, cost_bind, val_appendL, cost_appendL, List.length_append, List.mem_append]
      exact ⟨by omega, by omega, fun t ht => ht.elim (h5 t) (i3 t)⟩
    · obtain ⟨i1, i2, i3⟩ := ih (W.2 + 1) (by omega)
      simp only [val_bind, cost_bind, val_appendL, cost_appendL, List.nil_append, List.length_nil]
      exact ⟨by omega, by omega, i3⟩

/-- **`lem:walk`, on the stored copy**: with at least `left C q` rounds allowed, a test in a band or in the walk finds an element of `J`. -/
theorem walkT_finds (h : IsPair C c) {rd : ℕ → Steps (Option (List ℕ × ℕ))} (hr : RoundOk C c κr rd) {z : ℕ} (hz : z ≤ C.Y) (hJ : InJ C c z) : ∀ n q, left C q ≤ n → c.2 ≤ q → q ≤ z →
    ∃ t, (IsBandTest (C.add c) C c.2 t ∨ t ∈ (walkT rd C.Y n q).val) ∧ InJ C c t := by
  classical
  have hcz := hJ.ge
  have hj := lem_J (M := C.M) h.uK h.dn.f hz hcz
  have hup := (hj.1.1 hJ _ (lam_spec (M := C.M) h.uK h.dn.f hz).1).1
  have hlam := (hj.2 hJ).2
  intro n; induction n with
  | zero => intro q hl; exfalso; unfold left at hl; omega
  | succ n ih =>
    intro q hl hk hqz
    have hqY : ¬ C.Y < q := by omega
    have hm := ((lem_rows h.dn.P h.dn.K h.dn.f).2 q z hqz hz).1
    have mono : ∀ q', q ≤ q' →
        ((allPiv C.S C.M C.Y C.P0 C.χ).filter fun v => ∃ y, q' ≤ y ∧ y ≤ v.2.1.2 ∧ v.2.2.2.2 ≤ y ∧ sndVal C.M C.P C.K C.f v.2.1 y v.2.2.2 = fo C.M C.P C.f y) ⊆
        ((allPiv C.S C.M C.Y C.P0 C.χ).filter fun v => ∃ y, q ≤ y ∧ y ≤ v.2.1.2 ∧ v.2.2.2.2 ≤ y ∧ sndVal C.M C.P C.K C.f v.2.1 y v.2.2.2 = fo C.M C.P C.f y) ∧
        ((windows C.M C.Y C.P0 C.S).filter fun W => q' ≤ W.2) ⊆ ((windows C.M C.Y C.P0 C.S).filter fun W => q ≤ W.2) := fun q' hqq =>
      ⟨monotone_filter_right _ fun v _ ⟨y, a, b⟩ => ⟨y, hqq.trans a, b⟩, monotone_filter_right _ fun W _ a => hqq.trans a⟩
    -- the next round
    have next : ∀ ts q', (rd q).val = some (ts, q') → left C q' < left C q → q ≤ q' → q' ≤ z →
        ∃ t, (IsBandTest (C.add c) C c.2 t ∨ t ∈ (walkT rd C.Y (n+1) q).val) ∧ InJ C c t := fun ts q' e h0 h1 h2 => by
      obtain ⟨s, h3, h4⟩ := ih q' (by omega) (hk.trans h1) h2
      refine ⟨s, h3.imp id fun h5 => ?_, h4⟩
      simp only [walkT, val_bind, ite_eq_right hqY, e, val_appendL]; exact List.mem_append_right _ h5
    rcases (hr q (by omega) hk).1 with ⟨h1, -⟩ | ⟨v, q', ts, hv, h2, h3, h4, w1, w4, e, -, -, w5⟩ | ⟨W, hW, h1, h2, e⟩
    · omega
    · by_cases hzq : z ≤ q'
      · obtain ⟨t, h5, h6⟩ := w5 z hqz hzq hJ
        refine ⟨t, Or.inr ?_, h6⟩
        simp only [walkT, val_bind, ite_eq_right hqY, e, val_appendL]; exact List.mem_append_left _ h5
      · refine next _ _ e ?_ (by omega) (by omega)
        have m := mono (q' + 1) (by omega)
        have lt := card_lt_card ((ssubset_iff_of_subset m.1).2 ⟨v, mem_filter.2 ⟨hv, q, le_rfl, h2, h3, h4⟩, fun hc => by
          obtain ⟨-, y, a1, a2, a3, a4⟩ := mem_filter.1 hc; exact w4 y (by omega) a2 a4⟩)
        have le := card_le_card m.2
        unfold left; omega
    · by_cases hzq : z ≤ W.2
      · obtain ⟨s, h5, -, h6⟩ := lem_bands h hW ⟨z, hzq, hJ, h1.trans (hm.trans hlam)⟩
        exact ⟨s, Or.inl ⟨W, hW, h5⟩, h6⟩
      · refine next _ _ e ?_ (by omega) (by omega)
        have m := mono (W.2 + 1) (by omega)
        have lt := card_lt_card ((ssubset_iff_of_subset m.2).2 ⟨W, mem_filter.2 ⟨hW, h2⟩, fun hc => by have := (mem_filter.1 hc).2; omega⟩)
        have le := card_le_card m.1
        unfold left; omega

end RangeLIS.PaperText.Cube
