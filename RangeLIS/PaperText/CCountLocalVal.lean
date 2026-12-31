import RangeLIS.PaperText.CCountLocal

/-! # Counts, 3: `localA` returns the interval of `Local`, and the number of its probes in terms of `S`, `M`, `Q` -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText

variable {Q : ℕ} {C : View Q} {c : ℕ × ℕ}

theorem mem_bandsOf (h : IsPair C c) {b : (ℕ × ℕ) × ℕ × ℕ} : b ∈ bandsOf (C.add c) C c.2 ↔
    (b.1 ∈ windows C.M C.Y C.P0 C.S ∧ b.1.1 < c.2 ∧ c.2 ≤ b.1.2) ∧ IsBand C.M (insert c C.P) C.P b.1 c.2 b.2.1 b.2.2 := by
  classical
  simp only [bandsOf, mem_filter, mem_product, mem_range]
  refine ⟨fun ⟨⟨a, _⟩, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨⟨a, ?_⟩, b⟩⟩
  have h1 := (windows_basic h.dn.P0 h.dn.hS h.dn.hY a.1).2.1
  have h2 := b.le; have h3 := b.hi
  change _ < C.Y + 1 ∧ _ < C.Y + 1; omega

/-- The binary search in a band finds the column that the text describes. -/
theorem mem_bandA (h : IsPair C c) {b : (ℕ × ℕ) × ℕ × ℕ} (hb : b ∈ bandsOf (C.add c) C c.2) (z : ℕ) : z ∈ (bandA (C.add c) C c.2 b).val ↔
    IsLeast {z | b.2.1 ≤ z ∧ z ≤ b.2.2 ∧ sInf (gain C.M (insert c C.P) C.P b.1.1 c.2 b.2.1 : Set ℕ) ≤ (probe (C.add c) z).lo} z := by
  obtain ⟨⟨a1, a2, a3⟩, hb⟩ := (mem_bandsOf h).1 hb
  have h1 := (windows_basic h.dn.P0 h.dn.hS h.dn.hY a1).2.1
  have h2 := hb.le; have h3 := hb.hi
  unfold bandA
  simp only [Asked.val_bind, Asked.val_pure]
  rw [bsA_val (P := fun z => sInf (gain C.M (insert c C.P) C.P b.1.1 c.2 b.2.1 : Set ℕ) ≤ (probe (C.add c) z).lo) fun y => by
    simp only [look, ask, Asked.val_bind, Asked.val_pure, decide_eq_true_eq]; exact Iff.rfl]
  obtain ⟨s1, s2, s3, s4⟩ := bs_spec (fun z => sInf (gain C.M (insert c C.P) C.P b.1.1 c.2 b.2.1 : Set ℕ) ≤ (probe (C.add c) z).lo) (lgY C.Y) b.2.1 (b.2.2 + 1)
    (by omega) (lgY_enough _ (by omega)) fun x y hx hxy hy e => by
      rw [h.upLo (by omega)] at e ⊢; exact e.trans ((lem_rows h.uP h.uK h.dn.f).2 x y hxy (by omega)).1
  change z ∈ (if bs (fun z => sInf (gain C.M (insert c C.P) C.P b.1.1 c.2 b.2.1 : Set ℕ) ≤ (probe (C.add c) z).lo) (lgY C.Y) b.2.1 (b.2.2 + 1) ≤ b.2.2 then
    ({bs (fun z => sInf (gain C.M (insert c C.P) C.P b.1.1 c.2 b.2.1 : Set ℕ) ≤ (probe (C.add c) z).lo) (lgY C.Y) b.2.1 (b.2.2 + 1)} : Finset ℕ) else ∅) ↔ _
  generalize bs (fun z => sInf (gain C.M (insert c C.P) C.P b.1.1 c.2 b.2.1 : Set ℕ) ≤ (probe (C.add c) z).lo) (lgY C.Y) b.2.1 (b.2.2 + 1) = r at *
  split_ifs with h4
  · rw [mem_singleton]
    have hr : IsLeast {z | b.2.1 ≤ z ∧ z ≤ b.2.2 ∧ sInf (gain C.M (insert c C.P) C.P b.1.1 c.2 b.2.1 : Set ℕ) ≤ (probe (C.add c) z).lo} r :=
      ⟨⟨s1, h4, s4 (by omega)⟩, fun y hy => by by_contra h5; exact s3 y hy.1 (not_le.1 h5) hy.2.2⟩
    exact ⟨fun e => by rw [e]; exact hr, fun e => e.unique hr⟩
  · refine ⟨fun h5 => by simp at h5, fun h5 => absurd h5.1.2.2 (s3 z h5.1.1 (by have := h5.1.2.1; omega))⟩

/-- **`localA` is `Local`**: the counted procedure returns the same interval. -/
theorem localA_val (h : IsPair C c) : (localA (C.add c) C c.2).val = localI (C.add c) C c.2 := by
  classical
  have b := (eachA_spec (bandA (C.add c) C c.2) (fun a => (bandA_n _ _ _ a).1) (fun a => (bandA_n _ _ _ a).2) (bandsOf (C.add c) C c.2).toList).1
  let T := fun z => (do
    let t ← testA (C.add c) C z
    pure (if t then {z} else ∅) : Asked (Finset ℕ))
  have hT : ∀ z y, z ∈ (T y).val ↔ z = y ∧ (probe C y).val < (probe (C.add c) y).val := fun z y => by
    change z ∈ (if (testA (C.add c) C y).val = true then {y} else ∅) ↔ _
    have := (testA_spec (C.add c) C y).1
    split_ifs with h1
    · simp [this.1 h1]
    · simp [mt this.2 h1]
  have g := (eachA_spec T (k := 2) (d := 1) (fun a => le_rfl)
    (fun a => by change #(if (testA (C.add c) C a).val = true then {a} else ∅) ≤ 1; split_ifs <;> simp)
    ((eachA (bandA (C.add c) C c.2) (bandsOf (C.add c) C c.2).toList).val ∪ (walkA (C.add c) C c.2 (cap C) c.2).val).toList).1
  have key : ∀ z, z ∈ (eachA T ((eachA (bandA (C.add c) C c.2) (bandsOf (C.add c) C c.2).toList).val ∪ (walkA (C.add c) C c.2 (cap C) c.2).val).toList).val ↔
      (IsBandTest (C.add c) C c.2 z ∨ z ∈ walk (C.add c) C c.2 (cap C) c.2) ∧ (probe C z).val < (probe (C.add c) z).val := fun z => by
    rw [g]
    simp only [hT, mem_toList, mem_union, (walkA_spec (C.add c) C c.2 (cap C) c.2).1, b]
    constructor
    · rintro ⟨y, h1, rfl, h2⟩
      refine ⟨h1.imp (fun ⟨x, h3, h4⟩ => ?_) id, h2⟩
      obtain ⟨⟨a1, a2, a3⟩, hb⟩ := (mem_bandsOf h).1 h3
      exact ⟨x.1, a1, a2, a3, x.2.1, x.2.2, hb, (mem_bandA h h3 z).1 h4⟩
    · rintro ⟨h1, h2⟩
      refine ⟨z, h1.imp (fun ⟨W, a1, a2, a3, s0, s1, hb, h4⟩ => ?_) id, rfl, h2⟩
      have h3 : (W, s0, s1) ∈ bandsOf (C.add c) C c.2 := (mem_bandsOf h).2 ⟨⟨a1, a2, a3⟩, hb⟩
      exact ⟨_, h3, (mem_bandA h h3 z).2 h4⟩
  have key' := funext fun z => propext (key z)
  have fin : ∀ (p : ℕ → Prop) (hp : p = fun z => (IsBandTest (C.add c) C c.2 z ∨ z ∈ walk (C.add c) C c.2 (cap C) c.2) ∧ (probe C z).val < (probe (C.add c) z).val),
      (if hx : ∃ z, p z then (do
        let lo ← bsA (testA (C.add c) C) (lgY C.Y) 0 hx.choose
        let hi ← bsA (fun z => do
          let t ← testA (C.add c) C z
          pure (!t)) (lgY C.Y) (hx.choose + 1) (C.Y + 1)
        pure (some (lo, hi - 1)) : Asked (Option (ℕ × ℕ))) else pure none).val = localI (C.add c) C c.2 := by
    rintro p rfl
    unfold localI
    split_ifs with h1
    · simp only [Asked.val_bind, Asked.val_pure]
      rw [bsA_val (P := fun z => (probe C z).val < (probe (C.add c) z).val) fun y => (testA_spec _ _ y).1,
        bsA_val (P := fun z => ¬ (probe C z).val < (probe (C.add c) z).val) fun y => by
          have := (testA_spec (C.add c) C y).1
          simp only [Asked.val_bind, Asked.val_pure, Bool.not_eq_true', ← this, Bool.not_eq_true]]
    · rfl
  exact fin _ key'

/-- A band is known by its window and its first column. So there are at most `2 (1602 S + 1)` bands. -/
theorem card_bandsOf (h : IsPair C c) (h1 : #(C.P \ C.P0) ≤ C.S) (h2 : #(insert c C.P \ C.P0) ≤ C.S) :
    #(bandsOf (C.add c) C c.2) ≤ 2 * (1602 * C.S + 1) := by
  classical
  have h3 := (local_count h h1 h2 0).1
  rw [← card_sigma] at h3
  refine le_trans (card_le_card_of_injOn (fun b => (⟨b.1, b.2.1⟩ : (_ : ℕ × ℕ) × ℕ)) (fun b hb => ?_) fun b hb b' hb' e => ?_) h3
  · obtain ⟨⟨a1, a2, a3⟩, hb⟩ := (mem_bandsOf h).1 hb
    have h4 := hb.le.trans hb.hi
    exact mem_coe.2 (mem_sigma.2 ⟨mem_filter.2 ⟨a1, a2, a3⟩, mem_filter.2 ⟨mem_Icc.2 ⟨hb.lo, h4⟩, _, hb⟩⟩)
  · have hb := ((mem_bandsOf h).1 hb).2; have hb' := ((mem_bandsOf h).1 hb').2
    obtain ⟨W, s0, s1⟩ := b; obtain ⟨W', s0', s1'⟩ := b'
    simp only [Sigma.mk.injEq, heq_eq_eq] at e
    obtain ⟨rfl, rfl⟩ := e
    have : s1 = s1' := by
      dsimp only at hb hb'
      rcases lt_trichotomy s1 s1' with h4 | h4 | h4
      · have := hb'.same (s1+1) (by have := hb.le; omega) h4
        rcases hb.right with h5 | h5
        · have := hb'.hi; omega
        · exact absurd this h5
      · exact h4
      · have := hb.same (s1'+1) (by have := hb'.le; omega) h4
        rcases hb'.right with h5 | h5
        · have := hb.hi; omega
        · exact absurd this h5
    rw [this]

/-- **The number of probes of `Local`**, as a number in `S`, `M`, `Q` and `lg = ⌊log₂(Y+1)⌋+1`: "So the search takes `Õ(S+M/S)` time." -/
theorem localA_count (h : IsPair C c) (h1 : #(C.P \ C.P0) ≤ C.S) (h2 : #(insert c C.P \ C.P0) ≤ C.S) :
    ((localA (C.add c) C c.2).n : ℝ) ≤ (3204 * C.S + 2) * (lgY C.Y + 2) + (4 * C.M * Q / C.S + C.M / (400 * C.S) + 2) * (lgY C.Y + 7) + 4 * lgY C.Y := by
  have a := localA_n (C.add c) C rfl c.2
  have b := card_bandsOf h h1 h2
  have d := (local_count h h1 h2 (cap C)).2
  have a' : ((localA (C.add c) C c.2).n : ℝ) ≤ #(bandsOf (C.add c) C c.2) * (lgY C.Y + 2) + walkLen (C.add c) C c.2 (cap C) c.2 * (lgY C.Y + 7) + 4 * lgY C.Y := by
    exact_mod_cast a
  have b' : (#(bandsOf (C.add c) C c.2) : ℝ) ≤ 3204 * C.S + 2 := by exact_mod_cast b.trans (by omega)
  have l0 : (0 : ℝ) ≤ lgY C.Y := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_right b' (show 0 ≤ (lgY C.Y : ℝ) + 2 by linarith)
  have := mul_le_mul_of_nonneg_right d (show 0 ≤ (lgY C.Y : ℝ) + 7 by linarith)
  linarith

end RangeLIS.PaperText.Cube
