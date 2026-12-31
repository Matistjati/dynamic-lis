import RangeLIS.PaperText.COnePoint

/-! # The transfer `T(x,z) = ch((0,x),(M,z))` and the profile that leaves a block -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText

variable {M Y : ℕ} {P : Finset (ℕ × ℕ)}

theorem T_eq_len {x z : ℕ} (h : x ≤ z) : T M P x z = len (box P (0, x) (M, z)) := ch_of_le ⟨Nat.zero_le _, h⟩

theorem T_nonneg {x z : ℕ} (h : x ≤ z) : 0 ≤ T M P x z := ch_nonneg ⟨Nat.zero_le _, h⟩

theorem T_self (x : ℕ) : T M P x x = 0 := by
  have := ch_north (P := P) (u := (0, x)) (v := (M, x)) le_rfl (Nat.zero_le _); simpa [T] using this

/-- `lem:transfer`(a), first half: `T(x,z) - T(x+1,z)` is `0` or `1`. -/
theorem T_start (hP : IsPts M Y P) {x z : ℕ} (h : x < z) : T M P (x+1) z ≤ T M P x z ∧ T M P x z ≤ T M P (x+1) z + 1 := by
  classical
  rw [T_eq_len h.le, T_eq_len (x := x+1) h]
  constructor
  · exact_mod_cast len_mono fun c hc => by
      have := mem_box.1 hc; exact mem_box.2 ⟨this.1, ⟨this.2.1.1, by have := this.2.1.2; dsimp at *; omega⟩, this.2.2⟩
  · by_cases hk : ∃ c ∈ P, c.2 = x + 1
    · obtain ⟨c, hc, he⟩ := hk
      have h1 : box P (0, x) (M, z) ⊆ insert c (box P (0, x+1) (M, z)) := fun d hd => by
        have h2 := mem_box.1 hd
        by_cases e : d = c
        · rw [e]; exact mem_insert_self _ _
        · have h3 : d.2 ≠ x + 1 := fun h' => e (hP.inj_key d h2.1 c hc (h'.trans he.symm))
          exact mem_insert_of_mem (mem_box.2 ⟨h2.1, ⟨h2.2.1.1, by have := h2.2.1.2; dsimp at *; omega⟩, h2.2.2⟩)
      exact_mod_cast (len_mono h1).trans (len_insert_le _ _)
    · push Not at hk
      have h1 : box P (0, x) (M, z) ⊆ box P (0, x+1) (M, z) := fun d hd => by
        have h2 := mem_box.1 hd
        exact mem_box.2 ⟨h2.1, ⟨h2.2.1.1, by have := h2.2.1.2; have := hk d h2.1; dsimp at *; omega⟩, h2.2.2⟩
      have := len_mono h1; push_cast; omega

/-- "No point has the key `x+1`, so `T(x+1,z) = T(x,z)`." -/
theorem T_no_key {x z : ℕ} (h : x < z) (hk : ∀ c ∈ P, c.2 ≠ x + 1) : T M P (x+1) z = T M P x z := by
  rw [T_eq_len h.le, T_eq_len (x := x+1) h]
  congr 2; ext d; rw [mem_box, mem_box]
  constructor
  · rintro ⟨a, ⟨b, c⟩, e⟩; exact ⟨a, ⟨b, by dsimp at *; omega⟩, e⟩
  · rintro ⟨a, ⟨b, c⟩, e⟩; have := hk d a; exact ⟨a, ⟨b, by dsimp at *; omega⟩, e⟩

/-- `lem:transfer`(a), second half: `T(x,z) - T(x,z-1)` is `0` or `1`. -/
theorem T_end (hP : IsPts M Y P) {x z : ℕ} (h : x ≤ z) : T M P x z ≤ T M P x (z+1) ∧ T M P x (z+1) ≤ T M P x z + 1 := by
  classical
  rw [T_eq_len h, T_eq_len (z := z+1) (h.trans (Nat.le_succ z))]
  constructor
  · exact_mod_cast len_mono fun c hc => by
      have := mem_box.1 hc; exact mem_box.2 ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.trans (Nat.le_succ z)⟩
  · by_cases hk : ∃ c ∈ P, c.2 = z + 1
    · obtain ⟨c, hc, he⟩ := hk
      have h1 : box P (0, x) (M, z+1) ⊆ insert c (box P (0, x) (M, z)) := fun d hd => by
        have h2 := mem_box.1 hd
        by_cases e : d = c
        · rw [e]; exact mem_insert_self _ _
        · have h3 : d.2 ≠ z + 1 := fun h' => e (hP.inj_key d h2.1 c hc (h'.trans he.symm))
          exact mem_insert_of_mem (mem_box.2 ⟨h2.1, h2.2.1, h2.2.2.1, by have := h2.2.2.2; dsimp at *; omega⟩)
      exact_mod_cast (len_mono h1).trans (len_insert_le _ _)
    · push Not at hk
      have h1 : box P (0, x) (M, z+1) ⊆ box P (0, x) (M, z) := fun d hd => by
        have h2 := mem_box.1 hd
        exact mem_box.2 ⟨h2.1, h2.2.1, h2.2.2.1, by have := h2.2.2.2; have := hk d h2.1; dsimp at *; omega⟩
      have := len_mono h1; push_cast; omega

/-- `T` grows with the end and falls with the start. -/
theorem T_mono {x x' z z' : ℕ} (hx : x' ≤ x) (hxz : x ≤ z) (hz : z ≤ z') : T M P x z ≤ T M P x' z' := by
  rw [T_eq_len hxz, T_eq_len (by omega)]
  exact_mod_cast len_mono fun c hc => by
    have h := mem_box.1 hc
    exact mem_box.2 ⟨h.1, ⟨h.2.1.1, lt_of_le_of_lt hx h.2.1.2⟩, h.2.2.1, h.2.2.2.trans hz⟩

/-- The Monge property of the transfer, from `lem:cut-monge`. -/
theorem T_monge (hP : IsPts M Y P) {x x' z z' : ℕ} (h1 : x ≤ x') (h2 : x' ≤ z) (h3 : z ≤ z') (h4 : z' ≤ Y) :
    T M P x z' + T M P x' z ≤ T M P x z + T M P x' z' :=
  (lem_cut_monge hP (u := (0, x)) (u' := (0, x')) (v := (M, z)) (v' := (M, z')) ⟨Nat.zero_le _, by dsimp; omega⟩ ⟨Nat.zero_le _, by dsimp; omega⟩
    ⟨le_rfl, by dsimp; omega⟩ ⟨le_rfl, h4⟩ le_rfl h1 le_rfl h3 ⟨Nat.zero_le _, h2⟩ ⟨Nat.zero_le _, by dsimp; omega⟩).2

/-! ## `f̂` -/

variable {f : ℕ → ℕ}

theorem le_fo {x z : ℕ} (h : x ≤ z) : (f x : ℤ) + T M P x z ≤ fo M P f z :=
  Finset.le_sup' (fun x => (f x : ℤ) + T M P x z) (mem_range.2 (Nat.lt_succ_of_le h))

theorem exists_fo (z : ℕ) : ∃ x ≤ z, (f x : ℤ) + T M P x z = fo M P f z := by
  obtain ⟨x, hx, h⟩ := Finset.exists_mem_eq_sup' (⟨0, by simp⟩ : (range (z+1)).Nonempty) fun x => (f x : ℤ) + T M P x z
  exact ⟨x, Nat.lt_succ_iff.1 (mem_range.1 hx), h.symm⟩

theorem fo_le {z : ℕ} {n : ℤ} (h : ∀ x ≤ z, (f x : ℤ) + T M P x z ≤ n) : fo M P f z ≤ n := by
  obtain ⟨x, hx, he⟩ := exists_fo (M := M) (P := P) (f := f) z; exact he ▸ h x hx

theorem fo_congr {P' : Finset (ℕ × ℕ)} {f' : ℕ → ℕ} {z : ℕ} (h : ∀ x ≤ z, (f x : ℤ) + T M P x z = (f' x : ℤ) + T M P' x z) :
    fo M P f z = fo M P' f' z :=
  le_antisymm (fo_le fun x hx => (h x hx).trans_le (le_fo hx)) (fo_le fun x hx => (h x hx).symm.trans_le (le_fo hx))

theorem IsProf.mono {f : ℕ → ℕ} (hf : IsProf Y f) {x x' : ℕ} (h : x ≤ x') (h' : x' ≤ Y) : f x ≤ f x' := by
  induction x', h using Nat.le_induction with
  | base => exact le_rfl
  | succ y _ ih => exact (ih (by omega)).trans (hf.2 y (by omega)).1

end RangeLIS.PaperText.Cube
