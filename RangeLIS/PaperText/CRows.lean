import RangeLIS.PaperText.CTransfer

/-! # §"Probes and external events": `lem:rows`, and `lem:interval` for the rows `X(z)` -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText

variable {M Y : ℕ} {P : Finset (ℕ × ℕ)} {K : Finset ℕ} {f : ℕ → ℕ}

theorem mem_rows {x z : ℕ} : x ∈ rows K z ↔ x = z ∨ (x + 1 ∈ K ∧ x < z) := by
  simp only [rows, mem_insert, mem_image, mem_filter]
  refine or_congr_right ⟨?_, fun h => ⟨x + 1, ⟨h.1, by omega, h.2⟩, rfl⟩⟩
  rintro ⟨y, ⟨h1, h2, h3⟩, rfl⟩
  exact ⟨by rwa [Nat.sub_add_cancel h2], by omega⟩

/-- "If `x < z` is not a row, then no point has the key `x+1` … So the next row above `x` is at least as good": above every best start there is a best row. -/
theorem row_above (hK : ∀ c ∈ P, c.2 ∈ K) (hf : IsProf Y f) {x z : ℕ} (hz : z ≤ Y) (hx : x ≤ z)
    (h : (f x : ℤ) + T M P x z = fo M P f z) : ∃ y, x ≤ y ∧ IsBest M P K f z y := by
  induction hn : z - x generalizing x with
  | zero =>
    have : x = z := by omega
    exact ⟨x, le_rfl, mem_rows.2 (Or.inl this), h⟩
  | succ n ih =>
    by_cases hr : x + 1 ∈ K
    · exact ⟨x, le_rfl, mem_rows.2 (Or.inr ⟨hr, by omega⟩), h⟩
    · have h1 := T_no_key (M := M) (P := P) (show x < z by omega) fun c hc e => hr (e ▸ hK c hc)
      have h2 := (hf.2 x (by omega)).1
      have h3 := le_fo (M := M) (P := P) (f := f) (show x + 1 ≤ z by omega)
      obtain ⟨y, hy, hb⟩ := ih (show x + 1 ≤ z by omega) (by rw [h1] at h3 ⊢; push_cast at *; omega) (by omega)
      exact ⟨y, by omega, hb⟩

theorem IsBest.le {x z : ℕ} (h : IsBest M P K f z x) : x ≤ z := by
  rcases mem_rows.1 h.1 with h | h <;> omega

theorem exists_best (hK : ∀ c ∈ P, c.2 ∈ K) (hf : IsProf Y f) {z : ℕ} (hz : z ≤ Y) : ∃ x, IsBest M P K f z x := by
  obtain ⟨x, hx, h⟩ := exists_fo (M := M) (P := P) (f := f) z
  obtain ⟨y, -, hy⟩ := row_above hK hf hz hx h
  exact ⟨y, hy⟩

/-- `λ(z)` is the least best row. -/
theorem lam_spec (hK : ∀ c ∈ P, c.2 ∈ K) (hf : IsProf Y f) {z : ℕ} (hz : z ≤ Y) :
    IsLeast {x | IsBest M P K f z x} (lam M P K f z) :=
  ⟨Nat.sInf_mem (exists_best hK hf hz), fun _ hx => Nat.sInf_le hx⟩

/-- `ρ(z)` is the greatest best row. -/
theorem rho_spec (hK : ∀ c ∈ P, c.2 ∈ K) (hf : IsProf Y f) {z : ℕ} (hz : z ≤ Y) :
    IsGreatest {x | IsBest M P K f z x} (rho M P K f z) := by
  have hb : BddAbove {x | IsBest M P K f z x} := ⟨z, fun x hx => hx.le⟩
  exact ⟨Nat.sSup_mem (exists_best hK hf hz) hb, fun _ hx => le_csSup hb hx⟩

/-- The crossing step in the proof of `lem:rows`: `i'` best at `z`, `i < i'` best at `z' > z`; then `i` is best at `z`, and `i'` is best among all starts
at `z'`. -/
theorem rows_cross (hP : IsPts M Y P) {z z' i i' : ℕ} (hz : z < z') (hz' : z' ≤ Y) (hi' : IsBest M P K f z i')
    (hi : IsBest M P K f z' i) (h : i < i') : IsBest M P K f z i ∧ (f i' : ℤ) + T M P i' z' = fo M P f z' := by
  have h1 := hi'.le
  have h2 := T_monge hP h.le h1 hz.le hz'
  have h3 := le_fo (M := M) (P := P) (f := f) (show i ≤ z by omega)
  have h4 := le_fo (M := M) (P := P) (f := f) (show i' ≤ z' by omega)
  have h5 := hi'.2; have h6 := hi.2
  refine ⟨⟨?_, by omega⟩, by omega⟩
  rcases mem_rows.1 hi.1 with h7 | h7
  · omega
  · exact mem_rows.2 (Or.inr ⟨h7.1, by omega⟩)

end RangeLIS.PaperText.Cube

namespace RangeLIS.PaperText

open RangeLIS.PaperText.Cube

/-- **`lem:rows`** (§"Probes and external events"): "The maximum of `f(x) + T(x,z)` over all `x ∈ [0,z]` is attained in `X(z)`. The functions `λ` and `ρ` do
not decrease." In the text `K` is the set of the keys of all points since the build; here `K` is any set of numbers that contains the keys of the
present points (more general). `λ` and `ρ` are defined with a least and a greatest element that exist (`lam_spec`, `rho_spec`). -/
theorem lem_rows {M Y : ℕ} {P : Finset (ℕ × ℕ)} (hP : IsPts M Y P) {K : Finset ℕ} (hK : ∀ c ∈ P, c.2 ∈ K) {f : ℕ → ℕ} (hf : IsProf Y f) :
    (∀ z ≤ Y, ∃ x ∈ rows K z, (f x : ℤ) + T M P x z = fo M P f z) ∧
    (∀ z z', z ≤ z' → z' ≤ Y → lam M P K f z ≤ lam M P K f z' ∧ rho M P K f z ≤ rho M P K f z') := by
  refine ⟨fun z hz => ?_, fun z z' hz hz' => ?_⟩
  · obtain ⟨x, h⟩ := exists_best (M := M) hK hf hz; exact ⟨x, h.1, h.2⟩
  · rcases hz.eq_or_lt with rfl | hlt
    · exact ⟨le_rfl, le_rfl⟩
    · have a1 := lam_spec (M := M) hK hf (hz.trans hz'); have a2 := lam_spec (M := M) hK hf hz'
      have b1 := rho_spec (M := M) hK hf (hz.trans hz'); have b2 := rho_spec (M := M) hK hf hz'
      constructor <;> by_contra h
      · have := a1.2 (rows_cross hP hlt hz' a1.1 a2.1 (not_le.1 h)).1; omega
      · obtain ⟨y, h1, h2⟩ := row_above hK hf hz' (b1.1.le.trans hz) (rows_cross hP hlt hz' b1.1 b2.1 (not_le.1 h)).2
        have := b2.2 h2; omega

/-- "By `lem:rows`, `lem:interval` holds with `X(z)` as the set of rows at each column `z`, although this set changes with `z`." The weights increase by
`1` on `[x₁,x₂]`, from the profile `f` to the profile `f'`. Then `f̂' - f̂` is `0` or `1`, and it is `1` if and only if all best rows for the new weights
lie in the interval, that is, if `λ' ≥ x₁` and `ρ' ≤ x₂`. -/
theorem interval_rows {M Y : ℕ} {P : Finset (ℕ × ℕ)} {K : Finset ℕ} (hK : ∀ c ∈ P, c.2 ∈ K) {f f' : ℕ → ℕ} (hf : IsProf Y f)
    (hf' : IsProf Y f') {x1 x2 : ℕ} (h : ∀ x ≤ Y, f' x = f x + if x1 ≤ x ∧ x ≤ x2 then 1 else 0) {z : ℕ} (hz : z ≤ Y) :
    (fo M P f' z = fo M P f z ∨ fo M P f' z = fo M P f z + 1) ∧
    (fo M P f' z ≠ fo M P f z ↔ ∀ x, IsBest M P K f' z x → x1 ≤ x ∧ x ≤ x2) ∧
    (fo M P f' z ≠ fo M P f z ↔ x1 ≤ lam M P K f' z ∧ rho M P K f' z ≤ x2) := by
  have h1 : fo M P f z ≤ fo M P f' z := fo_le fun x hx => by
    have := le_fo (M := M) (P := P) (f := f') hx; rw [h x (hx.trans hz)] at this; push_cast at this; split_ifs at this <;> omega
  have h2 : fo M P f' z ≤ fo M P f z + 1 := fo_le fun x hx => by
    have := le_fo (M := M) (P := P) (f := f) hx; rw [h x (hx.trans hz)]; push_cast; split_ifs <;> omega
  have h3 : fo M P f' z ≠ fo M P f z ↔ ∀ x, IsBest M P K f' z x → x1 ≤ x ∧ x ≤ x2 := by
    constructor
    · intro hne x hx
      by_contra hc
      have h4 := hx.2; rw [h x (hx.le.trans hz), ite_eq_right hc] at h4
      have := le_fo (M := M) (P := P) (f := f) hx.le; push_cast at h4; omega
    · intro hall he
      obtain ⟨x, hx⟩ := exists_best (M := M) hK hf hz
      have h4 := le_fo (M := M) (P := P) (f := f') hx.le
      have h5 := h x (hx.le.trans hz)
      have h6 := hx.2
      have h7 : (f x : ℤ) ≤ f' x := by rw [h5]; push_cast; split_ifs <;> omega
      have h8 := hall x ⟨hx.1, by omega⟩
      rw [ite_eq_left h8] at h5; rw [h5] at h4; push_cast at h4; omega
  refine ⟨by omega, h3, h3.trans ⟨fun h4 => ⟨(h4 _ (lam_spec hK hf' hz).1).1, (h4 _ (rho_spec hK hf' hz).1).2⟩, fun h4 x hx => ?_⟩⟩
  exact ⟨h4.1.trans ((lam_spec hK hf' hz).2 hx), ((rho_spec hK hf' hz).2 hx).trans h4.2⟩

end RangeLIS.PaperText
