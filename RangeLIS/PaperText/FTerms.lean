import RangeLIS.PaperText.FTransfer

/-!
# The terms of a partition (Lemma "Terms" of a section of an earlier version of the text, the parts that a small piece needs)

`cls_*`: the classes of the values.  `terms_unique`: every pair belongs to exactly one term.  `rows_conn`,
`ends_conn`: starts and ends of a term are intervals.  `high_loss`: equation (loss) and `Λ ≥ 256 V`.
-/

namespace RangeLIS.PaperText.Below
open Finset

/-! ### Classes of values -/

theorem cls_small {V v : ℕ} (h : v < 256 * V) : cls V v = v / V ∧ cls V v < 256 := by
  have e : cls V v = v / V := by simp [cls, h]
  have hV : 0 < V := by by_contra h0; simp only [not_lt, nonpos_iff_eq_zero] at h0; simp [h0] at h
  exact ⟨e, by rw [e]; exact (Nat.div_lt_iff_lt_mul hV).2 h⟩

theorem cls_large {V v : ℕ} (hV : 1 ≤ V) (h : 256 * V ≤ v) : ∃ e, e = Nat.log 2 (v / (256 * V)) ∧
    cls V v = 256 * e + v / (2 ^ e * V) ∧ 256 * (2 ^ e * V) ≤ v ∧ v < 512 * (2 ^ e * V) ∧
    256 * (e + 1) ≤ cls V v ∧ cls V v < 256 * (e + 2) := by
  set e := Nat.log 2 (v / (256 * V)) with he
  have h0 : v / (256 * V) ≠ 0 := by
    have : 1 ≤ v / (256 * V) := (Nat.one_le_div_iff (by omega)).2 h
    omega
  have h1 : 2 ^ e ≤ v / (256 * V) := Nat.pow_log_le_self 2 h0
  have h2 : v / (256 * V) < 2 ^ (e + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have h3 : 2 ^ e * (256 * V) ≤ v := (Nat.le_div_iff_mul_le (by omega)).1 h1
  have h4 : v < 2 ^ (e + 1) * (256 * V) := (Nat.div_lt_iff_lt_mul (by omega)).1 h2
  have e1 : cls V v = 256 * e + v / (2 ^ e * V) := by simp [cls, not_lt.2 h, ← he]
  have hp : 0 < 2 ^ e * V := Nat.mul_pos (by positivity) hV
  have h5 : 256 * (2 ^ e * V) ≤ v := by
    calc 256 * (2 ^ e * V) = 2 ^ e * (256 * V) := by ring
      _ ≤ v := h3
  have h6 : v < 512 * (2 ^ e * V) := by
    calc v < 2 ^ (e + 1) * (256 * V) := h4
      _ = 512 * (2 ^ e * V) := by ring
  have h7 : 256 ≤ v / (2 ^ e * V) := (Nat.le_div_iff_mul_le hp).2 h5
  have h8 : v / (2 ^ e * V) < 512 := (Nat.div_lt_iff_lt_mul hp).2 h6
  exact ⟨e, rfl, e1, h5, h6, by omega, by omega⟩

theorem cls_lt_iff {V v : ℕ} (hV : 1 ≤ V) : cls V v < 256 ↔ v < 256 * V := by
  constructor
  · intro h
    by_contra h1
    obtain ⟨e, -, -, -, -, h2, -⟩ := cls_large hV (not_lt.1 h1)
    omega
  · exact fun h => (cls_small h).2

theorem cls_mono {V v v' : ℕ} (hV : 1 ≤ V) (h : v ≤ v') : cls V v ≤ cls V v' := by
  rcases lt_or_ge v' (256 * V) with h1 | h1
  · rw [(cls_small h1).1, (cls_small (h.trans_lt h1)).1]; exact Nat.div_le_div_right h
  rcases lt_or_ge v (256 * V) with h2 | h2
  · have h3 := (cls_small h2).2
    obtain ⟨e, -, -, -, -, h4, -⟩ := cls_large hV h1
    omega
  obtain ⟨e, he, c1, -, -, -, c4⟩ := cls_large hV h2
  obtain ⟨e', he', c1', -, -, c3', -⟩ := cls_large hV h1
  have hee : e ≤ e' := by rw [he, he']; exact Nat.log_mono_right (Nat.div_le_div_right h)
  rcases hee.eq_or_lt with rfl | hlt
  · rw [c1, c1']; have := Nat.div_le_div_right (c := 2 ^ e * V) h; omega
  · have : 256 * (e + 2) ≤ 256 * (e' + 1) := by omega
    omega

/-- Two values of one class differ by less than the number of values in it, which is `V`, or `2^e V` with
`256·2^e V` at most the smaller value. -/
theorem cls_close {V v v' : ℕ} (hV : 1 ≤ V) (h : cls V v = cls V v') (hv : v ≤ v') :
    256 * (v' - v) < 256 * V ∨ 256 * (v' - v) < v := by
  rcases lt_or_ge v (256 * V) with h1 | h1
  · left
    have h2 : v' < 256 * V := by rw [← cls_lt_iff hV, ← h, cls_lt_iff hV]; exact h1
    rw [(cls_small h1).1, (cls_small h2).1] at h
    have a := Nat.div_add_mod v V
    have b := Nat.div_add_mod v' V
    have c := Nat.mod_lt v' (show V > 0 by omega)
    rw [h] at a
    omega
  · right
    obtain ⟨e, he, c1, c2, -, c3, c4⟩ := cls_large hV h1
    obtain ⟨e', he', c1', -, -, c3', c4'⟩ := cls_large hV (h1.trans hv)
    have hee : e = e' := by rw [h] at c3 c4; omega
    subst hee
    have hd : v / (2 ^ e * V) = v' / (2 ^ e * V) := by omega
    have hp : 0 < 2 ^ e * V := Nat.mul_pos (by positivity) hV
    have a := Nat.div_add_mod v (2 ^ e * V)
    have b := Nat.div_add_mod v' (2 ^ e * V)
    have c := Nat.mod_lt v' hp
    rw [hd] at a
    omega

/-! ### Starts and ends of a term -/

variable {P₀ : Finset Pt} {a b : ℤ} {Pm V : ℕ}

theorem lo_le {A : Finset ℤ} {x : ℤ} (h : x ∈ A) : lo A ≤ x := by
  unfold lo; rw [dite_eq_left ⟨x, h⟩]; exact A.min'_le x h

theorem le_hi {A : Finset ℤ} {x : ℤ} (h : x ∈ A) : x ≤ hi A := by
  unfold hi; rw [dite_eq_left ⟨x, h⟩]; exact A.le_max' x h

theorem lo_mem {A : Finset ℤ} (h : A.Nonempty) : lo A ∈ A := by
  unfold lo; rw [dite_eq_left h]; exact A.min'_mem h

theorem hi_mem {A : Finset ℤ} (h : A.Nonempty) : hi A ∈ A := by
  unfold hi; rw [dite_eq_left h]; exact A.max'_mem h

theorem rows_conn (hV : 1 ≤ V) (η : Term) {x y z : ℤ} (hx : x ∈ η.rows P₀ a b V) (hz : z ∈ η.rows P₀ a b V)
    (h1 : x ≤ y) (h2 : y ≤ z) : y ∈ η.rows P₀ a b V := by
  cases η with
  | leaf α β => simp only [Term.rows, mem_Icc] at *; omega
  | low α β =>
    simp only [Term.rows, mem_filter, mem_Ico] at *
    exact ⟨⟨by omega, by omega⟩, (tr_mono_start h1).trans_lt hx.2⟩
  | high α β i j =>
    simp only [Term.rows, mem_filter, mem_Ico] at *
    refine ⟨⟨by omega, by omega⟩, le_antisymm ?_ ?_⟩
    · rw [← hx.2]; exact cls_mono hV (tr_mono_start h1)
    · rw [← hz.2]; exact cls_mono hV (tr_mono_start h2)

theorem ends_conn (hV : 1 ≤ V) (η : Term) {x y z : ℤ} (hx : x ∈ η.ends P₀ a b V) (hz : z ∈ η.ends P₀ a b V)
    (h1 : x ≤ y) (h2 : y ≤ z) : y ∈ η.ends P₀ a b V := by
  cases η with
  | leaf α β => simp only [Term.ends, mem_Icc] at *; omega
  | low α β =>
    simp only [Term.ends, mem_filter, mem_Icc] at *
    exact ⟨⟨by omega, by omega⟩, (tr_mono_end h2).trans_lt hz.2⟩
  | high α β i j =>
    simp only [Term.ends, mem_filter, mem_Icc] at *
    refine ⟨⟨by omega, by omega⟩, le_antisymm ?_ ?_⟩
    · rw [← hz.2]; exact cls_mono hV (tr_mono_end h2)
    · rw [← hx.2]; exact cls_mono hV (tr_mono_end h1)

/-! ### Every pair belongs to exactly one term -/

theorem mem_highs {η : Term} {α β : ℤ} : η ∈ highs P₀ a b V α β ↔ ∃ x z, α ≤ x ∧ x < mid α β ∧ mid α β ≤ z ∧
    z ≤ β ∧ ¬ (tr P₀ a b x (mid α β) < 256 * V ∧ tr P₀ a b (mid α β) z < 256 * V) ∧
    η = .high α β (cls V (tr P₀ a b x (mid α β))) (cls V (tr P₀ a b (mid α β) z)) := by
  simp only [highs, mem_image, mem_filter, mem_product, mem_Ico, mem_Icc, Prod.exists]
  constructor
  · rintro ⟨x, z, ⟨⟨h1, h2⟩, h3⟩, rfl⟩; exact ⟨x, z, h1.1, h1.2, h2.1, h2.2, h3, rfl⟩
  · rintro ⟨x, z, h1, h2, h3, h4, h5, rfl⟩; exact ⟨x, z, ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩, rfl⟩

theorem split_lt {α β : ℤ} {n : ℕ} (h : ¬ (btw P₀ (a, α) (b, β)).card ≤ n) : α < β := by
  by_contra h1
  apply h
  have : btw P₀ (a, α) (b, β) = ∅ := by
    ext c; simp only [mem_btw, notMem_empty, iff_false]
    rintro ⟨-, h2, h3⟩
    exact h1 (lt_of_lt_of_le h2.2 h3.2)
  rw [this]; simp

theorem mid_bounds {α β : ℤ} (h : α < β) : α < mid α β ∧ mid α β ≤ β := by unfold mid; omega

/-- Starts and ends of a term of the node `[α,β]` lie in `[α,β]`. -/
theorem termsAux_range : ∀ (k : ℕ) (α β : ℤ) (η : Term), η ∈ termsAux P₀ a b Pm V k α β →
    (∀ x ∈ η.rows P₀ a b V, α ≤ x ∧ x ≤ β) ∧ (∀ z ∈ η.ends P₀ a b V, α ≤ z ∧ z ≤ β)
  | 0, α, β, η, h => by
    simp only [termsAux, mem_singleton] at h; subst h
    simp [Term.rows, Term.ends]
  | k + 1, α, β, η, h => by
    unfold termsAux at h
    split_ifs at h with hc
    · simp only [mem_singleton] at h; subst h
      simp [Term.rows, Term.ends]
    have hm := mid_bounds (split_lt hc)
    simp only [mem_union, mem_insert] at h
    rcases h with (rfl | h) | h | h
    · simp only [Term.rows, Term.ends, mem_filter, mem_Ico, mem_Icc]
      exact ⟨fun x hx => by omega, fun z hz => by omega⟩
    · obtain ⟨x, z, -, -, -, -, -, rfl⟩ := mem_highs.1 h
      simp only [Term.rows, Term.ends, mem_filter, mem_Ico, mem_Icc]
      exact ⟨fun x hx => by omega, fun z hz => by omega⟩
    · have := termsAux_range k _ _ η h
      exact ⟨fun x hx => by have := this.1 x hx; omega, fun z hz => by have := this.2 z hz; omega⟩
    · have := termsAux_range k _ _ η h
      exact ⟨fun x hx => by have := this.1 x hx; omega, fun z hz => by have := this.2 z hz; omega⟩

/-- Lemma "Terms"(a) for a node. -/
theorem termsAux_unique (hV : 1 ≤ V) : ∀ (k : ℕ) (α β : ℤ), (β - α).toNat ≤ k → ∀ x z, α ≤ x → x ≤ z → z ≤ β →
    ∃! η, η ∈ termsAux P₀ a b Pm V k α β ∧ η.Mem P₀ a b V x z
  | 0, α, β, hk, x, z, h1, h2, h3 => by
    refine ⟨.leaf α β, ⟨by simp [termsAux], by simp [Term.Mem, Term.rows, Term.ends]; omega⟩, ?_⟩
    rintro η ⟨h, -⟩; simpa [termsAux] using h
  | k + 1, α, β, hk, x, z, h1, h2, h3 => by
    unfold termsAux
    split_ifs with hc
    · refine ⟨.leaf α β, ⟨by simp, by simp [Term.Mem, Term.rows, Term.ends]; omega⟩, ?_⟩
      rintro η ⟨h, -⟩; simpa using h
    have hlt := split_lt hc
    have hm := mid_bounds hlt
    set μ := mid α β with hμ
    have hl := termsAux_unique hV k α (μ - 1) (by omega) x z
    have hr := termsAux_unique hV k μ β (by omega) x z
    have own : ∀ η, η ∈ insert (.low α β) (highs P₀ a b V α β) → η.Mem P₀ a b V x z → x < μ ∧ μ ≤ z := by
      intro η h hm
      simp only [mem_insert] at h
      rcases h with rfl | h
      · simp only [Term.Mem, Term.rows, Term.ends, mem_filter, mem_Ico, mem_Icc, ← hμ] at hm; omega
      · obtain ⟨x', z', -, -, -, -, -, rfl⟩ := mem_highs.1 h
        simp only [Term.Mem, Term.rows, Term.ends, mem_filter, mem_Ico, mem_Icc, ← hμ] at hm; omega
    rcases lt_or_ge z μ with c1 | c1
    · obtain ⟨η, ⟨m1, m2⟩, u⟩ := hl h1 h2 (by omega)
      refine ⟨η, ⟨by simp only [mem_union]; exact .inr (.inl m1), m2⟩, ?_⟩
      rintro ζ ⟨n1, n2⟩
      rw [mem_union, mem_union] at n1
      rcases n1 with n1 | n1 | n1
      · have := own ζ n1 n2; omega
      · exact u ζ ⟨n1, n2⟩
      · have := (termsAux_range k _ _ ζ n1).2 z n2.2.1; omega
    rcases lt_or_ge x μ with c2 | c2
    swap
    · obtain ⟨η, ⟨m1, m2⟩, u⟩ := hr c2 h2 h3
      refine ⟨η, ⟨by simp only [mem_union]; exact .inr (.inr m1), m2⟩, ?_⟩
      rintro ζ ⟨n1, n2⟩
      rw [mem_union, mem_union] at n1
      rcases n1 with n1 | n1 | n1
      · have := own ζ n1 n2; omega
      · have := (termsAux_range k _ _ ζ n1).1 x n2.1; omega
      · exact u ζ ⟨n1, n2⟩
    -- the pair belongs to the node itself
    have out1 : ∀ ζ, ζ ∈ termsAux P₀ a b Pm V k α (μ - 1) ∨ ζ ∈ termsAux P₀ a b Pm V k μ β →
        ¬ ζ.Mem P₀ a b V x z := by
      rintro ζ (h | h) n2
      · have := (termsAux_range k _ _ ζ h).2 z n2.2.1; omega
      · have := (termsAux_range k _ _ ζ h).1 x n2.1; omega
    by_cases sm : tr P₀ a b x μ < 256 * V ∧ tr P₀ a b μ z < 256 * V
    · refine ⟨.low α β, ⟨by simp, ?_⟩, ?_⟩
      · simp only [Term.Mem, Term.rows, Term.ends, mem_filter, mem_Ico, mem_Icc, ← hμ]
        exact ⟨⟨⟨h1, c2⟩, sm.1⟩, ⟨⟨c1, h3⟩, sm.2⟩, h2⟩
      rintro ζ ⟨n1, n2⟩
      rw [mem_union, mem_union, mem_insert] at n1
      rcases n1 with (n1 | n1) | n1
      · exact n1
      · obtain ⟨x', z', -, -, -, -, h5, rfl⟩ := mem_highs.1 n1
        simp only [Term.Mem, Term.rows, Term.ends, mem_filter, ← hμ] at n2
        rw [← hμ] at h5
        refine absurd ⟨?_, ?_⟩ h5
        · rw [← cls_lt_iff hV, ← n2.1.2, cls_lt_iff hV]; exact sm.1
        · rw [← cls_lt_iff hV, ← n2.2.1.2, cls_lt_iff hV]; exact sm.2
      · exact absurd n2 (out1 ζ n1)
    · refine ⟨.high α β (cls V (tr P₀ a b x μ)) (cls V (tr P₀ a b μ z)), ⟨?_, ?_⟩, ?_⟩
      · rw [mem_union, mem_insert]
        exact .inl (.inr (mem_highs.2 ⟨x, z, h1, c2, c1, h3, sm, rfl⟩))
      · simp only [Term.Mem, Term.rows, Term.ends, mem_filter, mem_Ico, mem_Icc, ← hμ]
        exact ⟨⟨⟨h1, c2⟩, trivial⟩, ⟨⟨c1, h3⟩, trivial⟩, h2⟩
      rintro ζ ⟨n1, n2⟩
      rw [mem_union, mem_union, mem_insert] at n1
      rcases n1 with (rfl | n1) | n1
      · simp only [Term.Mem, Term.rows, Term.ends, mem_filter, ← hμ] at n2
        exact absurd ⟨n2.1.2, n2.2.1.2⟩ sm
      · obtain ⟨x', z', -, -, -, -, -, rfl⟩ := mem_highs.1 n1
        simp only [Term.Mem, Term.rows, Term.ends, mem_filter, ← hμ] at n2 ⊢
        rw [n2.1.2, n2.2.1.2]
      · exact absurd n2 (out1 ζ n1)

theorem terms_unique (hV : 1 ≤ V) {xm xp x z : ℤ} (h1 : xm ≤ x) (h2 : x ≤ z) (h3 : z ≤ xp) :
    ∃! η, η ∈ terms P₀ a b Pm V xm xp ∧ η.Mem P₀ a b V x z :=
  termsAux_unique hV _ _ _ le_rfl x z h1 h2 h3

end RangeLIS.PaperText.Below
