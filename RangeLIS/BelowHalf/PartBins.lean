module

public import RangeLIS.BelowHalf.PartDefs

/-!
# Range LIS with both operations below `√n`, part 6: bins of scores, and runs of equal bins

* `binNo_mono`, `binNo_low`, `binNo_le`: the numbers of the bins grow with the score, are below `B` exactly for scores below `B S`, and at most
  `B (lg N + 1) - 1` for scores up to `N`.
* `binNo_close`: two scores `y ≤ x` in one bin have `B (x - y) ≤ max x (B S)`. This is the only fact about the widths that is used later.
* `Runs key B hi st bs`: `bs` are the maximal intervals of `[st, hi]` on which `key` is constant, for a `key` that grows.
  `Runs.cover`, `Runs.once`, `Runs.length`, `Runs.lastLow`: they cover, are disjoint, are at most `key hi + 1` many, and the low ones are at the front.

The counted scan that returns these runs is in `PartScan.lean`.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf

open Steps WaveLIS
open DynLIS.CubeOuter (lg)

/-! ### The numbers of the bins -/

variable {B S : ℕ}

/-- `wd` is the width of the bin of `x`. -/
def Wd (B S x e wd : ℕ) : Prop := wd = S * 2 ^ e ∧ x < 2 * B * wd ∧ (e = 0 ∨ B * wd ≤ x)

theorem Wd.eq {x e wd : ℕ} (hB : 0 < B) (hS : 0 < S) (h : Wd B S x e wd) : binNo B S x = B * e + x / wd := by
  obtain ⟨rfl, h1, h2⟩ := h
  have hD : 0 < B * S := Nat.mul_pos hB hS
  have key : Nat.log 2 (x / (B * S)) = e := by
    have up : x / (B * S) < 2 ^ (e + 1) := by
      rw [Nat.div_lt_iff_lt_mul hD]
      calc x < 2 * B * (S * 2 ^ e) := h1
        _ = 2 ^ (e + 1) * (B * S) := by ring
    rcases h2 with rfl | h2
    · exact Nat.log_eq_zero_iff.2 (Or.inl (by simpa using up))
    · refine Nat.log_eq_of_pow_le_of_lt_pow ?_ up
      rw [Nat.le_div_iff_mul_le hD]
      calc 2 ^ e * (B * S) = B * (S * 2 ^ e) := by ring
        _ ≤ x := h2
  rw [binNo, key]

theorem wd_zero (hB : 0 < B) (hS : 0 < S) : Wd B S 0 0 S := ⟨by simp, by positivity, Or.inl rfl⟩

/-- The next score is the same or one more. -/
theorem Wd.next {x x' e wd : ℕ} (hB : 0 < B) (hS : 0 < S) (h : Wd B S x e wd) (h1 : x ≤ x') (h2 : x' ≤ x + 1) :
    Wd B S x' (if decide (2 * B * wd ≤ x') then e + 1 else e) (if decide (2 * B * wd ≤ x') then 2 * wd else wd) := by
  obtain ⟨rfl, h3, h4⟩ := h
  have pos : 0 < 2 * B * (S * 2 ^ e) := by positivity
  by_cases hb : 2 * B * (S * 2 ^ e) ≤ x'
  · simp only [hb, decide_true, if_true]
    have e1 : 2 * B * (2 * (S * 2 ^ e)) = 2 * (2 * B * (S * 2 ^ e)) := by ring
    have e2 : B * (2 * (S * 2 ^ e)) = 2 * B * (S * 2 ^ e) := by ring
    exact ⟨by ring, by omega, Or.inr (by omega)⟩
  · simp only [hb, decide_false, if_false, Bool.false_eq_true]
    exact ⟨rfl, by omega, h4.imp id fun h => h.trans h1⟩

theorem wd_ex (hB : 0 < B) (hS : 0 < S) (x : ℕ) : ∃ e wd, Wd B S x e wd := by
  induction x with
  | zero => exact ⟨0, S, wd_zero hB hS⟩
  | succ x ih => obtain ⟨e, wd, h⟩ := ih; exact ⟨_, _, h.next hB hS (Nat.le_succ x) le_rfl⟩

/-- The number is `B e + q` with `q < 2 B`, and `B ≤ q` unless `e = 0`. -/
theorem Wd.quot {x e wd : ℕ} (hS : 0 < S) (h : Wd B S x e wd) : 0 < wd ∧ x / wd < 2 * B ∧ (e = 0 ∧ wd = S ∨ B ≤ x / wd) := by
  obtain ⟨h0, h1, h2⟩ := h
  have pos : 0 < wd := by rw [h0]; positivity
  refine ⟨pos, by rwa [Nat.div_lt_iff_lt_mul pos], ?_⟩
  rcases h2 with rfl | h2
  · exact Or.inl ⟨rfl, by simpa using h0⟩
  · exact Or.inr (by rwa [Nat.le_div_iff_mul_le pos])

/-- The scale is determined by the number of the bin, up to order. -/
theorem Wd.lt_of {x y e e' wd wd' : ℕ} (hB : 0 < B) (hS : 0 < S) (h : Wd B S x e wd) (h' : Wd B S y e' wd') (lt : e < e') :
    x < y ∧ B * e + x / wd < B * e' + y / wd' := by
  obtain ⟨p1, q1, -⟩ := h.quot hS
  obtain ⟨p2, -, q3⟩ := h'.quot hS
  obtain ⟨a1, a2, -⟩ := h
  obtain ⟨b1, -, b3⟩ := h'
  have hq : B ≤ y / wd' := q3.resolve_left (by omega)
  have hb : B * wd' ≤ y := b3.resolve_left (by omega)
  have m : B * (e + 1) ≤ B * e' := Nat.mul_le_mul_left B lt
  have w : 2 * wd ≤ wd' := by
    rw [a1, b1]
    calc 2 * (S * 2 ^ e) = S * 2 ^ (e + 1) := by ring
      _ ≤ S * 2 ^ e' := Nat.mul_le_mul_left S (Nat.pow_le_pow_right (by norm_num) lt)
  have w' : 2 * B * wd ≤ B * wd' := by
    calc 2 * B * wd = B * (2 * wd) := by ring
      _ ≤ B * wd' := Nat.mul_le_mul_left B w
  rw [Nat.mul_add, Nat.mul_one] at m
  exact ⟨by omega, by omega⟩

theorem binNo_mono (hB : 0 < B) (hS : 0 < S) {x y : ℕ} (h : x ≤ y) : binNo B S x ≤ binNo B S y := by
  obtain ⟨e, wd, hx⟩ := wd_ex hB hS x
  obtain ⟨e', wd', hy⟩ := wd_ex hB hS y
  rw [hx.eq hB hS, hy.eq hB hS]
  rcases lt_trichotomy e e' with lt | rfl | gt
  · exact (hx.lt_of hB hS hy lt).2.le
  · obtain rfl : wd = wd' := hx.1.trans hy.1.symm
    exact Nat.add_le_add_left (Nat.div_le_div_right h) _
  · have := (hy.lt_of hB hS hx gt).1; omega

theorem binNo_low (hB : 0 < B) (hS : 0 < S) (x : ℕ) : binNo B S x < B ↔ x < B * S := by
  obtain ⟨e, wd, hx⟩ := wd_ex hB hS x
  rw [hx.eq hB hS]
  obtain ⟨p, q1, q2⟩ := hx.quot hS
  rcases q2 with ⟨rfl, rfl⟩ | q2
  · rw [Nat.mul_zero, Nat.zero_add, Nat.div_lt_iff_lt_mul p]
  · have h1 : B * wd ≤ x := (Nat.le_div_iff_mul_le p).1 q2
    have h2 : B * S ≤ B * wd := Nat.mul_le_mul_left B (by rw [hx.1]; exact Nat.le_mul_of_pos_right S (by positivity))
    constructor <;> intro h <;> omega

theorem binNo_close (hB : 0 < B) (hS : 0 < S) {x y : ℕ} (h : y ≤ x) (e : binNo B S y = binNo B S x) : B * (x - y) ≤ max x (B * S) := by
  obtain ⟨e₁, w₁, hx⟩ := wd_ex hB hS x
  obtain ⟨e₂, w₂, hy⟩ := wd_ex hB hS y
  rw [hx.eq hB hS, hy.eq hB hS] at e
  rcases lt_trichotomy e₁ e₂ with lt | rfl | gt
  · have := (hx.lt_of hB hS hy lt).1; omega
  · obtain rfl : w₁ = w₂ := hx.1.trans hy.1.symm
    obtain ⟨p, -, q⟩ := hx.quot hS
    have e' : y / w₁ = x / w₁ := by omega
    have h1 := Nat.div_add_mod x w₁
    have h2 := Nat.div_add_mod y w₁
    have h3 := Nat.mod_lt x p
    rw [e'] at h2
    have le : B * (x - y) ≤ B * w₁ := Nat.mul_le_mul_left B (by omega)
    rcases q with ⟨-, rfl⟩ | q
    · exact le.trans (le_max_right _ _)
    · exact (le.trans ((Nat.le_div_iff_mul_le p).1 q)).trans (le_max_left _ _)
  · have := (hy.lt_of hB hS hx gt).2; omega

theorem binNo_le (hB : 0 < B) (hS : 0 < S) {x N : ℕ} (h : x ≤ N) : binNo B S x + 1 ≤ B * (lg N + 1) := by
  obtain ⟨e, wd, hx⟩ := wd_ex hB hS x
  obtain ⟨-, q, -⟩ := hx.quot hS
  have he : e = Nat.log 2 (x / (B * S)) := by
    rcases hx.2.2 with h0 | h0
    · subst h0
      refine (Nat.log_eq_zero_iff.2 (Or.inl ?_)).symm
      rw [Nat.div_lt_iff_lt_mul (Nat.mul_pos hB hS)]
      have := hx.2.1; rw [hx.1] at this
      calc x < 2 * B * (S * 2 ^ 0) := this
        _ = 2 * (B * S) := by ring
    · have hD : 0 < B * S := Nat.mul_pos hB hS
      refine (Nat.log_eq_of_pow_le_of_lt_pow ?_ ?_).symm
      · rw [Nat.le_div_iff_mul_le hD]
        calc 2 ^ e * (B * S) = B * wd := by rw [hx.1]; ring
          _ ≤ x := h0
      · rw [Nat.div_lt_iff_lt_mul hD]
        calc x < 2 * B * wd := hx.2.1
          _ = 2 ^ (e + 1) * (B * S) := by rw [hx.1]; ring
  have h1 : e ≤ Nat.log 2 (N + 2) := by rw [he]; exact Nat.log_mono_right ((Nat.div_le_self _ _).trans (by omega))
  have h2 : B * (e + 2) ≤ B * (lg N + 1) := Nat.mul_le_mul_left B (by unfold lg; omega)
  rw [hx.eq hB hS]
  rw [Nat.mul_add] at h2
  omega

/-! ### Runs -/

/-- `bs` are the runs of `key` on `[st, hi]`. -/
inductive Runs (key : ℤ → ℕ) (B : ℕ) (hi : ℤ) : ℤ → List Bin → Prop
  | last {st : ℤ} : st ≤ hi → (∀ j, st ≤ j → j ≤ hi → key j = key st) → Runs key B hi st [⟨st, hi, decide (key st < B)⟩]
  | cons {st e : ℤ} {bs : List Bin} : st ≤ e → (∀ j, st ≤ j → j ≤ e → key j = key st) → key st < key (e + 1) → Runs key B hi (e + 1) bs →
      Runs key B hi st (⟨st, e, decide (key st < B)⟩ :: bs)

variable {key : ℤ → ℕ} {hi st : ℤ} {bs : List Bin}

theorem Runs.le (h : Runs key B hi st bs) : st ≤ hi := by
  induction h with
  | last h => exact h
  | cons h _ _ _ ih => omega

theorem Runs.mem (h : Runs key B hi st bs) : ∀ x ∈ bs, (st ≤ x.lo ∧ x.lo ≤ x.hi ∧ x.hi ≤ hi) ∧ (∀ j, x.lo ≤ j → j ≤ x.hi → key j = key x.lo) ∧
    x.low = decide (key x.lo < B) ∧ key st ≤ key x.lo := by
  induction h with
  | last h k => intro x hx; rw [List.mem_singleton.1 hx]; exact ⟨⟨le_rfl, h, le_rfl⟩, k, rfl, le_rfl⟩
  | cons h k lt r ih =>
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨⟨le_rfl, h, by have := r.le; dsimp only; omega⟩, k, rfl, le_rfl⟩
    · obtain ⟨⟨a, b, c⟩, d, e, f⟩ := ih x hx
      exact ⟨⟨by omega, b, c⟩, d, e, lt.le.trans f⟩

theorem Runs.cover (h : Runs key B hi st bs) : ∀ j, st ≤ j → j ≤ hi → ∃ x ∈ bs, x.lo ≤ j ∧ j ≤ x.hi := by
  induction h with
  | last h k => intro j h1 h2; exact ⟨_, List.mem_singleton_self _, h1, h2⟩
  | @cons st e bs h k lt r ih =>
    intro j h1 h2
    by_cases hj : j ≤ e
    · exact ⟨_, List.mem_cons_self .., h1, hj⟩
    · obtain ⟨x, hx, h3⟩ := ih j (by omega) h2
      exact ⟨x, List.mem_cons_of_mem _ hx, h3⟩

theorem Runs.once (h : Runs key B hi st bs) : bs.Pairwise fun x y => x.hi < y.lo := by
  induction h with
  | last h k => exact List.pairwise_singleton _ _
  | cons h k lt r ih => exact List.pairwise_cons.2 ⟨fun y hy => by have := (r.mem y hy).1.1; dsimp only; omega, ih⟩

theorem Runs.length (h : Runs key B hi st bs) : bs.length + key st ≤ key hi + 1 := by
  induction h with
  | last h k => rw [k _ h le_rfl]; simp; omega
  | cons h k lt r ih => rw [List.length_cons]; omega

/-- The low bins are those at the front, up to the height `lastLow`. -/
theorem Runs.lastLow (h : Runs key B hi st bs) : ∀ d, key st < B → st ≤ (lastLow d bs).val ∧ (BelowHalf.lastLow d bs).val ≤ hi ∧
    (∀ j, st ≤ j → j ≤ (BelowHalf.lastLow d bs).val → key j < B) ∧ ∀ x ∈ bs, x.low = true → x.hi ≤ (BelowHalf.lastLow d bs).val := by
  induction h with
  | last h k =>
    intro d lt
    simp only [BelowHalf.lastLow, val_bind, lt, decide_true, if_true, val_pure, List.mem_singleton, forall_eq]
    exact ⟨h, le_rfl, fun j h1 h2 => by rw [k j h1 h2]; exact lt, fun _ => le_rfl⟩
  | @cons st e bs h k inc r ih =>
    intro d lt
    simp only [BelowHalf.lastLow, val_bind, lt, decide_true, if_true]
    by_cases hn : key (e + 1) < B
    · obtain ⟨a1, a2, a3, a4⟩ := ih e hn
      refine ⟨by omega, a2, fun j h1 h2 => ?_, fun x hx hl => ?_⟩
      · by_cases hj : j ≤ e
        · rw [k j h1 hj]; exact lt
        · exact a3 j (by omega) h2
      · rcases List.mem_cons.1 hx with rfl | hx
        · dsimp only; omega
        · exact a4 x hx hl
    · have none : ∀ x ∈ bs, x.low = false := fun x hx => by
        obtain ⟨-, -, e1, e2⟩ := r.mem x hx
        rw [e1]; exact decide_eq_false (by omega)
      have v : (BelowHalf.lastLow e bs).val = e := by
        cases bs with
        | nil => rfl
        | cons x xs => simp only [BelowHalf.lastLow, val_bind, none x (by simp), Bool.false_eq_true, if_false, val_pure]
      rw [v]
      refine ⟨h, by have := r.le; omega, fun j h1 h2 => by rw [k j h1 h2]; exact lt, fun x hx hl => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact le_rfl
      · rw [none x hx] at hl; exact absurd hl (by decide)

theorem lastLow_cost (d : ℤ) (bs : List Bin) : (lastLow d bs).cost ≤ bs.length + 1 := by
  induction bs generalizing d with
  | nil => simp [lastLow]
  | cons x xs ih =>
    simp only [lastLow, cost_bind, cost_tick, cost_ite, cost_pure, List.length_cons]
    split_ifs
    · have := ih x.hi; omega
    · omega

end RangeLIS.BelowHalf
