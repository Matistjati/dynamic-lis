import RangeLIS.Machine.Rules

/-!
# The rules of the translator: numbers and tests

The side conditions `σ.fits _` say that a new number fits into a word. Only `+`, `*`, and differences of integers have one.
-/

set_option autoImplicit false

namespace RangeLIS.Machine

open V

variable {σ : Setting} {n m K : ℕ} {ρ : V} {α β γ : Type} {A : Ty α} {B : Ty β} {E : Ty γ}
variable {ca cb cc : V} {ka kb kc : ℕ}

theorem Setting.lit (σ : Setting) {z : ℤ} (h : z.natAbs ≤ 2 ^ 512) : σ.fits z :=
  σ.small z (h.trans (Nat.pow_le_pow_right (by decide) (by have := σ.pos; omega)))

namespace Rule

/-- A primitive operation on two values. -/
def bin (o : ℕ) (a b : V) : V := seq (both a b) (prim o)

theorem binary [Free A] [Free B] [Free E] {a : α} {b : β} {e : γ} (o : ℕ) (ha : Cert σ n K ρ a ca A ka) (hb : Cert σ n K ρ b cb B kb)
    (h : ∀ u v, A.R n a u → B.R n b v → ∃ w, op σ o (V.pair u v) = Option.some w ∧ E.R n e w) :
    Cert σ n K ρ e (bin o ca cb) E (ka + kb + 6) := Cert.of_free fun hn => by
  obtain ⟨u, h1, h2⟩ := ha.free hn
  obtain ⟨v, h3, h4⟩ := hb.free hn
  obtain ⟨w, h5, h6⟩ := h u v h1 h3
  exact ⟨w, h6, ((h2.both h4).seq (Ev.prim h5)).mono (by tb σ)⟩

/-! ### Literals: used by the translator for closed numerals -/

theorem natLit (a : ℕ) (h : a ≤ 2 ^ 512) : Cert σ n K ρ a (quote (int a)) (Ty.nat σ) 1 :=
  Cert.of_free fun _ => ⟨_, ⟨rfl, σ.lit (by simpa using h)⟩, (Ev.quote _ _).mono (by tb σ)⟩

theorem intLit (a : ℤ) (h : a.natAbs ≤ 2 ^ 512) : Cert σ n K ρ a (quote (int a)) (Ty.int σ) 1 :=
  Cert.of_free fun _ => ⟨_, ⟨rfl, σ.lit h⟩, (Ev.quote _ _).mono (by tb σ)⟩

@[cert] theorem true : Cert σ n K ρ true (quote (int 1)) Ty.bool 1 := Cert.of_free fun _ => ⟨_, rfl, (Ev.quote _ _).mono (by tb σ)⟩
@[cert] theorem false : Cert σ n K ρ false (quote (int 0)) Ty.bool 1 := Cert.of_free fun _ => ⟨_, rfl, (Ev.quote _ _).mono (by tb σ)⟩

/-! ### Natural numbers -/

section Nat
variable {a b : ℕ}

@[cert] theorem natAdd (ha : Cert σ n K ρ a ca (Ty.nat σ) ka) (hb : Cert σ n K ρ b cb (Ty.nat σ) kb) (f : σ.fits ((a + b : ℕ) : ℤ)) :
    Cert σ n K ρ (a + b) (bin 3 ca cb) (Ty.nat σ) (ka + kb + 6) := binary 3 ha hb fun _ _ ⟨e, _⟩ ⟨e', _⟩ => by
  subst e e'; exact ⟨_, Setting.put_fits (by push_cast at f; exact f), by push_cast; rfl, f⟩

@[cert] theorem natMul (ha : Cert σ n K ρ a ca (Ty.nat σ) ka) (hb : Cert σ n K ρ b cb (Ty.nat σ) kb) (f : σ.fits ((a * b : ℕ) : ℤ)) :
    Cert σ n K ρ (a * b) (bin 5 ca cb) (Ty.nat σ) (ka + kb + 6) := binary 5 ha hb fun _ _ ⟨e, _⟩ ⟨e', _⟩ => by
  subst e e'; exact ⟨_, Setting.put_fits (by push_cast at f; exact f), by push_cast; rfl, f⟩

@[cert] theorem natDiv (ha : Cert σ n K ρ a ca (Ty.nat σ) ka) (hb : Cert σ n K ρ b cb (Ty.nat σ) kb) :
    Cert σ n K ρ (a / b) (bin 6 ca cb) (Ty.nat σ) (ka + kb + 6) := binary 6 ha hb fun _ _ ⟨e, f⟩ ⟨e', _⟩ => by
  have f' : σ.fits ((a / b : ℕ) : ℤ) := σ.down _ _ (by rw [Int.natAbs_natCast, Int.natAbs_natCast]; exact Nat.div_le_self a b) f
  subst e e'; exact ⟨_, Setting.put_fits (by push_cast at f'; exact f'), by push_cast; rfl, f'⟩

@[cert] theorem natLt (ha : Cert σ n K ρ a ca (Ty.nat σ) ka) (hb : Cert σ n K ρ b cb (Ty.nat σ) kb) [Decidable (a < b)] :
    Cert σ n K ρ (decide (a < b)) (bin 7 ca cb) Ty.bool (ka + kb + 6) := binary 7 ha hb fun _ _ ⟨e, _⟩ ⟨e', _⟩ => by
  subst e e'; exact ⟨_, rfl, by simp [Ty.bool]⟩

@[cert] theorem natEq (ha : Cert σ n K ρ a ca (Ty.nat σ) ka) (hb : Cert σ n K ρ b cb (Ty.nat σ) kb) [Decidable (a = b)] :
    Cert σ n K ρ (decide (a = b)) (bin 8 ca cb) Ty.bool (ka + kb + 6) := binary 8 ha hb fun _ _ ⟨e, _⟩ ⟨e', _⟩ => by
  subst e e'; exact ⟨_, rfl, by simp [Ty.bool]⟩

end Nat

/-! ### Tests -/

/-- 0 becomes 1 and everything else 0. -/
def neg (c : V) : V := seq (both c ident) (branch (quote (int 0)) (quote (int 1)))

@[cert] theorem not {b : Bool} (h : Cert σ n K ρ b ca Ty.bool ka) : Cert σ n K ρ (!b) (neg ca) Ty.bool (ka + 9) := Cert.of_free fun hn => by
  obtain ⟨_, rfl, h2⟩ := h.free hn
  cases b
  · exact ⟨_, rfl, ((h2.both Ev.ident).seq (Ev.branch_false (Ev.quote _ _))).mono (by tb σ)⟩
  · exact ⟨_, rfl, ((h2.both Ev.ident).seq (Ev.branch_true (by decide) (Ev.quote _ _))).mono (by tb σ)⟩

theorem decideNot {p q : Prop} [Decidable p] [Decidable q] (e : p ↔ ¬q) (h : Cert σ n K ρ (decide q) ca Ty.bool ka) :
    Cert σ n K ρ (decide p) (neg ca) Ty.bool (ka + 9) := by
  have := Rule.not h
  rwa [show (!decide q) = decide p by simp [e]] at this

@[cert] theorem dNot {p : Prop} [Decidable p] [Decidable (¬p)] (h : Cert σ n K ρ (decide p) ca Ty.bool ka) :
    Cert σ n K ρ (decide (¬p)) (neg ca) Ty.bool (ka + 9) := decideNot Iff.rfl h

@[cert] theorem dNe {a b : α} [Decidable (a = b)] [Decidable (a ≠ b)] (h : Cert σ n K ρ (decide (a = b)) ca Ty.bool ka) :
    Cert σ n K ρ (decide (a ≠ b)) (neg ca) Ty.bool (ka + 9) := decideNot Iff.rfl h

@[cert] theorem natLe {a b : ℕ} [Decidable (a ≤ b)] (ha : Cert σ n K ρ a ca (Ty.nat σ) ka) (hb : Cert σ n K ρ b cb (Ty.nat σ) kb) :
    Cert σ n K ρ (decide (a ≤ b)) (neg (bin 7 cb ca)) Ty.bool (kb + ka + 6 + 9) := decideNot (q := b < a) (by omega) (natLt hb ha)

@[cert] theorem dAnd {p q : Prop} [Decidable p] [Decidable q] [Decidable (p ∧ q)] (h : Cert σ n K ρ (decide p) ca Ty.bool ka)
    (h' : Cert σ n K ρ (decide q) cb Ty.bool kb) :
    Cert σ n K ρ (decide (p ∧ q)) (seq (both ca ident) (branch cb (quote (int 0)))) Ty.bool (ka + kb + 1 + 7) := by
  have := ite (E := Ty.bool) (a := decide q) (b := Bool.false) h (fun _ => h') fun _ => false
  convert this using 1; by_cases h : p <;> simp [h]

@[cert] theorem dOr {p q : Prop} [Decidable p] [Decidable q] [Decidable (p ∨ q)] (h : Cert σ n K ρ (decide p) ca Ty.bool ka)
    (h' : Cert σ n K ρ (decide q) cb Ty.bool kb) :
    Cert σ n K ρ (decide (p ∨ q)) (seq (both ca ident) (branch (quote (int 1)) cb)) Ty.bool (ka + 1 + kb + 7) := by
  have := ite (E := Ty.bool) (a := Bool.true) (b := decide q) h (fun _ => true) fun _ => h'
  convert this using 1; by_cases h : p <;> simp [h]

@[cert] theorem dTrue {b : Bool} [Decidable (b = Bool.true)] (h : Cert σ n K ρ b ca Ty.bool ka) : Cert σ n K ρ (decide (b = Bool.true)) ca Ty.bool ka := by
  convert h using 1; simp

/-! ### Differences, minimum, maximum -/

@[cert] theorem natSub {a b : ℕ} (ha : Cert σ n K ρ a ca (Ty.nat σ) ka) (hb : Cert σ n K ρ b cb (Ty.nat σ) kb) :
    Cert σ n K ρ (a - b) (seq (both (bin 7 ca cb) ident) (branch (quote (int 0)) (bin 4 ca cb))) (Ty.nat σ) (ka + kb + 6 + 1 + (ka + kb + 6) + 7) := by
  have h1 : Cert σ n K ρ (if a < b then 0 else a - b) _ (Ty.nat σ) _ := ite (natLt ha hb) (fun _ => natLit 0 (Nat.zero_le _)) fun h =>
    binary (E := Ty.nat σ) (e := a - b) 4 ha hb fun _ _ ⟨e, f⟩ ⟨e', _⟩ => by
      have f' : σ.fits ((a - b : ℕ) : ℤ) := σ.down _ _ (by simp) f
      subst e e'
      exact ⟨_, Setting.put_fits (by rwa [← Nat.cast_sub (by omega)]), by rw [Nat.cast_sub (by omega)], f'⟩
  convert h1 using 1; split_ifs <;> omega

@[cert] theorem natMax {a b : ℕ} (ha : Cert σ n K ρ a ca (Ty.nat σ) ka) (hb : Cert σ n K ρ b cb (Ty.nat σ) kb) :
    Cert σ n K ρ (max a b) (seq (both (bin 7 ca cb) ident) (branch cb ca)) (Ty.nat σ) (ka + kb + 6 + kb + ka + 7) := by
  convert ite (natLt ha hb) (fun _ => hb) fun _ => ha using 1; split_ifs <;> omega

@[cert] theorem natMin {a b : ℕ} (ha : Cert σ n K ρ a ca (Ty.nat σ) ka) (hb : Cert σ n K ρ b cb (Ty.nat σ) kb) :
    Cert σ n K ρ (min a b) (seq (both (bin 7 ca cb) ident) (branch ca cb)) (Ty.nat σ) (ka + kb + 6 + ka + kb + 7) := by
  convert ite (natLt ha hb) (fun _ => ha) fun _ => hb using 1; split_ifs <;> omega

/-! ### Integers -/

section Int
variable {a b : ℤ}

@[cert] theorem cast {a : ℕ} (h : Cert σ n K ρ a ca (Ty.nat σ) ka) : Cert σ n K ρ (a : ℤ) ca (Ty.int σ) ka := fun hn hc => h hn hc

@[cert] theorem intAdd (ha : Cert σ n K ρ a ca (Ty.int σ) ka) (hb : Cert σ n K ρ b cb (Ty.int σ) kb) (f : σ.fits (a + b)) :
    Cert σ n K ρ (a + b) (bin 3 ca cb) (Ty.int σ) (ka + kb + 6) := binary 3 ha hb fun _ _ ⟨e, _⟩ ⟨e', _⟩ => by
  subst e e'; exact ⟨_, Setting.put_fits f, rfl, f⟩

@[cert] theorem intSub (ha : Cert σ n K ρ a ca (Ty.int σ) ka) (hb : Cert σ n K ρ b cb (Ty.int σ) kb) (f : σ.fits (a - b)) :
    Cert σ n K ρ (a - b) (bin 4 ca cb) (Ty.int σ) (ka + kb + 6) := binary 4 ha hb fun _ _ ⟨e, _⟩ ⟨e', _⟩ => by
  subst e e'; exact ⟨_, Setting.put_fits f, rfl, f⟩

@[cert] theorem intMul (ha : Cert σ n K ρ a ca (Ty.int σ) ka) (hb : Cert σ n K ρ b cb (Ty.int σ) kb) (f : σ.fits (a * b)) :
    Cert σ n K ρ (a * b) (bin 5 ca cb) (Ty.int σ) (ka + kb + 6) := binary 5 ha hb fun _ _ ⟨e, _⟩ ⟨e', _⟩ => by
  subst e e'; exact ⟨_, Setting.put_fits f, rfl, f⟩

@[cert] theorem intDiv (ha : Cert σ n K ρ a ca (Ty.int σ) ka) (hb : Cert σ n K ρ b cb (Ty.int σ) kb) :
    Cert σ n K ρ (a / b) (bin 6 ca cb) (Ty.int σ) (ka + kb + 6) := binary 6 ha hb fun _ _ ⟨e, f⟩ ⟨e', _⟩ => by
  have f' : σ.fits (a / b) := σ.down _ _ (Int.natAbs_ediv_le_natAbs a b) f
  subst e e'; exact ⟨_, Setting.put_fits f', rfl, f'⟩

@[cert] theorem intNeg (ha : Cert σ n K ρ a ca (Ty.int σ) ka) :
    Cert σ n K ρ (-a) (bin 4 (quote (int 0)) ca) (Ty.int σ) (1 + ka + 6) := binary 4 (intLit 0 (Nat.zero_le _)) ha fun _ _ ⟨e, _⟩ ⟨e', f⟩ => by
  have f' : σ.fits (-a) := σ.down _ _ (by simp) f
  subst e e'; exact ⟨_, Setting.put_fits (by simpa using f'), by simp, f'⟩

@[cert] theorem intLt (ha : Cert σ n K ρ a ca (Ty.int σ) ka) (hb : Cert σ n K ρ b cb (Ty.int σ) kb) [Decidable (a < b)] :
    Cert σ n K ρ (decide (a < b)) (bin 7 ca cb) Ty.bool (ka + kb + 6) := binary 7 ha hb fun _ _ ⟨e, _⟩ ⟨e', _⟩ => by
  subst e e'; exact ⟨_, rfl, by simp [Ty.bool]⟩

@[cert] theorem intEq (ha : Cert σ n K ρ a ca (Ty.int σ) ka) (hb : Cert σ n K ρ b cb (Ty.int σ) kb) [Decidable (a = b)] :
    Cert σ n K ρ (decide (a = b)) (bin 8 ca cb) Ty.bool (ka + kb + 6) := binary 8 ha hb fun _ _ ⟨e, _⟩ ⟨e', _⟩ => by
  subst e e'; exact ⟨_, rfl, by simp [Ty.bool]⟩

@[cert] theorem intLe [Decidable (a ≤ b)] (ha : Cert σ n K ρ a ca (Ty.int σ) ka) (hb : Cert σ n K ρ b cb (Ty.int σ) kb) :
    Cert σ n K ρ (decide (a ≤ b)) (neg (bin 7 cb ca)) Ty.bool (kb + ka + 6 + 9) := decideNot (q := b < a) (by omega) (intLt hb ha)

@[cert] theorem toNat (ha : Cert σ n K ρ a ca (Ty.int σ) ka) :
    Cert σ n K ρ a.toNat (seq (both (bin 7 ca (quote (int 0))) ident) (branch (quote (int 0)) ca)) (Ty.nat σ) (ka + 1 + 6 + 1 + ka + 7) := by
  have h0 : Cert σ n K ρ (0 : ℤ) (quote (int 0)) (Ty.int σ) 1 := intLit 0 (Nat.zero_le _)
  have h1 : Cert σ n K ρ (a : ℤ).toNat ca (Ty.nat σ) ka ∨ a < 0 := by
    by_cases h : a < 0
    · exact Or.inr h
    · refine Or.inl fun hn hc => ?_
      obtain ⟨v, ⟨e, f⟩, h2⟩ := ha.free hn
      have e' : ((a.toNat : ℕ) : ℤ) = a := Int.toNat_of_nonneg (by omega)
      exact ⟨v, ⟨by rw [e', e], by rw [e']; exact f⟩, h2⟩
  have h2 : Cert σ n K ρ (if a < 0 then 0 else a.toNat) _ (Ty.nat σ) _ := ite (intLt ha h0) (fun _ => natLit 0 (Nat.zero_le _)) fun h => h1.resolve_right h
  convert h2 using 1; split_ifs <;> omega

@[cert] theorem intMax (ha : Cert σ n K ρ a ca (Ty.int σ) ka) (hb : Cert σ n K ρ b cb (Ty.int σ) kb) :
    Cert σ n K ρ (max a b) (seq (both (bin 7 ca cb) ident) (branch cb ca)) (Ty.int σ) (ka + kb + 6 + kb + ka + 7) := by
  convert ite (intLt ha hb) (fun _ => hb) fun _ => ha using 1; split_ifs <;> omega

@[cert] theorem intMin (ha : Cert σ n K ρ a ca (Ty.int σ) ka) (hb : Cert σ n K ρ b cb (Ty.int σ) kb) :
    Cert σ n K ρ (min a b) (seq (both (bin 7 ca cb) ident) (branch ca cb)) (Ty.int σ) (ka + kb + 6 + ka + kb + 7) := by
  convert ite (intLt ha hb) (fun _ => ha) fun _ => hb using 1; split_ifs <;> omega

end Int

end Rule

end RangeLIS.Machine
