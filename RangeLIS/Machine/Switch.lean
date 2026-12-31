import RangeLIS.Machine.Tactic
import Mathlib.Data.Prod.Lex

/-! # A case distinction by a tag (for the types made by `encode`) -/

set_option autoImplicit false

namespace RangeLIS.Machine

open V

/-- The argument is `((t, fields), ρ)`; the programs are for the tags `i, i + 1, …`. -/
def sw (i : ℕ) : List V → V
  | [] => ident
  | [c] => c
  | c :: c' :: cs => seq (both (seq (both (path [false, false]) (quote (int i))) (prim 8)) ident) (branch c (sw (i + 1) (c' :: cs)))

variable {σ : Setting} {f ρ w c : V} {t : ℕ}

theorem sw_ev : ∀ (cs : List V) (i j : ℕ), cs[j]? = some c → Ev σ c (pair (pair (int ((i + j : ℕ) : ℤ)) f) ρ) w t →
    Ev σ (sw i cs) (pair (pair (int ((i + j : ℕ) : ℤ)) f) ρ) w (t + 24 * j + 24)
  | [], _, _, h, _ => by simp at h
  | [_], _, 0, h, e => by
    obtain rfl := Option.some.inj h
    exact e.mono (by omega)
  | [_], _, j + 1, h, _ => by simp at h
  | c₀ :: c' :: cs, i, 0, h, e => by
    obtain rfl := Option.some.inj h
    have test : Ev σ (seq (both (path [false, false]) (quote (int i))) (prim 8)) (pair (pair (int ((i + 0 : ℕ) : ℤ)) f) ρ) (int 1) 14 :=
      (Ev.arith ((Ev.path [false, false] _ rfl).both (Ev.quote _ _)) (by change some (int (if ((i + 0 : ℕ) : ℤ) = i then 1 else 0)) = _; simp)).mono (by simp)
    exact ((test.both Ev.ident).seq (Ev.branch_true (by decide) e)).mono (by omega)
  | c₀ :: c' :: cs, i, j + 1, h, e => by
    have test : Ev σ (seq (both (path [false, false]) (quote (int i))) (prim 8)) (pair (pair (int ((i + (j + 1) : ℕ) : ℤ)) f) ρ) (int 0) 14 :=
      (Ev.arith ((Ev.path [false, false] _ rfl).both (Ev.quote _ _)) (by
        change some (int (if ((i + (j + 1) : ℕ) : ℤ) = i then 1 else 0)) = _
        rw [ite_eq_right (by push_cast; omega)])).mono (by simp)
    have e' : Ev σ (sw (i + 1) (c' :: cs)) (pair (pair (int ((i + (j + 1) : ℕ) : ℤ)) f) ρ) w (t + 24 * j + 24) := by
      have := sw_ev (c' :: cs) (i + 1) j (by simpa using h) (by rwa [show i + 1 + j = i + (j + 1) by omega])
      rwa [show i + 1 + j = i + (j + 1) by omega] at this
    exact ((test.both Ev.ident).seq (Ev.branch_false e')).mono (by omega)

/-- An integer or infinity is stored as an `Option`. -/
@[cert_ty] def Ty.top {α : Type} (A : Ty α) : Ty (WithTop α) := Ty.opt A
@[cert_ty] def Ty.bot {α : Type} (A : Ty α) : Ty (WithBot α) := Ty.opt A

instance {α : Type} {A : Ty α} : Free (Ty.top A) := inferInstanceAs (Free (Ty.opt A))
instance {α : Type} {A : Ty α} [Flat A] : Flat (Ty.top A) := inferInstanceAs (Flat (Ty.opt A))
instance {α : Type} {A : Ty α} : Free (Ty.bot A) := inferInstanceAs (Free (Ty.opt A))
instance {α : Type} {A : Ty α} [Flat A] : Flat (Ty.bot A) := inferInstanceAs (Flat (Ty.opt A))

namespace Rule

variable {n K : ℕ} {α : Type} {A : Ty α} {ca : V} {ka : ℕ}

@[cert] theorem top : Cert σ n K ρ (⊤ : WithTop α) (quote (int 0)) (Ty.top A) 1 := none (A := A)

@[cert] theorem topSome [Free A] {a : α} (h : Cert σ n K ρ a ca A ka) :
    Cert σ n K ρ (WithTop.some a) (both ca (quote (int 0))) (Ty.top A) (ka + 4) := some h

@[cert] theorem bot : Cert σ n K ρ (⊥ : WithBot α) (quote (int 0)) (Ty.bot A) 1 := none (A := A)

@[cert] theorem botSome [Free A] {a : α} (h : Cert σ n K ρ a ca A ka) :
    Cert σ n K ρ (WithBot.some a) (both ca (quote (int 0))) (Ty.bot A) (ka + 4) := some h

@[cert] theorem idRule {a : α} (h : Cert σ n K ρ a ca A ka) : Cert σ n K ρ (id a) ca A ka := h

/-! ### Equality tests, the lexicographic order -/

@[cert] theorem beq {a b : α} [DecidableEq α] (h : Cert σ n K ρ (decide (a = b)) ca Ty.bool ka) : Cert σ n K ρ (a == b) ca Ty.bool ka := h

@[cert] theorem boolEq {a b : Bool} {cb : V} {kb : ℕ} (ha : Cert σ n K ρ a ca Ty.bool ka) (hb : Cert σ n K ρ b cb Ty.bool kb) [Decidable (a = b)] :
    Cert σ n K ρ (decide (a = b)) (bin 8 ca cb) Ty.bool (ka + kb + 6) := binary 8 ha hb fun _ _ e e' => by
  subst e e'; exact ⟨_, rfl, by cases a <;> cases b <;> simp [Ty.bool]⟩

/-- `(a, b) < (c, d)` or `≤`, by the test `o` for the second parts. -/
@[cert] theorem lexLe {a b : Lex (ℤ × ℤ)} [Decidable (a ≤ b)]
    (h : Cert σ n K ρ (decide ((ofLex a).1 < (ofLex b).1 ∨ (ofLex a).1 = (ofLex b).1 ∧ (ofLex a).2 ≤ (ofLex b).2)) ca Ty.bool ka) :
    Cert σ n K ρ (decide (a ≤ b)) ca Ty.bool ka := by convert h using 2; exact Prod.Lex.le_iff

@[cert] theorem lexLt {a b : Lex (ℤ × ℤ)} [Decidable (a < b)]
    (h : Cert σ n K ρ (decide ((ofLex a).1 < (ofLex b).1 ∨ (ofLex a).1 = (ofLex b).1 ∧ (ofLex a).2 < (ofLex b).2)) ca Ty.bool ka) :
    Cert σ n K ρ (decide (a < b)) ca Ty.bool ka := by convert h using 2; exact Prod.Lex.lt_iff

@[cert] theorem prodEq {α β : Type} {a b : α × β} [Decidable (a = b)] [DecidableEq α] [DecidableEq β]
    (h : Cert σ n K ρ (decide (a.1 = b.1 ∧ a.2 = b.2)) ca Ty.bool ka) : Cert σ n K ρ (decide (a = b)) ca Ty.bool ka := by
  convert h using 2; exact Prod.ext_iff

end Rule

/-- The class with a value for the case that there is none. -/
@[cert_ty] def Ty.inh {α : Type} (A : Ty α) : Ty (Inhabited α) := ⟨fun n i => A.R n i.default, fun h => A.mono h, fun _ => 0⟩

instance {α : Type} {A : Ty α} : Free (Ty.inh A) := ⟨fun _ => rfl⟩
instance {α : Type} {A : Ty α} [Flat A] : Flat (Ty.inh A) := ⟨fun h => Flat.flat (E := A) h⟩

@[cert] theorem Rule.inhMk {α : Type} {A : Ty α} [Free A] {n K k : ℕ} {c : V} {a : α} (h : Cert σ n K ρ a c A k) :
    Cert σ n K ρ (Inhabited.mk a) c (Ty.inh A) k := Cert.of_free fun hn => h.free hn

@[cert] theorem Rule.default {α : Type} {A : Ty α} [Free A] {n K k : ℕ} {c : V} {i : Inhabited α} (h : Cert σ n K ρ i c (Ty.inh A) k) :
    Cert σ n K ρ (@Inhabited.default α i) c A k := Cert.of_free fun hn => h.free hn

/-- An element of `Fin n` is stored as a number. -/
@[cert_ty] def Ty.fin (σ : Setting) {n : ℕ} : Ty (Fin n) := ⟨fun _ a v => v = V.int (a : ℕ) ∧ σ.fits (a : ℕ), fun _ h => h, fun _ => 0⟩

instance {n : ℕ} : Free (Ty.fin σ (n := n)) := ⟨fun _ => rfl⟩
instance {n : ℕ} : Flat (Ty.fin σ (n := n)) := ⟨id⟩

@[cert] theorem Rule.finVal {n m K k : ℕ} {c : V} {a : Fin m} (h : Cert σ n K ρ a c (Ty.fin σ) k) : Cert σ n K ρ a.val c (Ty.nat σ) k :=
  Cert.of_free fun hn => h.free hn

@[cert] theorem Rule.finMk {n m K k a : ℕ} {c : V} {p : a < m} (h : Cert σ n K ρ a c (Ty.nat σ) k) : Cert σ n K ρ (⟨a, p⟩ : Fin m) c (Ty.fin σ) k :=
  Cert.of_free fun hn => h.free hn

end RangeLIS.Machine
