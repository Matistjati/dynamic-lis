import RangeLIS.Machine.BelowLayers
import RangeLIS.Machine.BelowStop

/-!
# The arguments of a job in a larger setting

`Up T`: what is a code of `a` in a setting `σ` is one in every setting above `σ`, and all its numbers are at most `2 ^ (L - 1)`. True for all types without functions; here for those that the three jobs of the
frame get: numbers, points, bits, lists, arrays, `Env`. The state of an epoch contains functions; it is kept with `Ty.above` instead.
-/

set_option autoImplicit false

namespace RangeLIS.Machine

open V

variable {α β : Type}

def Up (T : Setting → Ty α) : Prop :=
  ∀ {σ τ : Setting} {n m : ℕ} {a : α} {v : V}, Tight σ → Above σ τ → (T σ).R n a v → (T τ).R m a v ∧ v.Bdd (2 ^ (σ.L - 1))

theorem up_nat : Up Ty.nat := fun t h ⟨e, f⟩ => by subst e; exact ⟨⟨rfl, h.fits _ f⟩, t.fits _ f⟩
theorem up_int : Up Ty.int := fun t h ⟨e, f⟩ => by subst e; exact ⟨⟨rfl, h.fits _ f⟩, t.fits _ f⟩
theorem up_bool : Up fun _ => Ty.bool := fun {σ _ _ _ a _} _ _ e => by
  subst e; exact ⟨rfl, le_trans (by cases a <;> decide) (Nat.one_le_two_pow : 1 ≤ 2 ^ (σ.L - 1))⟩

variable {A : Setting → Ty α} {B : Setting → Ty β}

theorem Up.prod (hA : Up A) (hB : Up B) : Up fun σ => (A σ).prod (B σ) := fun {_ _ _ m _ _} t h ⟨a, b, e, h1, h2⟩ => by
  subst e; exact ⟨⟨a, b, rfl, (hA (m := m) t h h1).1, (hB (m := m) t h h2).1⟩, (hA (m := m) t h h1).2, (hB (m := m) t h h2).2⟩

theorem Up.list (hA : Up A) : Up fun σ => (A σ).list := by
  intro σ τ n m l
  induction l with
  | nil => intro v t h e; subst e; exact ⟨rfl, Nat.zero_le _⟩
  | cons x l ih =>
    rintro v t h ⟨a, b, rfl, h1, h2⟩
    exact ⟨⟨a, b, rfl, (hA (m := m) t h h1).1, (ih t h h2).1⟩, (hA (m := m) t h h1).2, (ih t h h2).2⟩

theorem Up.opt (hA : Up A) : Up fun σ => (A σ).opt := fun {_ _ _ m a _} t h e => by
  cases a with
  | none => subst e; exact ⟨rfl, Nat.zero_le _⟩
  | some x => obtain ⟨a, rfl, h1⟩ := e; exact ⟨⟨a, rfl, (hA (m := m) t h h1).1⟩, (hA (m := m) t h h1).2, Nat.zero_le _⟩

/-- The numbers in a program are small, as a computation. -/
def V.small : V → Bool
  | int z => decide (z.natAbs ≤ 2 ^ 1000)
  | pair a b => a.small && b.small

theorem V.small_bdd {σ : Setting} : ∀ {v : V}, v.small = true → v.Bdd (2 ^ (σ.L - 1))
  | int _, h => (of_decide_eq_true h).trans (Nat.pow_le_pow_right (by norm_num) (by have := σ.pos; omega))
  | pair a b, h => by
    simp only [V.small, Bool.and_eq_true] at h
    exact ⟨V.small_bdd h.1, V.small_bdd h.2⟩

unseal C.RangeLIS.Machine.Tr.ty C.RangeLIS.Machine.Tr.R

theorem Up.tree (hA : Up A) {σ τ : Setting} {n m : ℕ} (t : Tight σ) (h : Above σ τ) : ∀ {p : Tr α} {v : V}, C.RangeLIS.Machine.Tr.R σ (A σ) n p v →
    C.RangeLIS.Machine.Tr.R τ (A τ) m p v ∧ v.Bdd (2 ^ (σ.L - 1))
  | .leaf x, v, e => by
    rw [C.RangeLIS.Machine.Tr.R] at e ⊢
    obtain ⟨a, rfl, h1⟩ := e
    exact ⟨⟨a, rfl, (hA (m := m) t h h1).1⟩, Nat.zero_le _, (hA (m := m) t h h1).2⟩
  | .node l r, v, e => by
    rw [C.RangeLIS.Machine.Tr.R] at e ⊢
    obtain ⟨a, b, rfl, h1, h2⟩ := e
    have h1 := Up.tree hA (m := m) t h h1
    have h2 := Up.tree hA (m := m) t h h2
    exact ⟨⟨a, b, rfl, h1.1, h2.1⟩, Nat.one_le_two_pow, h1.2, h2.2⟩

theorem Up.array (hA : Up A) : Up fun σ => Ty.array σ (A σ) := fun {σ τ _ m _ _} t h ⟨s, p, is, e⟩ => by
  have T : Up fun σ => C.RangeLIS.Machine.Tr.ty σ (A σ) := fun {_ _ _ m _ _} t h e => hA.tree (m := m) t h e
  have P : Up fun σ => (Ty.nat σ).prod (C.RangeLIS.Machine.Tr.ty σ (A σ)).opt := up_nat.prod T.opt
  have e := P (m := m) t h e
  exact ⟨⟨s.trans (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le_sub_right h.L 1)), p, is, e.1⟩, e.2⟩

unseal C.RangeLIS.BelowHalf.Frame.Env.ty

theorem up_env : Up C.RangeLIS.BelowHalf.Frame.Env.ty := by
  rintro σ τ n m ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ v t h e
  replace e : C.RangeLIS.BelowHalf.Frame.Env.R σ n ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ v := e
  change C.RangeLIS.BelowHalf.Frame.Env.R τ m ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ v ∧ _
  rw [C.RangeLIS.BelowHalf.Frame.Env.R] at e ⊢
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, rfl, h1, h2, h3, h4, h5, h6, h7, h8⟩ := e
  have h1 := up_nat (m := m) t h h1
  have h2 := up_nat (m := m) t h h2
  have h3 := up_nat (m := m) t h h3
  have L : Up fun σ => (Ty.nat σ).list := up_nat.list
  have h4 := L (m := m) t h h4
  have h5 := up_nat (m := m) t h h5
  have h6 := up_nat (m := m) t h h6
  have h7 := up_nat (m := m) t h h7
  have h8 := up_nat (m := m) t h h8
  exact ⟨⟨_, _, _, _, _, _, _, _, rfl, h1.1, h2.1, h3.1, h4.1, h5.1, h6.1, h7.1, h8.1⟩, h1.2, h2.2, h3.2, h4.2, h5.2, h6.2, h7.2, h8.2⟩

end RangeLIS.Machine
