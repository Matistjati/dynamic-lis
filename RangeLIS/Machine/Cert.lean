import RangeLIS.Machine.Basic
import RangeLIS.CostModel
import RangeLIS.Machine.Attr

/-!
# Which program computes which Lean term

`Ty α` says how values of a Lean type are stored, and what a value of this type has already paid (`c`: the steps of a `Steps`, otherwise 0).
`Cert σ n K ρ e c E k`: if the term `e` pays at most `n` steps, the program `c` with the environment `ρ` returns its code within
`L (k + K · steps)` steps of the machine. The rules below are the only way in which the translator (`Tactic.lean`) makes such statements.

`n` is the budget: a function may be known to be right only for calls that pay less (its own recursive calls).
-/

set_option autoImplicit false

namespace RangeLIS.Machine

open V

/-- How a type is stored. -/
structure Ty (α : Type) where
  R : ℕ → α → V → Prop
  mono : ∀ {m n : ℕ} {a : α} {v : V}, m ≤ n → R n a v → R m a v
  c : α → ℕ

/-- Its values pay nothing by themselves. -/
class Free {α : Type} (E : Ty α) : Prop where
  zero : ∀ a, E.c a = 0

/-- Its values contain no functions that are right only up to a budget. -/
class Flat {α : Type} (E : Ty α) : Prop where
  flat : ∀ {m n : ℕ} {a : α} {v : V}, E.R n a v → E.R m a v

/-- This is needed for work that is not constant on the machine. `r`: how often the number of counted steps may still be multiplied by `2 ^ 8`. -/
structure Setting.Slow (σ : Setting) (r : ℕ) : Prop where
  le : σ.L ≤ σ.W
  lim : σ.lim * 2 ^ (8 * r) ≤ 2 ^ (σ.L - 1)

theorem Setting.Slow.mono {σ : Setting} {r s : ℕ} (h : σ.Slow r) (hs : Nat.ble s r = true) : σ.Slow s :=
  ⟨h.le, (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 8 (Nat.le_of_ble_eq_true hs)))).trans h.lim⟩

/-- A word has room for `Q L` times the number of counted steps: this is needed where computations are run in parts (`Later.lean`). -/
structure Setting.Room (σ : Setting) (Q : ℕ) : Prop where
  le : (Q + 1) * σ.L * σ.lim ≤ 2 ^ (σ.L - 1)
  word : σ.word = σ.L

theorem Setting.Room.mono {σ : Setting} {Q Q' : ℕ} (h : σ.Room Q') (le : Q ≤ Q') : σ.Room Q :=
  ⟨(Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.succ_le_succ le))).trans h.le, h.word⟩

def Cert (σ : Setting) (n K : ℕ) (ρ : V) {α : Type} (e : α) (c : V) (E : Ty α) (k : ℕ) : Prop :=
  n ≤ σ.lim → E.c e ≤ n → ∃ v, E.R n e v ∧ Ev σ c ρ v (σ.W * (k + K * E.c e))

variable {σ : Setting} {n m K : ℕ} {ρ : V} {α β γ : Type} {A : Ty α} {B : Ty β} {E : Ty γ}

/-- Two parts, and `d` steps to put them together. -/
theorem tm {L K k₁ k₂ c₁ c₂ d k c : ℕ} (hL : 1 ≤ L) (hk : k₁ + k₂ + d ≤ k) (hc : c₁ + c₂ ≤ c) :
    L * (k₁ + K * c₁) + L * (k₂ + K * c₂) + d ≤ L * (k + K * c) := by
  have h1 : d ≤ L * d := Nat.le_mul_of_pos_left d hL
  have h2 : K * (c₁ + c₂) ≤ K * c := Nat.mul_le_mul_left K hc
  have h3 : L * (k₁ + K * c₁ + (k₂ + K * c₂) + d) ≤ L * (k + K * c) := Nat.mul_le_mul_left L (by rw [Nat.mul_add] at h2; omega)
  rw [Nat.mul_add, Nat.mul_add] at h3
  omega

theorem tm1 {L K k₁ c₁ d k c : ℕ} (hL : 1 ≤ L) (hk : k₁ + d ≤ k) (hc : c₁ ≤ c) : L * (k₁ + K * c₁) + d ≤ L * (k + K * c) :=
  (Nat.add_le_add_right (Nat.le_add_right _ (L * (0 + K * 0))) d).trans (tm hL (by omega) (by omega))

theorem tm0 {L K d k c : ℕ} (hL : 1 ≤ L) (hk : d ≤ k) : d ≤ L * (k + K * c) :=
  (Nat.le_mul_of_pos_left d hL).trans (Nat.mul_le_mul_left L (hk.trans (Nat.le_add_right _ _)))

/-! ### The types -/

namespace Ty

@[cert_ty] def nat (σ : Setting) : Ty ℕ := ⟨fun _ a v => v = int a ∧ σ.fits a, fun _ h => h, fun _ => 0⟩
@[cert_ty] def int (σ : Setting) : Ty ℤ := ⟨fun _ a v => v = V.int a ∧ σ.fits a, fun _ h => h, fun _ => 0⟩
@[cert_ty] def bool : Ty Bool := ⟨fun _ a v => v = V.int (if a then 1 else 0), fun _ h => h, fun _ => 0⟩
@[cert_ty] def unit : Ty Unit := ⟨fun _ _ _ => True, fun _ h => h, fun _ => 0⟩

@[cert_ty] def prod (A : Ty α) (B : Ty β) : Ty (α × β) :=
  ⟨fun n p v => ∃ a b, v = pair a b ∧ A.R n p.1 a ∧ B.R n p.2 b, fun h ⟨a, b, e, h1, h2⟩ => ⟨a, b, e, A.mono h h1, B.mono h h2⟩, fun _ => 0⟩

def listR (A : Ty α) (n : ℕ) : List α → V → Prop
  | [], v => v = V.int 0
  | x :: l, v => ∃ a b, v = pair a b ∧ A.R n x a ∧ listR A n l b

theorem listR_mono (h : m ≤ n) : ∀ (l : List α) (v : V), listR A n l v → listR A m l v
  | [], _, e => e
  | _ :: l, _, ⟨a, b, e, h1, h2⟩ => ⟨a, b, e, A.mono h h1, listR_mono h l b h2⟩

@[cert_ty] def list (A : Ty α) : Ty (List α) := ⟨listR A, fun h => listR_mono h _ _, fun _ => 0⟩

def optR (A : Ty α) (n : ℕ) : Option α → V → Prop
  | none, v => v = V.int 0
  | some x, v => ∃ a, v = pair a (V.int 0) ∧ A.R n x a

@[cert_ty] def opt (A : Ty α) : Ty (Option α) :=
  ⟨optR A, fun {_ _ a _} h => match a with | none => id | some _ => fun ⟨a, e, h1⟩ => ⟨a, e, A.mono h h1⟩, fun _ => 0⟩

/-- A counted computation returns its value and the number of its steps. -/
@[cert_ty] def steps (A : Ty α) : Ty (Steps α) :=
  ⟨fun n p v => ∃ a, v = pair a (V.int p.cost) ∧ A.R n p.val a, fun h ⟨a, e, h1⟩ => ⟨a, e, A.mono h h1⟩, Steps.cost⟩

/-- Functions: called with a code of `a`, the value of `f` gives one of `f a`, within `L (k + K · steps)`. This is known for the arguments in the
domain `D`: there no number becomes too large for a word. For a function of several arguments the domain of the last one speaks of all of them. -/
def fn (σ : Setting) (k K : ℕ) (A : Ty α) (D : α → Prop) (B : α → Ty β) : Ty (α → β) :=
  ⟨fun n f v => ∀ m ≤ n, ∀ a u, A.R m a u → D a → Cert σ m K (pair v u) (f a) call (B a) k, fun h H m' h' => H m' (h'.trans h), fun _ => 0⟩

end Ty

instance : Free (Ty.nat σ) := ⟨fun _ => rfl⟩
instance : Free (Ty.int σ) := ⟨fun _ => rfl⟩
instance : Free Ty.bool := ⟨fun _ => rfl⟩
instance : Free Ty.unit := ⟨fun _ => rfl⟩
instance : Free (Ty.prod A B) := ⟨fun _ => rfl⟩
instance : Free (Ty.list A) := ⟨fun _ => rfl⟩
instance : Free (Ty.opt A) := ⟨fun _ => rfl⟩
instance {k : ℕ} {D : α → Prop} {B : α → Ty β} : Free (Ty.fn σ k K A D B) := ⟨fun _ => rfl⟩
instance : Flat (Ty.nat σ) := ⟨id⟩
instance : Flat (Ty.int σ) := ⟨id⟩
instance : Flat Ty.bool := ⟨id⟩
instance : Flat Ty.unit := ⟨id⟩
instance [Flat A] [Flat B] : Flat (Ty.prod A B) := ⟨fun ⟨a, b, e, h1, h2⟩ => ⟨a, b, e, Flat.flat h1, Flat.flat h2⟩⟩
theorem listR_flat [Flat A] : ∀ (l : List α) (v : V), Ty.listR A n l v → Ty.listR A m l v
  | [], _, e => e
  | _ :: l, _, ⟨a, b, e, h1, h2⟩ => ⟨a, b, e, Flat.flat h1, listR_flat l b h2⟩
instance [Flat A] : Flat (Ty.list A) := ⟨listR_flat _ _⟩
instance [Flat A] : Flat (Ty.opt A) :=
  ⟨fun {_ _ a _} => match a with | none => id | some _ => fun ⟨a, e, h1⟩ => ⟨a, e, Flat.flat h1⟩⟩
instance [Flat A] : Flat (Ty.steps A) := ⟨fun ⟨a, e, h1⟩ => ⟨a, e, Flat.flat h1⟩⟩

/-- A function that does not count steps, such as the tape. -/
instance {k K : ℕ} {D : α → Prop} {B : α → Ty β} [Flat A] [∀ a, Flat (B a)] [∀ a, Free (B a)] : Flat (Ty.fn σ k K A D B) := ⟨fun h m _ a u hu hd hm _ => by
  obtain ⟨v, h1, h2⟩ := h 0 (Nat.zero_le _) a u (Flat.flat hu) hd (Nat.zero_le _) (by rw [Free.zero])
  exact ⟨v, Flat.flat h1, h2⟩⟩

/-! ### The general rules -/

namespace Cert

variable {a : α} {b : β} {e e' : γ} {ca cb ce s : V} {ka kb ke k k' K' : ℕ}

theorem free [Free A] (h : Cert σ n K ρ a ca A ka) (hn : n ≤ σ.lim) : ∃ v, A.R n a v ∧ Ev σ ca ρ v (σ.W * (ka + K * 0)) := by
  have := h hn (by rw [Free.zero]; exact Nat.zero_le _)
  rwa [Free.zero] at this

theorem of_free [Free A] (h : n ≤ σ.lim → ∃ v, A.R n a v ∧ Ev σ ca ρ v (σ.W * (ka + K * 0))) : Cert σ n K ρ a ca A ka := fun hn _ => by
  rw [Free.zero]; exact h hn

theorem mono (h : Cert σ n K ρ e ce E k) (hk : k ≤ k') (hK : K ≤ K') : Cert σ n K' ρ e ce E k' := fun hn hc =>
  let ⟨v, h1, h2⟩ := h hn hc
  ⟨v, h1, h2.mono (Nat.mul_le_mul_left _ (Nat.add_le_add hk (Nat.mul_le_mul_right _ hK)))⟩

/-- A variable: `p` is the way to it in the environment. -/
theorem var [Free A] {v : V} (h : A.R n a v) (p : List Bool) (hp : ρ.has p = true) (e : ρ.at p = v) (hk : 3 * p.length + 1 = k) :
    Cert σ n K ρ a (path p) A k := of_free fun _ => ⟨v, h, by subst e hk; exact (Ev.path p ρ hp).mono (tm0 σ.one le_rfl)⟩

/-- Two arguments. -/
theorem pair [Free A] [Free B] (ha : Cert σ n K ρ a ca A ka) (hb : Cert σ n K ρ b cb B kb) :
    Cert σ n K ρ (a, b) (both ca cb) (A.prod B) (ka + kb + 3) := of_free fun hn => by
  obtain ⟨u, h1, h2⟩ := ha.free hn
  obtain ⟨v, h3, h4⟩ := hb.free hn
  exact ⟨_, ⟨u, v, rfl, h1, h3⟩, (h2.both h4).mono (tm σ.one le_rfl le_rfl)⟩

/-- A program for `e` that is given the value of `a`. -/
theorem withArg [Free A] (ha : Cert σ n K ρ a ca A ka) (he : ∀ u, A.R n a u → Cert σ n K u e ce E ke) :
    Cert σ n K ρ e (seq ca ce) E (ka + ke + 2) := fun hn hc => by
  obtain ⟨u, h1, h2⟩ := ha.free hn
  obtain ⟨v, h3, h4⟩ := he u h1 hn hc
  exact ⟨v, h3, (h2.seq h4).mono (tm σ.one le_rfl (by omega))⟩

/-- The value of `a` is put in front of the environment. -/
theorem push [Free A] (ha : Cert σ n K ρ a ca A ka) (he : ∀ u, A.R n a u → Cert σ n K (V.pair u ρ) e ce E ke) :
    Cert σ n K ρ e (seq (both ca ident) ce) E (ka + ke + 6) := fun hn hc => by
  obtain ⟨u, h1, h2⟩ := ha.free hn
  obtain ⟨v, h3, h4⟩ := he u h1 hn hc
  refine ⟨v, h3, ((h2.both Ev.ident).seq h4).mono ?_⟩
  have := tm (K := K) (d := 6) σ.one (Nat.le_refl (ka + ke + 6)) (Nat.le_refl (0 + E.c e))
  rw [Nat.zero_add] at this
  omega

/-- A call of the function itself, whose value is `s`. -/
theorem self [Free A] (ha : Cert σ n K ρ a ca A ka) (p : List Bool) (hp : ρ.has p = true) (hs : ρ.at p = s)
    (he : ∀ u, A.R n a u → Cert σ n K (V.pair s u) e call E ke) (hk : 3 * p.length + 6 = k) :
    Cert σ n K ρ e (seq (both (path p) ca) call) E (ka + ke + k) := fun hn hc => by
  subst hk
  obtain ⟨u, h1, h2⟩ := ha.free hn
  obtain ⟨v, h3, h4⟩ := he u h1 hn hc
  subst hs
  refine ⟨v, h3, (((Ev.path p ρ hp).both h2).seq h4).mono ?_⟩
  have := tm (K := K) (d := 3 * p.length + 6) σ.one (Nat.le_refl (ka + ke + (3 * p.length + 6))) (Nat.le_refl (0 + E.c e))
  rw [Nat.zero_add] at this
  omega

/-- A function that is an argument or a part of one is called. -/
theorem app {f : α → β} {cf : V} {kf k₁ K₁ : ℕ} {D : α → Prop} {B : α → Ty β} [Free A] (hf : Cert σ n K ρ f cf (Ty.fn σ k₁ K₁ A D B) kf)
    (ha : Cert σ n K ρ a ca A ka) (hD : D a) (le : K₁ ≤ K) : Cert σ n K ρ (f a) (seq (both cf ca) call) (B a) (kf + ka + k₁ + 5) := fun hn hc => by
  obtain ⟨w, h1, h2⟩ := hf.free hn
  obtain ⟨u, h3, h4⟩ := ha.free hn
  obtain ⟨v, h5, h6⟩ := ((h1 n le_rfl a u h3 hD).mono le_rfl le) hn hc
  refine ⟨v, h5, ((h2.both h4).seq h6).mono ?_⟩
  have e1 := tm (K := K) (c₁ := 0) (c₂ := 0) (c := 0) (d := 3) σ.one (Nat.le_refl (kf + ka + 3)) le_rfl
  have e2 := tm (K := K) (c₁ := 0) (c₂ := (B a).c (f a)) (k₁ := kf + ka + 3) (k₂ := k₁) (d := 2) σ.one (Nat.le_refl _) (Nat.le_refl _)
  rw [Nat.zero_add] at e2
  rw [show kf + ka + k₁ + 5 = kf + ka + 3 + k₁ + 2 by omega]
  omega

/-- A `fun`, with constants that are large enough. Its body gets the pair of the closure and the argument. -/
theorem lamUp {f : α → β} {D : α → Prop} {B : α → Ty β}
    (h : ∀ m ≤ n, ∀ (z : V) (x : α) (u : V), A.R m x u → D x → Cert σ m K' (V.pair (V.pair z ρ) u) (f x) cb (B x) kb) (hk : kb + 1 ≤ k) :
    Cert σ n K ρ f (both (quote cb) ident) (Ty.fn σ k K' A D B) 5 := of_free fun hn => by
  refine ⟨V.pair cb ρ, fun m hm x u hu hd _ hc => ?_, ((Ev.quote cb ρ).both Ev.ident).mono (tm0 σ.one le_rfl)⟩
  obtain ⟨v, h1, h2⟩ := h m hm cb x u hu hd (hm.trans hn) hc
  exact ⟨v, h1, h2.call.mono (tm1 σ.one hk le_rfl)⟩

/-- A recursive function is started: its closure is made. -/
theorem start {u : V} (h : Cert σ n K (V.pair (V.pair cb (int 0)) u) e call E k) :
    Cert σ n K u e (seq (both (quote (V.pair cb (int 0))) ident) call) E (k + 7) := fun hn hc => by
  obtain ⟨v, h1, h2⟩ := h hn hc
  refine ⟨v, h1, (((Ev.quote _ u).both Ev.ident).seq h2).mono ?_⟩
  have := tm1 (K := K) (d := 7) σ.one (Nat.le_refl (k + 7)) (Nat.le_refl (E.c e))
  omega

/-- As `push`, for a `let`: the body does not see where the value comes from. -/
theorem letE [Free A] {f : α → γ} (ha : Cert σ n K ρ a ca A ka) (he : ∀ x u, x = a → A.R n x u → Cert σ n K (V.pair u ρ) (f x) ce E ke) :
    Cert σ n K ρ (f a) (seq (both ca ident) ce) E (ka + ke + 6) := ha.push fun u hu => he a u rfl hu

/-- The recursive call, once the body is known. -/
theorem loop {u s : V} (e : s = V.pair cb (int 0)) (h : Cert σ n K (V.pair s u) e' cb E k) : Cert σ n K (V.pair s u) e' call E (k + 1) := fun hn hc => by
  subst e
  obtain ⟨v, h1, h2⟩ := h hn hc
  exact ⟨v, h1, h2.call.mono (tm1 σ.one le_rfl le_rfl)⟩

end Cert

/-- What is stored as `A` is also stored as `B`. -/
structure Ty.Le (A B : Ty α) : Prop where
  R : ∀ {n x v}, A.R n x v → B.R n x v
  c : ∀ x, A.c x = B.c x

theorem Ty.Le.refl (A : Ty α) : Ty.Le A A := ⟨id, fun _ => rfl⟩

theorem Cert.up {k : ℕ} {ρ c : V} {e : α} {A B : Ty α} (h : Cert σ n K ρ e c A k) (l : Ty.Le A B) : Cert σ n K ρ e c B k := fun hn hc => by
  rw [← l.c] at hc ⊢
  obtain ⟨v, h1, h2⟩ := h hn hc
  exact ⟨v, l.R h1, h2⟩

theorem Ty.Le.fn {A A' : Ty α} {D D' : α → Prop} {B B' : α → Ty β} {k k' K K' : ℕ} (h' : Ty.Le A' A) (hD : ∀ a, D' a → D a) (h : ∀ a, Ty.Le (B a) (B' a))
    (hk : k ≤ k') (hK : K ≤ K') : Ty.Le (Ty.fn σ k K A D B) (Ty.fn σ k' K' A' D' B') :=
  ⟨fun h1 m hm a u hu hd => ((h1 m hm a u (h'.R hu) (hD a hd)).mono hk hK).up (h a), fun _ => rfl⟩

/-- A list of arguments is taken apart. -/
theorem prodE {a : α} {b : β} {P : V → Prop} (h : ∀ u, A.R n a u → ∀ v, B.R n b v → P (pair u v)) (w : V) (hw : (A.prod B).R n (a, b) w) : P w := by
  obtain ⟨u, v, rfl, h1, h2⟩ := hw
  exact h u h1 v h2

theorem Cert.eq {e e' : γ} {c : V} {k : ℕ} (h : e = e') (h' : Cert σ n K ρ e' c E k) : Cert σ n K ρ e c E k := h ▸ h'

end RangeLIS.Machine
