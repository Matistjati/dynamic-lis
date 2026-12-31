import RangeLIS.Machine.Cert

/-!
# The rules of the translator: steps, cases, arithmetic

Every rule says: from programs for the parts, this program for the whole. The label `cert` makes a rule known to the translator.
-/

set_option autoImplicit false

namespace RangeLIS.Machine

open V

/-- The sum of the times of the parts is small enough. -/
macro "tb" σ:term : tactic => `(tactic| (
  have := Setting.one $σ
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.mul_one, Steps.cost_bind, Steps.cost_tick, Ty.steps] at *
  omega))

variable {σ : Setting} {n m K : ℕ} {ρ : V} {α β γ : Type} {A : Ty α} {B : Ty β} {E : Ty γ}
variable {ca cb cc cm cf : V} {ka kb kc k k₁ k₂ : ℕ}

/-- The values as they are for the budget `n`. -/
def Ty.at (A : Ty α) (n : ℕ) : Ty α := ⟨fun _ => A.R n, fun _ => id, fun _ => 0⟩

theorem Ty.Le.at {A B : Ty α} (n : ℕ) (h : Ty.Le A B) : Ty.Le (A.at n) (B.at n) := ⟨h.R, fun _ => rfl⟩

instance : Free (A.at n) := ⟨fun _ => rfl⟩
instance : Flat (A.at n) := ⟨id⟩

namespace Rule

theorem thaw [Free A] {a : α} (h : Cert σ n K ρ a ca (A.at σ.lim) k) : Cert σ n K ρ a ca A k := Cert.of_free fun hn => by
  obtain ⟨v, h1, h2⟩ := h.free hn
  exact ⟨v, A.mono hn h1, h2⟩

theorem freeze [Free A] {a : α} (h : ∀ N, N = σ.lim → Cert σ N K ρ a ca A k) : Cert σ n K ρ a ca (A.at σ.lim) k :=
  Cert.of_free fun _ => (h _ rfl).free le_rfl

/-! ### Steps -/

/-- From `(v, c)` to `(v, c + d)`; the argument is `((v, c), d)`. -/
def addCost : V := both (path [false, false]) (seq (both (path [false, true]) snd) (prim 3))

theorem addCost_ev {v : V} {c d : ℕ} (h : c + d ≤ σ.lim) :
    Ev σ addCost (V.pair (V.pair v (int c)) (int d)) (V.pair v (int (d + c : ℕ))) 24 := by
  have e : op σ 3 (V.pair (int c) (int d)) = some (int (d + c : ℕ)) := by
    have : ((c : ℤ) + d) = ((d + c : ℕ) : ℤ) := by push_cast; ring
    change σ.put _ = _
    rw [this]
    exact Setting.put_fits (σ.small _ (by rw [Int.natAbs_natCast]; have := σ.lim_le; omega))
  exact ((Ev.path [false, false] _ rfl).both (Ev.arith ((Ev.path [false, true] _ rfl).both Ev.snd) e)).mono (by simp)

@[cert] theorem bind [Free A] {m : Steps α} {f : α → Steps β} (hm : Cert σ n K ρ m cm (Ty.steps A) k₁)
    (hf : ∀ x w c, x = m.val → A.R n x w → Cert σ n K (V.pair (V.pair w c) ρ) (f x) cf (Ty.steps B) k₂) :
    Cert σ n K ρ (m >>= f) (seq (both cm ident) (seq (both cf (path [false, true])) addCost)) (Ty.steps B) (k₁ + k₂ + 45) := fun hn hc => by
  have hc' : m.cost + (f m.val).cost ≤ n := hc
  obtain ⟨_, ⟨w, rfl, h1⟩, h2⟩ := hm hn (show m.cost ≤ n by omega)
  obtain ⟨_, ⟨v, rfl, h3⟩, h4⟩ := hf _ w (int m.cost) rfl h1 hn (show (f m.val).cost ≤ n by omega)
  refine ⟨_, ⟨v, rfl, h3⟩, (((h2.both Ev.ident).seq ((h4.both (Ev.path [false, true] _ rfl)).seq (addCost_ev (by omega)))).mono ?_)⟩
  simp only [List.length_cons, List.length_nil]
  tb σ

/-- A step pays for everything of constant size since the last one, and lowers the budget. -/
@[cert] theorem tick [Flat B] {f : Unit → Steps β} (h : ∀ m < n, Cert σ m K ρ (f ()) cf (Ty.steps B) k) (hk : k + 40 ≤ K) :
    Cert σ n K ρ (Steps.tick >>= f) (seq (both cf (quote (int 1))) addCost) (Ty.steps B) 0 := fun hn hc => by
  have hc' : 1 + (f ()).cost ≤ n := hc
  obtain ⟨_, ⟨v, rfl, h3⟩, h4⟩ := h (n - 1) (by omega) (by omega) (show (f ()).cost ≤ n - 1 by omega)
  refine ⟨_, ⟨v, rfl, Flat.flat h3⟩, (((h4.both (Ev.quote _ _)).seq (addCost_ev (d := 1) (by omega))).mono ?_)⟩
  have h1 := Nat.mul_le_mul_left σ.W hk
  change _ ≤ σ.W * (0 + K * (1 + (f ()).cost))
  tb σ

@[cert] theorem tickLast : Cert σ n K ρ Steps.tick (quote (V.pair (int 0) (int 1))) (Ty.steps Ty.unit) 1 :=
  fun _ _ => ⟨_, ⟨int 0, rfl, trivial⟩, (Ev.quote _ _).mono (tm0 σ.one le_rfl)⟩

@[cert] theorem pure [Free A] {a : α} (h : Cert σ n K ρ a ca A ka) :
    Cert σ n K ρ (Pure.pure a : Steps α) (both ca (quote (int 0))) (Ty.steps A) (ka + 4) := fun hn _ => by
  obtain ⟨v, h1, h2⟩ := h.free hn
  exact ⟨_, ⟨v, rfl, h1⟩, (h2.both (Ev.quote _ _)).mono (by have : (Pure.pure a : Steps α).cost = 0 := rfl; tb σ)⟩

/-! ### Cases -/

theorem iteApp {α β : Type} (p : Prop) [Decidable p] (a b : α → β) (x : α) : (if p then a else b) x = if p then a x else b x := by
  split_ifs <;> rfl

theorem diteApp {α β : Type} (p : Prop) [Decidable p] (a : p → α → β) (b : ¬p → α → β) (x : α) :
    (if h : p then a h else b h) x = if h : p then a h x else b h x := by split_ifs <;> rfl

@[cert] theorem ite {p : Prop} [Decidable p] {a b : γ} (hp : Cert σ n K ρ (decide p) cc Ty.bool kc) (ha : p → Cert σ n K ρ a ca E ka)
    (hb : ¬p → Cert σ n K ρ b cb E kb) : Cert σ n K ρ (if p then a else b) (seq (both cc ident) (branch ca cb)) E (kc + ka + kb + 7) := fun hn hc => by
  obtain ⟨_, rfl, h2⟩ := hp.free hn
  by_cases h : p
  · simp only [h, ite_true, decide_true] at *
    obtain ⟨v, h3, h4⟩ := ha trivial hn hc
    exact ⟨v, h3, ((h2.both Ev.ident).seq (Ev.branch_true (by decide) h4)).mono (by tb σ)⟩
  · simp only [h, ite_false, decide_false] at *
    obtain ⟨v, h3, h4⟩ := hb (by trivial) hn hc
    exact ⟨v, h3, ((h2.both Ev.ident).seq (Ev.branch_false h4)).mono (by tb σ)⟩

@[cert] theorem dite {p : Prop} [Decidable p] {a : p → γ} {b : ¬p → γ} (hp : Cert σ n K ρ (decide p) cc Ty.bool kc)
    (ha : ∀ h, Cert σ n K ρ (a h) ca E ka) (hb : ∀ h, Cert σ n K ρ (b h) cb E kb) :
    Cert σ n K ρ (if h : p then a h else b h) (seq (both cc ident) (branch ca cb)) E (kc + ka + kb + 7) := by
  by_cases h : p
  · simpa only [h, dite_true, ite_true] using ite (E := E) (b := a h) hp (fun _ => ha h) fun h' => absurd h h'
  · simpa only [h, dite_false, ite_false] using ite (E := E) (a := b h) hp (fun h' => absurd h' h) fun _ => hb h

/-- The code of a value is put in front; `b` if it is 0 and `a` otherwise. -/
def cases (c a b : V) : V := seq (both c ident) (seq (both fst ident) (branch a b))

theorem cases_false {v w : V} {t₁ t₂ : ℕ} (h : Ev σ cc ρ (int 0) t₁) (h' : Ev σ cb (V.pair (int 0) ρ) w t₂) (e : v = int 0) :
    Ev σ (cases cc ca cb) ρ w (t₁ + t₂ + 14) := by
  subst e; exact ((h.both Ev.ident).seq ((Ev.fst.both Ev.ident).seq (Ev.branch_false h'))).mono (by omega)

theorem cases_true {v w : V} {t₁ t₂ : ℕ} (h : Ev σ cc ρ v t₁) (h' : Ev σ ca (V.pair v ρ) w t₂) (ne : v ≠ int 0) :
    Ev σ (cases cc ca cb) ρ w (t₁ + t₂ + 14) :=
  ((h.both Ev.ident).seq ((Ev.fst.both Ev.ident).seq (Ev.branch_true ne h'))).mono (by omega)

@[cert] theorem casesList {l : List α} {N : γ} {C : α → List α → γ} (hl : Cert σ n K ρ l cc (Ty.list A) kc)
    (hN : l = [] → Cert σ n K (V.pair (int 0) ρ) N cb E kb)
    (hC : ∀ x xs v vs, l = x :: xs → A.R n x v → (Ty.list A).R n xs vs → Cert σ n K (V.pair (V.pair v vs) ρ) (C x xs) ca E ka) :
    Cert σ n K ρ (List.casesOn (motive := fun _ => γ) l N C) (cases cc ca cb) E (kc + ka + kb + 14) := fun hn hc => by
  obtain ⟨v, h1, h2⟩ := hl.free hn
  cases l with
  | nil =>
    subst h1
    obtain ⟨w, h3, h4⟩ := hN rfl hn hc
    exact ⟨w, h3, (cases_false h2 h4 rfl).mono (by tb σ)⟩
  | cons x xs =>
    obtain ⟨u, us, rfl, h5, h6⟩ := h1
    obtain ⟨w, h3, h4⟩ := hC x xs u us rfl h5 h6 hn hc
    exact ⟨w, h3, (cases_true h2 h4 (by simp)).mono (by tb σ)⟩

@[cert] theorem casesOption {l : Option α} {N : γ} {C : α → γ} (hl : Cert σ n K ρ l cc (Ty.opt A) kc)
    (hN : l = none → Cert σ n K (V.pair (int 0) ρ) N cb E kb)
    (hC : ∀ x v, l = some x → A.R n x v → Cert σ n K (V.pair (V.pair v (int 0)) ρ) (C x) ca E ka) :
    Cert σ n K ρ (Option.casesOn (motive := fun _ => γ) l N C) (cases cc ca cb) E (kc + ka + kb + 14) := fun hn hc => by
  obtain ⟨v, h1, h2⟩ := hl.free hn
  cases l with
  | none =>
    subst h1
    obtain ⟨w, h3, h4⟩ := hN rfl hn hc
    exact ⟨w, h3, (cases_false h2 h4 rfl).mono (by tb σ)⟩
  | some x =>
    obtain ⟨u, rfl, h5⟩ := h1
    obtain ⟨w, h3, h4⟩ := hC x u rfl h5 hn hc
    exact ⟨w, h3, (cases_true h2 h4 (by simp)).mono (by tb σ)⟩

@[cert] theorem casesBool {l : Bool} {N C : γ} (hl : Cert σ n K ρ l cc Ty.bool kc) (hN : l = false → Cert σ n K (V.pair (int 0) ρ) N cb E kb)
    (hC : l = true → Cert σ n K (V.pair (int 1) ρ) C ca E ka) :
    Cert σ n K ρ (Bool.casesOn (motive := fun _ => γ) l N C) (cases cc ca cb) E (kc + ka + kb + 14) := fun hn hc => by
  obtain ⟨v, h1, h2⟩ := hl.free hn
  cases l with
  | false =>
    subst h1
    obtain ⟨w, h3, h4⟩ := hN rfl hn hc
    exact ⟨w, h3, (cases_false h2 h4 rfl).mono (by tb σ)⟩
  | true =>
    subst h1
    obtain ⟨w, h3, h4⟩ := hC rfl hn hc
    exact ⟨w, h3, (cases_true h2 h4 (by decide)).mono (by tb σ)⟩

/-- `((v, ρ))` to `(v - 1, ρ)`. -/
def pred : V := both (seq (both fst (quote (int 1))) (prim 4)) snd

@[cert] theorem casesNat {l : ℕ} {N : γ} {C : ℕ → γ} (hl : Cert σ n K ρ l cc (Ty.nat σ) kc) (hN : l = 0 → Cert σ n K (V.pair (int 0) ρ) N cb E kb)
    (hC : ∀ x v, l = x + 1 → (Ty.nat σ).R n x v → Cert σ n K (V.pair v ρ) (C x) ca E ka) :
    Cert σ n K ρ (Nat.casesOn (motive := fun _ => γ) l N C) (cases cc (seq pred ca) cb) E (kc + ka + kb + 30) := fun hn hc => by
  obtain ⟨v, h1, h2⟩ := hl.free hn
  cases l with
  | zero =>
    obtain ⟨rfl, _⟩ := h1
    change ∃ v, E.R n N v ∧ Ev _ _ _ _ (σ.W * (_ + K * E.c N))
    obtain ⟨w, h3, h4⟩ := hN rfl hn hc
    exact ⟨w, h3, (cases_false h2 h4 rfl).mono (by tb σ)⟩
  | succ x =>
    obtain ⟨rfl, f⟩ := h1
    change ∃ v, E.R n (C x) v ∧ Ev _ _ _ _ (σ.W * (_ + K * E.c (C x)))
    have fx : σ.fits x := σ.down _ _ (by omega) f
    obtain ⟨w, h3, h4⟩ := hC x (int x) rfl ⟨rfl, fx⟩ hn hc
    have ev : Ev σ pred (V.pair (int ((x + 1 : ℕ) : ℤ)) ρ) (V.pair (int x) ρ) 12 := by
      refine ((Ev.arith (r := x) (Ev.fst.both (Ev.quote _ _)) ?_).both Ev.snd).mono (by omega)
      change σ.put _ = _
      rw [show (((x + 1 : ℕ) : ℤ) - 1) = x by push_cast; ring]
      exact Setting.put_fits fx
    exact ⟨w, h3, (cases_true h2 (ev.seq h4) fun h => by have := V.int.inj h; omega).mono (by tb σ)⟩

/-- The branches need a proof about the number. -/
@[cert] theorem casesNatP {l : ℕ} {p : ℕ → Prop} {N : p 0 → γ} {C : ∀ x, p (x + 1) → γ} {h : p l} (hl : Cert σ n K ρ l cc (Ty.nat σ) kc)
    (hN : ∀ h : p 0, l = 0 → Cert σ n K (V.pair (int 0) ρ) (N h) cb E kb)
    (hC : ∀ x v (h : p (x + 1)), l = x + 1 → (Ty.nat σ).R n x v → Cert σ n K (V.pair v ρ) (C x h) ca E ka) :
    Cert σ n K ρ (Nat.casesOn (motive := fun l => p l → γ) l N C h) (cases cc (seq pred ca) cb) E (kc + ka + kb + 30) := by
  cases l with
  | zero => exact casesNat (N := N h) (C := fun _ => N h) hl (fun e => hN h e) fun _ _ e => absurd e (by omega)
  | succ x =>
    refine casesNat (N := C x h) (C := fun _ => C x h) hl (fun e => absurd e (by omega)) fun y v e => ?_
    obtain rfl : x = y := by omega
    exact hC x v h e

@[cert] theorem casesProd {p : α × β} {C : α → β → γ} (hp : Cert σ n K ρ p cc (Ty.prod A B) kc)
    (hC : ∀ x y v w, p = (x, y) → A.R n x v → B.R n y w → Cert σ n K (V.pair (V.pair v w) ρ) (C x y) ca E ka) :
    Cert σ n K ρ (Prod.casesOn (motive := fun _ => γ) p C) (seq (both cc ident) ca) E (kc + ka + 6) :=
  hp.push fun _ ⟨v, w, e, h1, h2⟩ => e ▸ hC p.1 p.2 v w rfl h1 h2

/-! ### Constructors and parts -/

@[cert] theorem fst [Free A] {p : α × β} (h : Cert σ n K ρ p ca (Ty.prod A B) ka) : Cert σ n K ρ p.1 (seq ca Machine.fst) A (ka + 3) :=
  Cert.of_free fun hn => let ⟨_, ⟨a, _, e, h1, _⟩, h2⟩ := h.free hn; ⟨a, h1, ((e ▸ h2).seq Ev.fst).mono (by tb σ)⟩

@[cert] theorem snd [Free B] {p : α × β} (h : Cert σ n K ρ p ca (Ty.prod A B) ka) : Cert σ n K ρ p.2 (seq ca Machine.snd) B (ka + 3) :=
  Cert.of_free fun hn => let ⟨_, ⟨_, b, e, _, h1⟩, h2⟩ := h.free hn; ⟨b, h1, ((e ▸ h2).seq Ev.snd).mono (by tb σ)⟩

@[cert] theorem nil : Cert σ n K ρ ([] : List α) (quote (int 0)) (Ty.list A) 1 :=
  Cert.of_free fun _ => ⟨_, rfl, (Ev.quote _ _).mono (by tb σ)⟩

@[cert] theorem none : Cert σ n K ρ (none : Option α) (quote (int 0)) (Ty.opt A) 1 :=
  Cert.of_free fun _ => ⟨_, rfl, (Ev.quote _ _).mono (by tb σ)⟩

@[cert] theorem cons [Free A] {a : α} {l : List α} (h : Cert σ n K ρ a ca A ka) (h' : Cert σ n K ρ l cb (Ty.list A) kb) :
    Cert σ n K ρ (a :: l) (both ca cb) (Ty.list A) (ka + kb + 3) := Cert.of_free fun hn => by
  obtain ⟨u, h1, h2⟩ := h.free hn
  obtain ⟨v, h3, h4⟩ := h'.free hn
  exact ⟨_, ⟨u, v, rfl, h1, h3⟩, (h2.both h4).mono (by tb σ)⟩

@[cert] theorem some [Free A] {a : α} (h : Cert σ n K ρ a ca A ka) : Cert σ n K ρ (some a) (both ca (quote (int 0))) (Ty.opt A) (ka + 4) :=
  Cert.of_free fun hn => let ⟨u, h1, h2⟩ := h.free hn; ⟨_, ⟨u, rfl, h1⟩, (h2.both (Ev.quote _ _)).mono (by tb σ)⟩

@[cert] theorem mk [Free A] [Free B] {a : α} {b : β} (h : Cert σ n K ρ a ca A ka) (h' : Cert σ n K ρ b cb B kb) :
    Cert σ n K ρ (a, b) (both ca cb) (A.prod B) (ka + kb + 3) := h.pair h'

@[cert] theorem unit : Cert σ n K ρ () (quote (int 0)) Ty.unit 1 :=
  Cert.of_free fun _ => ⟨_, trivial, (Ev.quote _ _).mono (by tb σ)⟩

end Rule

end RangeLIS.Machine
