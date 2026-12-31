import RangeLIS.Machine.PassSafe

/-!
# The rules for arrays, and work that is free in the cost model
-/

set_option autoImplicit false

namespace RangeLIS.Machine

unseal RangeLIS.Machine.C.RangeLIS.Machine.Tr.ty RangeLIS.Machine.C.RangeLIS.Machine.Tr.R

open Steps V

variable {σ : Setting} {n m K : ℕ} {ρ : V} {α β γ : Type} {A : Ty α} {B : Ty β} {ca cb cc : V} {ka kb kc : ℕ}

/-- The same machine; its steps are not counted by packs of `W`. -/
def Setting.fast (σ : Setting) : Setting := { σ with W := 1, lim := 2 ^ (σ.L - 1), one := le_rfl, lim_le := le_rfl, lim_pos := Nat.one_le_two_pow }

theorem step_fast (σ : Setting) : step σ.fast = step σ := by
  have h : op σ.fast = op σ := by
    funext o x
    unfold op
    rfl
  funext s
  unfold step
  rw [h]

theorem Ev.of_fast {c x v : V} {t : ℕ} (h : Ev σ.fast c x v t) : Ev σ c x v t := by unfold Ev at *; rwa [step_fast] at h

/-- **Free work.** A value that is made by a counted program with at most `b W (1 + s)` steps is made in the time of `1 + s` steps on the slow
machine; `s = 0` for work that the cost model does not count. -/
theorem absorb [Free A] {e : Steps α} {c : V} {k b s : ℕ} (h : Cert σ.fast (2 ^ (σ.L - 1)) K ρ e c (Ty.steps (A.at n)) k)
    (h1 : e.cost ≤ 2 ^ (σ.L - 1)) (h2 : e.cost ≤ b * (σ.W * (1 + s))) {a : α} (ha : e.val = a) :
    ∃ v, A.R n a v ∧ Ev σ (seq c fst) ρ v (σ.W * (k + 3 + K * b * (1 + s))) := by
  obtain ⟨_, ⟨v, rfl, h3⟩, h4⟩ := h le_rfl h1
  refine ⟨v, ha ▸ h3, (h4.of_fast.seq Ev.fst).mono ?_⟩
  have h5 := Nat.mul_le_mul_left K h2
  have h6 := Nat.le_mul_of_pos_left (k + 3) σ.one
  change 1 * (k + K * e.cost) + 1 + 2 ≤ _
  rw [Nat.mul_add σ.W, show σ.W * (K * b * (1 + s)) = K * (b * (σ.W * (1 + s))) by ring]
  omega

/-- Arrays; their size is a number that fits into a word. -/
@[cert_ty] def Ty.array (σ : Setting) (A : Ty α) : Ty (Array α) :=
  ⟨fun n a v => a.size ≤ 2 ^ (σ.L - 1) ∧ ∃ p : Arr α, p.Is a ∧ (Ty.prod (Ty.nat σ) (Ty.opt (C.RangeLIS.Machine.Tr.ty σ A))).R n p v,
    fun h ⟨h1, p, h2, h3⟩ => ⟨h1, p, h2, Ty.mono _ h h3⟩, fun _ => 0⟩

instance : Free (Ty.array σ A) := ⟨fun _ => rfl⟩
instance [Flat A] : Flat (Ty.array σ A) := ⟨fun ⟨h1, p, h2, h3⟩ => ⟨h1, p, h2, Flat.flat h3⟩⟩

/-- The trees of an array whose elements are kept at a budget. -/
theorem tree_at {n m : ℕ} : ∀ (t : Tr α) (v : V), C.RangeLIS.Machine.Tr.R σ A n t v ↔ C.RangeLIS.Machine.Tr.R σ.fast (A.at n) m t v
  | .leaf _, _ => Iff.rfl
  | .node l r, _ => by simp only [C.RangeLIS.Machine.Tr.R, tree_at (m := m) l, tree_at (m := m) r]

theorem arr_at {n m : ℕ} (p : Arr α) (v : V) : (Ty.prod (Ty.nat σ) (Ty.opt (C.RangeLIS.Machine.Tr.ty σ A))).R n p v ↔
    (Ty.prod (Ty.nat σ.fast) (Ty.opt (C.RangeLIS.Machine.Tr.ty σ.fast (A.at n)))).R m p v := by
  obtain ⟨i, t⟩ := p
  cases t with
  | none => exact Iff.rfl
  | some t =>
    change (∃ a b, v = pair a b ∧ _ ∧ ∃ c, b = pair c (int 0) ∧ C.RangeLIS.Machine.Tr.R σ A n t c) ↔
      ∃ a b, v = pair a b ∧ _ ∧ ∃ c, b = pair c (int 0) ∧ C.RangeLIS.Machine.Tr.R σ.fast (A.at n) m t c
    have := fun c => tree_at (σ := σ) (A := A) (n := n) (m := m) t c
    exact ⟨fun ⟨a, b, e, h, c, e', h'⟩ => ⟨a, b, e, h, c, e', (this c).1 h'⟩, fun ⟨a, b, e, h, c, e', h'⟩ => ⟨a, b, e, h, c, e', (this c).2 h'⟩⟩

theorem list_at {n m : ℕ} : ∀ (l : List α) (v : V), Ty.listR A n l v → Ty.listR (A.at n) m l v
  | [], _, h => h
  | _ :: l, _, ⟨a, b, e, h1, h2⟩ => ⟨a, b, e, h1, list_at l b h2⟩

theorem list_of {n m : ℕ} : ∀ (l : List α) (v : V), Ty.listR (A.at n) m l v → Ty.listR A n l v
  | [], _, h => h
  | _ :: l, _, ⟨a, b, e, h1, h2⟩ => ⟨a, b, e, h1, list_of l b h2⟩

/-- A variable is where it is. -/
theorem at_ {a : α} [Free A] {v ρ : V} (h : A.R m a v) (p : List Bool) (hp : ρ.has p = true) (e : ρ.at p = v) :
    Cert σ m K ρ a (path p) A (3 * p.length + 1) := Cert.var h p hp e rfl

/-- Three arguments, as `translate` puts them. -/
def args3 : V := both (path [false]) (both (path [true, false]) (path [true, true]))
def args2 : V := both (path [false]) (path [true])

namespace ArrRule

open C.RangeLIS.Machine

theorem _root_.RangeLIS.Machine.pow_big (σ : Setting) : σ.L - 1 + 1 ≤ 2 ^ (σ.L - 1) := Nat.lt_two_pow_self

@[cert] theorem size {a : Array α} (h : Cert σ n K ρ a ca (Ty.array σ A) ka) : Cert σ n K ρ a.size (seq ca Machine.fst) (Ty.nat σ) (ka + 3) :=
  Cert.of_free fun hn => by
    obtain ⟨_, ⟨_, p, ⟨h1, _⟩, u, w, rfl, h3, _⟩, h2⟩ := h.free hn
    exact ⟨u, h1 ▸ h3, (h2.seq Ev.fst).mono (by tb σ)⟩

variable [Free A] (slow : σ.Slow 1)
include slow

@[cert] theorem getD {a : Array α} {i : ℕ} {d : α} (ha : Cert σ n K ρ a ca (Ty.array σ A) ka) (hi : Cert σ n K ρ i cb (Ty.nat σ) kb)
    (hd : Cert σ n K ρ d cc A kc) : Cert σ n K ρ (a.getD i d) (seq (both ca (both cb cc)) (seq (seq args3 Arr.getD.code) Machine.fst)) A
      (ka + kb + kc + (Arr.getD.k + Arr.getD.req * 3 + 60)) := Cert.of_free fun hn => by
  obtain ⟨va, ⟨h1, p, h2, h3⟩, e1⟩ := ha.free hn
  obtain ⟨vi, h4, e2⟩ := hi.free hn
  obtain ⟨vd, h5, e3⟩ := hd.free hn
  have hc := (Arr.cost_le h2 h1 i d).1
  have cert := Arr.getD.cert (σ := σ.fast) p i d (α_ty := A.at n) (K := Arr.getD.req) (n := 2 ^ (σ.L - 1)) (ρ := pair va (pair vi vd))
    (at_ (m := 2 ^ (σ.L - 1)) ((arr_at p va).1 h3) [false] rfl rfl) (at_ (m := 2 ^ (σ.L - 1)) (A := Ty.nat σ.fast) h4 [true, false] rfl rfl) (at_ (m := 2 ^ (σ.L - 1)) (A := A.at n) h5 [true, true] rfl rfl) le_rfl
  obtain ⟨w, h6, e4⟩ := absorb cert (hc.trans (pow_big σ)) (b := 3) (s := 0) (by have := σ.pos; have := slow.le; omega) (Arr.getD_val h2 i d)
  refine ⟨w, h6, ((e1.both (e2.both e3)).seq e4).mono ?_⟩
  simp only [List.length_cons, List.length_nil]
  generalize Arr.getD.k = k at *
  generalize Arr.getD.req = r at *
  tb σ

omit [Free A] in
@[cert] theorem get? {a : Array α} {i : ℕ} (ha : Cert σ n K ρ a ca (Ty.array σ A) ka) (hi : Cert σ n K ρ i cb (Ty.nat σ) kb) :
    Cert σ n K ρ a[i]? (seq (both ca cb) (seq (seq args2 Arr.get?.code) Machine.fst)) (Ty.opt A) (ka + kb + (Arr.get?.k + Arr.get?.req * 3 + 60)) :=
  Cert.of_free fun hn => by
  obtain ⟨va, ⟨h1, p, h2, h3⟩, e1⟩ := ha.free hn
  obtain ⟨vi, h4, e2⟩ := hi.free hn
  have hc : (p.get? i).cost ≤ σ.L - 1 + 1 := by
    obtain ⟨m, t⟩ := p
    cases t with
    | none => simp only [Arr.get?]; split_ifs <;> simp
    | some t => exact (Arr.cost_le h2 h1 i (t.get 0 0).val).2.1
  have cert := Arr.get?.cert (σ := σ.fast) p i (α_ty := A.at n) (K := Arr.get?.req) (n := 2 ^ (σ.L - 1)) (ρ := pair va vi)
    (at_ (m := 2 ^ (σ.L - 1)) ((arr_at p va).1 h3) [false] rfl rfl) (at_ (m := 2 ^ (σ.L - 1)) (A := Ty.nat σ.fast) h4 [true] rfl rfl) le_rfl
  have cert' : Cert σ.fast _ _ _ (p.get? i) _ (Ty.steps ((Ty.opt A).at n)) _ := fun a b => by
    obtain ⟨_, ⟨w, rfl, h⟩, e⟩ := cert a b
    exact ⟨_, ⟨w, rfl, by revert h; cases (p.get? i).val <;> exact id⟩, e⟩
  obtain ⟨w, h6, e4⟩ := absorb cert' (hc.trans (pow_big σ)) (b := 3) (s := 0) (by have := σ.pos; have := slow.le; omega) (Arr.get?_val h2 i)
  refine ⟨w, h6, ((e1.both e2).seq e4).mono ?_⟩
  simp only [List.length_cons, List.length_nil]
  generalize Arr.get?.k = k at *
  generalize Arr.get?.req = r at *
  tb σ

@[cert] theorem writeA {a : Array α} {i : ℕ} {x : α} (ha : Cert σ n K ρ a ca (Ty.array σ A) ka) (hi : Cert σ n K ρ i cb (Ty.nat σ) kb)
    (hx : Cert σ n K ρ x cc A kc) :
    Cert σ n K ρ (Steps.writeA a i x) (seq (both ca (both cb cc)) (both (seq (seq args3 Arr.set.code) Machine.fst) (quote (int 1)))) (Ty.steps (Ty.array σ A))
      (ka + kb + kc + (Arr.set.k + Arr.set.req * 3 + 60)) := fun hn hc => by
  obtain ⟨va, ⟨h1, p, h2, h3⟩, e1⟩ := ha.free hn
  obtain ⟨vi, h4, e2⟩ := hi.free hn
  obtain ⟨vd, h5, e3⟩ := hx.free hn
  have hc := (Arr.cost_le h2 h1 i x).2.2
  have cert := Arr.set.cert (σ := σ.fast) p i x (α_ty := A.at n) (K := Arr.set.req) (n := 2 ^ (σ.L - 1)) (ρ := pair va (pair vi vd))
    (at_ (m := 2 ^ (σ.L - 1)) ((arr_at p va).1 h3) [false] rfl rfl) (at_ (m := 2 ^ (σ.L - 1)) (A := Ty.nat σ.fast) h4 [true, false] rfl rfl)
    (at_ (m := 2 ^ (σ.L - 1)) (A := A.at n) h5 [true, true] rfl rfl) le_rfl
  have cert' : Cert σ.fast _ _ _ (p.set i x) _ (Ty.steps ((Ty.prod (Ty.nat σ) (Ty.opt (C.RangeLIS.Machine.Tr.ty σ A))).at n)) _ := fun a b => by
    obtain ⟨_, ⟨w, rfl, h⟩, e⟩ := cert a b
    exact ⟨_, ⟨w, rfl, (arr_at _ _).2 h⟩, e⟩
  obtain ⟨w, h6, e4⟩ := absorb cert' (hc.trans (pow_big σ)) (b := 3) (s := 0) (by have := σ.pos; have := slow.le; omega) rfl
  refine ⟨_, ⟨w, rfl, by simpa using h1, _, Arr.set_is h2 i x, h6⟩, ((e1.both (e2.both e3)).seq (e4.both (Ev.quote _ _))).mono ?_⟩
  simp only [List.length_cons, List.length_nil]
  generalize Arr.set.k = k at *
  generalize Arr.set.req = r at *
  tb σ

/-- `(m, t)` to `((m, t), m + 1)`. -/
def sizeSucc : V := both ident (seq (both Machine.fst (quote (int 1))) (prim 3))

@[cert] theorem toArrayL {l : List α} (hl : Cert σ n K ρ l ca (Ty.list A) ka)
    (hK : Arr.ofList.req * 3 + 1 ≤ K) :
    Cert σ n K ρ (Steps.toArrayL l) (seq ca (seq (seq (seq ident Arr.ofList.code) Machine.fst) sizeSucc)) (Ty.steps (Ty.array σ A))
      (ka + (Arr.ofList.k + 60)) := fun hn hc => by
  have hc : l.length + 1 ≤ n := hc
  obtain ⟨va, h1, e1⟩ := hl.free hn
  obtain ⟨is, hs⟩ := Arr.ofList_is l
  have lim := slow.lim
  have cert := Arr.ofList.cert (σ := σ.fast) l (α_ty := A.at n) (K := Arr.ofList.req) (n := 2 ^ (σ.L - 1)) (ρ := va)
    (at_ (m := 2 ^ (σ.L - 1)) (A := Ty.list (A.at n)) (list_at l va h1) [] rfl rfl) le_rfl
    (ofList_safe σ.fast (by have := σ.lim_le; change _ ≤ 2 ^ (σ.L - 1); omega))
  have cert' : Cert σ.fast _ _ _ (Arr.ofList l) _ (Ty.steps ((Ty.prod (Ty.nat σ) (Ty.opt (C.RangeLIS.Machine.Tr.ty σ A))).at n)) _ := fun a b => by
    obtain ⟨_, ⟨w, rfl, h⟩, e⟩ := cert a b
    exact ⟨_, ⟨w, rfl, (arr_at _ _).2 h⟩, e⟩
  have hW : l.length + 1 ≤ σ.W * (1 + l.length) := (by omega : _ ≤ 1 + l.length).trans (Nat.le_mul_of_pos_left _ σ.one)
  have hb : (Arr.ofList l).cost ≤ 3 * (σ.W * (1 + l.length)) := by omega
  obtain ⟨_, ⟨u, w, rfl, ⟨rfl, h5⟩, h6⟩, e4⟩ := absorb cert' (by omega) (b := 3) (s := l.length) hb rfl
  have size : (Arr.ofList l).val.1 = l.length := by simpa using is.1
  rw [size] at e4
  have e5 : Ev σ sizeSucc (pair (int l.length) w) (pair (pair (int l.length) w) (int ((l.length + 1 : ℕ) : ℤ))) 20 := by
    have e : op σ 3 (pair (int l.length) (int 1)) = some (int ((l.length : ℤ) + 1)) := Setting.put_fits (σ.lim_fits (a := l.length + 1) (by omega))
    push_cast
    exact (Ev.ident.both (Ev.arith (Ev.fst.both (Ev.quote _ _)) e)).mono (by omega)
  refine ⟨_, ⟨_, by push_cast at e5; rfl, by rw [val_toArrayL, List.size_toArray]; clear e4 e5; omega, _, is, _, w, rfl, ⟨by rw [size], h5⟩, h6⟩, (e1.seq (e4.seq e5)).mono ?_⟩
  change _ ≤ σ.W * (ka + (Arr.ofList.k + 60) + K * (l.length + 1))
  have := Nat.mul_le_mul_left σ.W (Nat.mul_le_mul_right (l.length + 1) hK)
  have h1 := σ.one
  generalize Arr.ofList.k = k at *
  generalize Arr.ofList.req = r at *
  have h2 := Nat.mul_le_mul_left 40 h1
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.one_mul, ← Nat.mul_assoc, Nat.add_comm 1, List.length_nil] at *
  omega

end ArrRule

end RangeLIS.Machine
