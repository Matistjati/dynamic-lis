import RangeLIS.Machine.PassSafe

/-!
# A loop over a list that keeps nothing: the program and its certificate

`Rule.bind` adds the count of the first part at the end, so a recursion inside a `bind` keeps the environment of every turn on the stack. Here is a program by hand for
`foldS f s zs`: one step, `f s z`, and again with the new state. State and count are arguments, and each turn ends with the instruction `call`, which leaves the stack as it is.

* `arg f c zs s`: what a turn starts with, and nothing else: the program itself, the function, the count so far, the elements that remain, the present state.
* **`turn`**, **`turns`**: at the start of each turn the machine is EXACTLY in the state `run body (arg …) k`, where `k` is the stack from before the loop.
* **`fold_cert`**: the certificate. `f` is a function of two arguments, one after the other, as the translator makes them.

The old state is taken out of the environment before `f` is called: `both a b` runs `b` with only the result of `a` on the stack. So while `f` works, only `f` itself holds the old state.
Memory on the heap machine: `HandLoopSpace.lean`.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.Loop

open V State Steps

variable {α β : Type}

/-- Tell `f` all elements, in order. `Index.pushS` is of this form. -/
def foldS (f : β → α → Steps β) : β → List α → Steps β
  | s, [] => do tick; return s
  | s, z :: zs => do
    tick
    let s' ← f s z
    foldS f s' zs

/-- `f` is asked only in its domain. -/
def Dom (f : β → α → Steps β) (D : β → α → Prop) : β → List α → Prop
  | _, [] => True
  | s, z :: zs => D s z ∧ Dom f D (f s z).val zs

/-! ### The program -/

/-- `a + b` for two programs. -/
def plus (a b : V) : V := seq (both a b) (prim 3)
/-- On `(r, x)`: call `x`, and only `r` is on the stack. Returns `(r, result)`. -/
def aside : V := both fst (seq snd call)
/-- `((b, f), ((c, zs), s))` to `(((b, f), (c, zs)), (f, s))`. -/
def open₁ : V := both (both fst (path [true, false])) (both (path [false, true]) (path [true, true]))
/-- `(((b, f), (c, (z, zs))), g)` to `(((b, f), (c, zs)), (g, z))`. -/
def open₂ : V := both (both (path [false, false]) (both (path [false, true, false]) (path [false, true, true, true]))) (both snd (path [false, true, true, false]))
/-- `(((b, f), (c, zs)), (s, d))` to `((b, f), ((c + 1 + d, zs), s))`. -/
def close : V := both (path [false, false]) (both (both (plus (plus (path [false, true, false]) (quote (int 1))) (path [true, true])) (path [false, true, true])) (path [true, false]))
def more : V := seq open₁ (seq aside (seq open₂ (seq aside (seq close call))))
/-- `(s, c + 1)`. -/
def done : V := both (path [true, true]) (plus (path [true, false, false]) (quote (int 1)))
def body : V := seq (both (path [true, false, true]) ident) (branch more done)

/-- What a turn starts with. -/
def arg (f : V) (c : ℕ) (zs s : V) : V := pair (pair body f) (pair (pair (int c) zs) s)

/-- On `(f, (s, zs))`. -/
def init : V := both (both (quote body) fst) (both (both (quote (int 0)) (path [true, true])) (path [true, false]))
/-- **The program**, on `(f, (s, zs))`. -/
def prog : V := seq init call

/-! ### Its parts -/

variable {σ : Setting} {x y : V}

theorem plus_ev {a b : V} {p q t₁ t₂ : ℕ} (h₁ : Ev σ a x (int p) t₁) (h₂ : Ev σ b x (int q) t₂) (h : σ.fits ((p + q : ℕ) : ℤ)) : Ev σ (plus a b) x (int (p + q : ℕ)) (t₁ + t₂ + 6) :=
  Ev.arith (h₁.both h₂) (by change σ.put _ = _; rw [← Nat.cast_add]; exact Setting.put_fits h)

theorem aside_ev {r w : V} {t : ℕ} (h : Ev σ call x w t) : Ev σ aside (pair r x) (pair r w) (t + 7) := (Ev.fst.both (Ev.snd.seq h)).mono (by omega)

theorem open₁_ev (b f c zs s : V) : Ev σ open₁ (pair (pair b f) (pair (pair c zs) s)) (pair (pair (pair b f) (pair c zs)) (pair f s)) 40 :=
  ((Ev.fst.both (Ev.path [true, false] _ rfl)).both ((Ev.path [false, true] _ rfl).both (Ev.path [true, true] _ rfl))).mono (by simp)

theorem open₂_ev (b f c z zs g : V) : Ev σ open₂ (pair (pair (pair b f) (pair c (pair z zs))) g) (pair (pair (pair b f) (pair c zs)) (pair g z)) 70 :=
  (((Ev.path [false, false] _ rfl).both ((Ev.path [false, true, false] _ rfl).both (Ev.path [false, true, true, true] _ rfl))).both (Ev.snd.both (Ev.path [false, true, true, false] _ rfl))).mono (by simp)

theorem close_ev (b f zs s : V) (c d : ℕ) (h : σ.fits ((c + 1 + d : ℕ) : ℤ)) :
    Ev σ close (pair (pair (pair b f) (pair (int c) zs)) (pair s (int d))) (pair (pair b f) (pair (pair (int (c + 1 + d : ℕ)) zs) s)) 90 := by
  have h' : σ.fits ((c + 1 : ℕ) : ℤ) := σ.down _ _ (by omega) h
  exact ((Ev.path [false, false] _ rfl).both (((plus_ev (plus_ev (Ev.path [false, true, false] _ rfl) (Ev.quote (int (1 : ℕ)) _) h') (Ev.path [true, true] _ rfl) h).both
    (Ev.path [false, true, true] _ rfl)).both (Ev.path [true, false] _ rfl))).mono (by simp)

theorem done_ev (f s : V) (c : ℕ) (h : σ.fits ((c + 1 : ℕ) : ℤ)) : Ev σ body (arg f c (int 0) s) (pair s (int (c + 1 : ℕ))) 60 :=
  (((Ev.path [true, false, true] _ rfl).both Ev.ident).seq (Ev.branch_false ((Ev.path [true, true] _ rfl).both
    (plus_ev (Ev.path [true, false, false] _ rfl) (Ev.quote (int (1 : ℕ)) _) h)))).mono (by simp)

/-- After at most `t` steps. -/
def Go (σ : Setting) (t : ℕ) (q q' : State) : Prop := ∃ m ≤ t, (step σ)^[m] q = q'

theorem Go.trans {q q' q'' : State} {t t' : ℕ} (h : Go σ t q q') (h' : Go σ t' q' q'') : Go σ (t + t') q q'' :=
  let ⟨_, l, e⟩ := h; let ⟨_, l', e'⟩ := h'; ⟨_, Nat.add_le_add l l', iter_add _ e e'⟩

theorem Go.mono {q q' : State} {t t' : ℕ} (h : Go σ t q q') (le : t ≤ t') : Go σ t' q q' := let ⟨m, l, e⟩ := h; ⟨m, l.trans le, e⟩

/-- The second program of `seq` has the stack for itself. -/
theorem Go.seq {a b : V} {t : ℕ} (h : Ev σ a x y t) (k : V) : Go σ (t + 2) (run (Machine.seq a b) x k) (run b y k) := by
  obtain ⟨m, l, e⟩ := h (pair (pair (int 0) b) k)
  refine ⟨m + 1 + 1, by omega, ?_⟩
  rw [iter_succ]
  exact iter_add _ (n := 1) (r := ret y (pair (pair (int 0) b) k)) e rfl

/-- From one start to the next. The stack `k` is the same. -/
theorem jump {f z zs s g s' : V} {c d t₁ t₂ : ℕ} (h₁ : Ev σ call (pair f s) g t₁) (h₂ : Ev σ call (pair g z) (pair s' (int d)) t₂) (h : σ.fits ((c + 1 + d : ℕ) : ℤ)) (k : V) :
    Go σ (t₁ + t₂ + 270) (run body (arg f c (pair z zs) s) k) (run body (arg f (c + 1 + d) zs s') k) := by
  have h0 : Go σ 40 (run body (arg f c (pair z zs) s) k) (run more (arg f c (pair z zs) s) k) :=
    ((Go.seq ((Ev.path [true, false, true] (arg f c (pair z zs) s) rfl).both Ev.ident) k).trans (t' := 1) ⟨1, le_rfl, rfl⟩).mono (by simp)
  refine (h0.trans ((Go.seq (open₁_ev _ _ _ _ _) k).trans ((Go.seq (aside_ev h₁) k).trans ((Go.seq (open₂_ev _ _ _ _ _ _) k).trans ((Go.seq (aside_ev h₂) k).trans
    ((Go.seq (close_ev _ _ _ _ _ _ h) k).trans (t' := 1) ⟨1, le_rfl, rfl⟩)))))).mono (by omega)

/-! ### Turns -/

variable {A : Ty β} {Z : Ty α} {f : β → α → Steps β} {D : β → α → Prop} {n fk fK : ℕ} {vf : V}

/-- How the function is stored: it takes the state, then the element. -/
abbrev Fn (σ : Setting) (fk fK : ℕ) (A : Ty β) (Z : Ty α) (D : β → α → Prop) : Ty (β → α → Steps β) :=
  Ty.fn σ fk fK A (fun _ => True) fun s => Ty.fn σ fk fK Z (fun z => D s z) fun _ => A.steps

/-- **One turn**: from its start to the start of the next one, exactly, with the stack `k` from before the loop. -/
theorem turn (hn : n ≤ σ.lim) (hf : (Fn σ fk fK A Z D).R n f vf) {s : β} {z : α} {vs vz : V} (hs : A.R n s vs) (hz : Z.R n z vz) (dom : D s z) {c : ℕ}
    (hc : c + 1 + (f s z).cost ≤ n) : ∃ vs', A.R n (f s z).val vs' ∧ ∀ zs k, Go σ (σ.W * (2 * fk + 270 + fK * (f s z).cost))
      (run body (arg vf c (pair vz zs) vs) k) (run body (arg vf (c + 1 + (f s z).cost) zs vs') k) := by
  obtain ⟨g, h1, h2⟩ := hf n le_rfl s vs hs trivial hn (Nat.zero_le _)
  obtain ⟨_, ⟨vs', rfl, h3⟩, h4⟩ := h1 n le_rfl z vz hz dom hn (show (f s z).cost ≤ n by omega)
  refine ⟨vs', h3, fun zs k => (jump h2 h4 (Setting.nat (by have := σ.lim_le; omega)) k).mono ?_⟩
  change σ.W * (fk + fK * 0) + σ.W * (fk + fK * (f s z).cost) + 270 ≤ _
  rw [two_mul]
  tb σ

/-- The state after the elements of a list. -/
def after (f : β → α → Steps β) (s : β) (zs : List α) : β := (foldS f s zs).val

/-- **All turns**: after the turns for `xs` the machine is again in a state `arg …` with the stack `k`. `zs` is what remains. -/
theorem turns (hn : n ≤ σ.lim) (hf : (Fn σ fk fK A Z D).R n f vf) {K : ℕ} (hK : 2 * fk + 270 + fK ≤ K) (ys : List α) : ∀ (xs : List α) (s : β) (vs vz : V) (c : ℕ),
    A.R n s vs → Ty.listR Z n (xs ++ ys) vz → Dom f D s xs → c + (foldS f s xs).cost ≤ n + 1 →
    ∃ vs' vr, A.R n (after f s xs) vs' ∧ Ty.listR Z n ys vr ∧ ∀ k, Go σ (σ.W * (K * ((foldS f s xs).cost - 1))) (run body (arg vf c vz vs) k)
      (run body (arg vf (c + ((foldS f s xs).cost - 1)) vr vs') k)
  | [], s, vs, vz, c, hs, hz, _, _ => ⟨vs, vz, hs, hz, fun k => ⟨0, Nat.zero_le _, rfl⟩⟩
  | z :: xs, s, vs, vz, c, hs, hz, dom, hc => by
    obtain ⟨u, us, rfl, h1, h2⟩ := hz
    have e : (foldS f s (z :: xs)).cost = 1 + ((f s z).cost + (foldS f (f s z).val xs).cost) := rfl
    have pos : ∀ (l : List α) (s : β), 1 ≤ (foldS f s l).cost := fun l s => by cases l <;> simp [foldS]
    have p := pos xs (f s z).val
    obtain ⟨w, h3, h4⟩ := turn hn hf hs h1 dom.1 (c := c) (by omega)
    obtain ⟨vs', vr, h5, h6, h7⟩ := turns hn hf hK ys xs (f s z).val w us (c + 1 + (f s z).cost) h3 h2 dom.2 (by omega)
    refine ⟨vs', vr, h5, h6, fun k => ?_⟩
    have := (h4 us k).trans (h7 k)
    rw [show c + 1 + (f s z).cost + ((foldS f (f s z).val xs).cost - 1) = c + ((foldS f s (z :: xs)).cost - 1) by omega] at this
    refine this.mono ?_
    rw [← Nat.mul_add]
    refine Nat.mul_le_mul_left _ ?_
    rw [show (foldS f s (z :: xs)).cost - 1 = 1 + (f s z).cost + ((foldS f (f s z).val xs).cost - 1) by omega, Nat.mul_add K, Nat.mul_add K]
    have := Nat.mul_le_mul_right (f s z).cost (show fK ≤ K by omega)
    omega

/-! ### The certificate -/

theorem prog_ev (hn : n ≤ σ.lim) (hf : (Fn σ fk fK A Z D).R n f vf) {K : ℕ} (hK : 2 * fk + 270 + fK ≤ K) {s : β} {zs : List α} {vs vz : V} (hs : A.R n s vs)
    (hz : Ty.listR Z n zs vz) (dom : Dom f D s zs) (hc : (foldS f s zs).cost ≤ n) :
    ∃ v, A.R n (foldS f s zs).val v ∧ Ev σ prog (pair vf (pair vs vz)) (pair v (int (foldS f s zs).cost)) (σ.W * (120 + K * (foldS f s zs).cost)) := by
  obtain ⟨vs', vr, h1, h2, h3⟩ := turns hn hf hK [] zs s vs vz 0 hs (by rwa [List.append_nil]) dom (by omega)
  cases (show vr = int 0 from h2)
  have pos : 1 ≤ (foldS f s zs).cost := by cases zs <;> simp [foldS]
  refine ⟨vs', h1, fun k => ?_⟩
  have i : Ev σ init (pair vf (pair vs vz)) (arg vf 0 vz vs) 40 :=
    (((Ev.quote _ _).both Ev.fst).both (((Ev.quote _ _).both (Ev.path [true, true] _ rfl)).both (Ev.path [true, false] _ rfl))).mono (by simp)
  obtain ⟨m, l, e⟩ := done_ev (σ := σ) vf vs' (0 + ((foldS f s zs).cost - 1)) (Setting.nat (by have := σ.lim_le; omega)) k
  rw [show 0 + ((foldS f s zs).cost - 1) + 1 = (foldS f s zs).cost by omega] at e
  refine (((Go.seq i k).trans (t' := 1) ⟨1, le_rfl, rfl⟩).trans ((h3 k).trans ⟨m, l, e⟩)).mono ?_
  have := Nat.mul_le_mul_left σ.W (Nat.mul_le_mul_left K (Nat.sub_le (foldS f s zs).cost 1))
  tb σ

variable {ρ cf cs cz : V} {kf ks kz K : ℕ}

/-- **The certificate**, for every function in two arguments. -/
theorem fold_cert [Free A] {s : β} {zs : List α} (h₁ : Cert σ n K ρ f cf (Fn σ fk fK A Z D) kf) (h₂ : Cert σ n K ρ s cs A ks) (h₃ : Cert σ n K ρ zs cz (Ty.list Z) kz)
    (hK : 2 * fk + 270 + fK ≤ K) (dom : Dom f D s zs) : Cert σ n K ρ (foldS f s zs) (seq (both cf (both cs cz)) prog) A.steps (kf + ks + kz + 130) := fun hn hc => by
  obtain ⟨vf, r1, e1⟩ := h₁.free hn
  obtain ⟨vs, r2, e2⟩ := h₂.free hn
  obtain ⟨vz, r3, e3⟩ := h₃.free hn
  obtain ⟨v, r, e⟩ := prog_ev hn r1 hK r2 r3 dom hc
  refine ⟨_, ⟨v, rfl, r⟩, ((e1.both (e2.both e3)).seq e).mono ?_⟩
  change _ ≤ σ.W * (_ + K * (foldS f s zs).cost)
  tb σ

end RangeLIS.Machine.Loop
