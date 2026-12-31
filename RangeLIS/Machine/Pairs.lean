import RangeLIS.Machine.ArrRules
import RangeLIS.StaticSort

/-!
# Functions that count their own steps: `ofPair (f x)`

Some older functions are pure: they return a value and a number of steps, and compute both with functions on whole lists. Each needs a program
`e'` in `Steps` that returns the same pair in at most `b (1 + number)` steps; then `repack` makes the rule for `ofPair (f x)`.
-/

set_option autoImplicit false

namespace RangeLIS.Machine

open Steps V

variable {σ : Setting} {n m K : ℕ} {ρ : V} {α β γ : Type} {A : Ty α} {B : Ty β} {ca cb cc : V} {ka kb kc : ℕ}

/-- The same machine, where more steps are counted. -/
def Setting.wide (σ : Setting) {r : ℕ} (h : σ.Slow (r + 1)) : Setting := { σ with
  lim := σ.lim * 2 ^ 8
  lim_pos := Nat.mul_pos σ.lim_pos (by decide)
  lim_le := (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))).trans h.lim }

theorem Setting.wide_slow {r : ℕ} (h : σ.Slow (r + 1)) : (σ.wide h).Slow r :=
  ⟨h.le, by change σ.lim * 2 ^ 8 * _ ≤ _; rw [mul_assoc, ← pow_add, show 8 + 8 * r = 8 * (r + 1) by ring]; exact h.lim⟩

theorem step_wide {r : ℕ} (h : σ.Slow (r + 1)) : step (σ.wide h) = step σ := by
  have h' : op (σ.wide h) = op σ := by funext o x; unfold op; rfl
  funext s
  unfold step
  rw [h']

theorem repack {r k b : ℕ} (h : σ.Slow (r + 1)) {e : Steps α} {e' : Steps (α × ℕ)} {c : V}
    (hc : Cert (σ.wide h) (σ.lim * 2 ^ 8) K ρ e' c (Ty.steps ((A.at n).prod (Ty.nat σ))) k) (val : e'.val = (e.val, e.cost))
    (cost : e'.cost ≤ b * (1 + e.cost)) (hb : b ≤ 2 ^ 7) {K' : ℕ} (hK : K * b ≤ K') :
    Cert σ n K' ρ e (seq c fst) (Ty.steps A) (k + K * b + 3) := fun hn hs => by
  have hs : e.cost ≤ n := hs
  have h0 := σ.lim_pos
  obtain ⟨_, ⟨_, rfl, x, y, rfl, h3, h4, _⟩, h5⟩ := hc le_rfl (cost.trans (by
    have := Nat.mul_le_mul hb (show 1 + e.cost ≤ 2 * σ.lim by omega)
    omega))
  rw [val] at h3 h4
  subst h4
  have h9 : Ev σ c ρ (pair (pair x (int e.cost)) (int e'.cost)) (σ.W * (k + K * e'.cost)) := by unfold Ev at *; rwa [step_wide] at h5
  refine ⟨_, ⟨x, rfl, h3⟩, (h9.seq Ev.fst).mono ?_⟩
  have h6 := Nat.mul_le_mul_left σ.W (Nat.mul_le_mul_left K cost)
  have h7 := Nat.mul_le_mul_left σ.W (Nat.mul_le_mul_right e.cost hK)
  have h8 := σ.one
  change _ ≤ σ.W * (k + K * b + 3 + K' * e.cost)
  rw [show K * (b * (1 + e.cost)) = K * b + K * b * e.cost by ring] at h6
  simp only [Nat.mul_add] at *
  omega

/-- A comparison that is given to a pass on a machine that counts more steps. -/
theorem cmp_wide {r k₁ K₁ : ℕ} (h : σ.Slow (r + 1)) {f : α → β → Bool} {v : V} (hn : n ≤ σ.lim)
    {D : α → β → Prop} (hf : (Ty.fn σ k₁ K₁ A (fun _ => True) fun a => Ty.fn σ k₁ K₁ B (D a) fun _ => Ty.bool).R n f v) :
    (Ty.fn (σ.wide h) k₁ K₁ (A.at n) (fun _ => True) fun a => Ty.fn (σ.wide h) k₁ K₁ (B.at n) (D a) fun _ => Ty.bool).R m f v := fun _ _ a u hu ha _ _ => by
  obtain ⟨w, h1, h2⟩ := hf n le_rfl a u hu ha hn (Nat.zero_le _)
  refine ⟨w, fun _ _ b u' hu' hb _ _ => ?_, by unfold Ev at *; rwa [step_wide]⟩
  obtain ⟨w', h3, h4⟩ := h1 n le_rfl b u' hu' hb hn (Nat.zero_le _)
  exact ⟨w', h3, by unfold Ev at *; rwa [step_wide]⟩

/-! ### Binary search: an exact equation -/

def P.RangeLIS.bsearch (p : ℕ → Bool) (lo hi : ℕ) : Steps ℕ := ofPair (_root_.RangeLIS.bsearch p lo hi)

@[cert_eqn] theorem bsearch_eqn (p : ℕ → Bool) (lo hi : ℕ) : P.RangeLIS.bsearch p lo hi =
    if lo < hi then
      if p ((lo + hi) / 2) then do tick; P.RangeLIS.bsearch p lo ((lo + hi) / 2)
      else do tick; P.RangeLIS.bsearch p ((lo + hi) / 2 + 1) hi
    else pure hi := by
  unfold P.RangeLIS.bsearch
  rw [_root_.RangeLIS.bsearch.eq_def]
  split_ifs <;> exact ext (by simp) (by simp; try omega)

/-! ### Merge sort -/

def mergeS (le : α → α → Bool) : List α → List α → Steps (List α)
  | [], ys => do tick; return ys
  | xs, [] => do tick; return xs
  | x :: xs, y :: ys => do
    tick
    if le x y then
      let r ← mergeS le xs (y :: ys)
      return x :: r
    else
      let r ← mergeS le (x :: xs) ys
      return y :: r

theorem mergeS_eq (le : α → α → Bool) (l l' : List α) : (mergeS le l l').val = List.merge l l' le ∧
    (mergeS le l l').cost ≤ l.length + l'.length + 1 := by
  fun_induction mergeS le l l' with
  | case1 ys => simp
  | case2 xs h => simp
  | case3 x xs y ys ih ih' =>
    simp only [List.length_cons] at *
    simp only [List.merge, val_bind, cost_bind, val_ite, cost_ite, cost_tick, val_pure, cost_pure]
    split_ifs
    · exact ⟨by rw [ih.1], by omega⟩
    · exact ⟨by rw [ih'.1], by omega⟩

def msortP (le : α → α → Bool) : ℕ → List α → Steps (List α × ℕ)
  | 0, L => do tick; return (L, 1)
  | fuel + 1, L => do
    tick
    let n ← lenL L
    if n ≤ 1 then return (L, 1)
    else
      let x ← takeL (n / 2) L
      let y ← dropL (n / 2) L
      let a ← msortP le fuel x
      let b ← msortP le fuel y
      let m ← mergeS le a.1 b.1
      return (m, a.2 + b.2 + 3 * n + 1)

theorem msort_length (le : α → α → Bool) (fuel : ℕ) : ∀ L : List α, (msort le fuel L).1.length = L.length := by
  induction fuel with
  | zero => exact fun L => rfl
  | succ f ih => intro L; simp only [msort]; split_ifs <;> simp [ih]; omega

theorem msortP_eq (le : α → α → Bool) (fuel : ℕ) : ∀ L : List α, (msortP le fuel L).val = msort le fuel L ∧
    (msortP le fuel L).cost ≤ 5 * (msort le fuel L).2 := by
  induction fuel with
  | zero => exact fun L => ⟨rfl, by simp [msortP, msort]⟩
  | succ f ih =>
    intro L
    by_cases h : L.length ≤ 1
    · simp [msortP, msort, h]; omega
    · obtain ⟨a1, a2⟩ := ih (L.take (L.length / 2))
      obtain ⟨b1, b2⟩ := ih (L.drop (L.length / 2))
      have h1 := (mergeS_eq le (msort le f (L.take (L.length / 2))).1 (msort le f (L.drop (L.length / 2))).1).2
      rw [msort_length, msort_length, List.length_take, List.length_drop] at h1
      simp only [msortP, msort, val_bind, cost_bind, val_lenL, h, ite_false, val_takeL, val_dropL, a1, b1, cost_tick, cost_lenL, cost_takeL,
        cost_dropL, val_pure, cost_pure, (mergeS_eq le _ _).1, true_and]
      omega

def P.RangeLIS.msort (le : α → α → Bool) (fuel : ℕ) (L : List α) : Steps (List α) := ofPair (_root_.RangeLIS.msort le fuel L)

end RangeLIS.Machine

translate RangeLIS.Machine.P.RangeLIS.bsearch RangeLIS.Machine.msortP

namespace RangeLIS.Machine

open C.RangeLIS.Machine Steps V

variable {σ : Setting} {n K : ℕ} {ρ : V} {α : Type} {A : Ty α} {ca cb cc : V} {ka kb kc : ℕ}

/-! ### No number is large -/

theorem bsearch_safe (σ : Setting) {p : ℕ → Bool} {D : ℕ → Prop} {B : ℕ} (hB : 2 * B ≤ 2 ^ (σ.L - 1)) (hD : ∀ i < B, D i) {lo hi : ℕ} (h : hi ≤ B) :
    C.RangeLIS.Machine.P.RangeLIS.bsearch.Safe σ p lo hi D := by
  refine ⟨fun _ hi => hi ≤ B, h, fun lo hi h => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> intros
  · small
  · exact hD _ (by omega)
  all_goals first | small | omega

theorem mergeS_safe (σ : Setting) {le : α → α → Bool} {D : α → α → Prop} {l l' : List α} (h : ∀ x ∈ l, ∀ y ∈ l', D x y) :
    mergeS.Safe σ α le l l' D := by
  refine ⟨fun l l' => ∀ x ∈ l, ∀ y ∈ l', D x y, h, fun l l' h => ⟨?_, ?_, ?_⟩⟩
  · rintro x xs rfl y ys rfl; exact h x List.mem_cons_self y List.mem_cons_self
  · rintro x xs rfl y ys rfl _ a ha b hb; exact h a (List.mem_cons_of_mem _ ha) b hb
  · rintro x xs rfl y ys rfl _ a ha b hb; exact h a ha b (List.mem_cons_of_mem _ hb)

theorem msortP_safe (σ : Setting) {le : α → α → Bool} {D : α → α → Prop} : ∀ {f : ℕ} {l : List α}, (∀ x ∈ l, ∀ y ∈ l, D x y) →
    (_root_.RangeLIS.msort le f l).2 ≤ 2 ^ (σ.L - 1) → msortP.Safe σ α le f l D := fun {f l} h h' => by
  refine ⟨fun f l => (∀ x ∈ l, ∀ y ∈ l, D x y) ∧ (_root_.RangeLIS.msort le f l).2 ≤ 2 ^ (σ.L - 1), ⟨h, h'⟩, fun f l ⟨h, h'⟩ => ?_⟩
  clear * - h h'
  have len : ∀ {g}, f = g + 1 → l.length ≤ 2 ^ (σ.L - 1) := by
    rintro g rfl
    simp only [msort] at h'
    split_ifs at h' <;> omega
  have cost : ∀ {g}, f = g + 1 → ¬l.length ≤ 1 → (_root_.RangeLIS.msort le g (l.take (l.length / 2))).2 +
      (_root_.RangeLIS.msort le g (l.drop (l.length / 2))).2 + 3 * l.length + 1 ≤ 2 ^ (σ.L - 1) := by
    rintro g rfl h1
    simp only [msort, h1, ite_false] at h'
    exact h'
  have mem : ∀ {g} {l' : List α} {x}, x ∈ (msortP le g l').val.1 → x ∈ l' := fun {g l' x} hx => by
    rw [(msortP_eq le g l').1] at hx; exact (msort_perm le g l').subset hx
  simp only [val_lenL, val_takeL, val_dropL, (msortP_eq le _ _).1] at mem ⊢
  repeat' apply And.intro
  all_goals intros; subst_vars
  all_goals first
    | exact lenL_safe σ (len rfl)
    | exact mergeS_safe σ fun x hx y hy => h x (List.mem_of_mem_take (mem hx)) y (List.mem_of_mem_drop (mem hy))
    | exact ⟨fun x hx y hy => h x (List.mem_of_mem_take hx) y (List.mem_of_mem_take hy), by have := cost rfl (by assumption); omega⟩
    | exact ⟨fun x hx y hy => h x (List.mem_of_mem_drop hx) y (List.mem_of_mem_drop hy), by have := cost rfl (by assumption); omega⟩
    | (have := cost rfl (by assumption); small)

@[cert] theorem msortRule [Free A] (slow : σ.Slow 1) {le : α → α → Bool} {f : ℕ} {l : List α} {k₁ K₁ : ℕ} {D : α → α → Prop}
    (h1 : Cert σ n K ρ le ca (Ty.fn σ k₁ K₁ A (fun _ => True) fun a => Ty.fn σ k₁ K₁ A (D a) fun _ => Ty.bool) ka) (h2 : Cert σ n K ρ f cb (Ty.nat σ) kb)
    (h3 : Cert σ n K ρ l cc (Ty.list A) kc) (hK : msortP.req (le_fk := k₁) (le_fK := K₁) * 5 ≤ K)
    (hD : ∀ x ∈ l, ∀ y ∈ l, D x y) : Cert σ n K ρ (P.RangeLIS.msort le f l) (seq (both ca (both cb cc)) (seq (seq args3 msortP.code) fst)) (Ty.steps (Ty.list A))
      (ka + kb + kc + (msortP.k + msortP.req (le_fk := k₁) (le_fK := K₁) * 5 + 60)) := fun hn hc => by
  obtain ⟨v₁, r1, e1⟩ := h1.free hn
  obtain ⟨v₂, r2, e2⟩ := h2.free hn
  obtain ⟨v₃, r3, e3⟩ := h3.free hn
  have cert := msortP.cert (σ := σ.wide (r := 0) slow) le f l (α_ty := A.at n) (K := msortP.req (le_fk := k₁) (le_fK := K₁)) (n := σ.lim * 2 ^ 8)
    (ρ := pair v₁ (pair v₂ v₃)) (at_ (m := σ.lim * 2 ^ 8) (cmp_wide slow hn r1) [false] rfl rfl)
    (at_ (m := σ.lim * 2 ^ 8) (A := Ty.nat σ) r2 [true, false] rfl rfl)
    (at_ (m := σ.lim * 2 ^ 8) (A := Ty.list (A.at n)) (list_at l v₃ r3) [true, true] rfl rfl) le_rfl
    (msortP_safe _ hD ((show _ ≤ σ.lim from (show (P.RangeLIS.msort le f l).cost ≤ n from hc).trans hn).trans σ.lim_le))
  have cert' : Cert _ _ _ _ _ _ (Ty.steps (((Ty.list A).at n).prod (Ty.nat σ))) _ := fun a b => by
    obtain ⟨_, ⟨_, rfl, u, w, rfl, h, h'⟩, e⟩ := cert a b
    exact ⟨_, ⟨_, rfl, u, w, rfl, list_of _ _ h, h'⟩, e⟩
  obtain ⟨val, cost⟩ := msortP_eq le f l
  obtain ⟨w, h6, e4⟩ := repack (e := P.RangeLIS.msort le f l) (b := 5) slow cert' val (cost.trans (Nat.mul_le_mul_left 5 (Nat.le_add_left _ _))) (by decide) hK hn hc
  refine ⟨w, h6, ((e1.both (e2.both e3)).seq e4).mono ?_⟩
  simp only [List.length_cons, List.length_nil]
  generalize msortP.k = k at *
  generalize msortP.req = r at *
  tb σ

end RangeLIS.Machine
