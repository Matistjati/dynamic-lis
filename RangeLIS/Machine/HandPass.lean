import RangeLIS.Machine.Shared
import RangeLIS.Charges.Static

/-!
# Hand-counted functions, 1: exact passes over lists

A program for `ofPair (f x)` must return the count that was written by hand, exactly (`Ty.steps`). Most of these counts are met exactly by programs made of
the passes below. Each takes one step for each element of its list and none for the empty list, so that no `+ 1` has to be explained.
`meter m` runs `m` and returns also the number of its steps. `pow2 d` is `2 ^ d`, which is free in the cost model.
-/

set_option autoImplicit false
set_option linter.unusedVariables false

namespace RangeLIS.Machine.Hand

open Steps

variable {α β : Type}

def lenE : List α → Steps ℕ
  | [] => return 0
  | _ :: l => do tick; let r ← lenE l; return r + 1

def mapE (f : α → β) : List α → Steps (List β)
  | [] => return []
  | x :: l => do tick; let r ← mapE f l; return f x :: r

/-- Reads a list for nothing. -/
def walkE : List α → Steps Unit
  | [] => return ()
  | _ :: l => do tick; walkE l

/-- The elements with `p` and those without. -/
def partE (p : α → Bool) : List α → Steps (List α × List α)
  | [] => return ([], [])
  | x :: l => do tick; let r ← partE p l; return if p x then (x :: r.1, r.2) else (r.1, x :: r.2)

/-- The first `k` elements and the others. -/
def splitE : ℕ → List α → Steps (List α × List α)
  | _, [] => return ([], [])
  | 0, x :: l => do tick; let r ← splitE 0 l; return ([], x :: r.2)
  | k + 1, x :: l => do tick; let r ← splitE k l; return (x :: r.1, r.2)

def revE : List α → List α → Steps (List α)
  | [], acc => return acc
  | x :: l, acc => do tick; revE l (x :: acc)

def zipE : List α → ℕ → Steps (List (α × ℕ))
  | [], _ => return []
  | x :: l, k => do tick; let r ← zipE l (k + 1); return (x, k) :: r

def fmapE (f : α → Option β) : List α → Steps (List β)
  | [] => return []
  | x :: l => do
    tick
    let r ← fmapE f l
    return match f x with
      | some y => y :: r
      | none => r

/-- Reads the whole list. -/
def findE (p : α → Bool) : List α → Steps (Option α)
  | [] => return none
  | x :: l => do tick; let r ← findE p l; return if p x then some x else r

/-- Reads both lists to the end. -/
def mergeE (le : α → α → Bool) : List α → List α → Steps (List α)
  | [], [] => return []
  | [], y :: ys => do tick; let r ← mergeE le [] ys; return y :: r
  | x :: xs, [] => do tick; let r ← mergeE le xs []; return x :: r
  | x :: xs, y :: ys => do
    tick
    if le x y then
      let r ← mergeE le xs (y :: ys)
      return x :: r
    else
      let r ← mergeE le (x :: xs) ys
      return y :: r
termination_by xs ys => xs.length + ys.length

/-- `k` steps for nothing. -/
def padE : ℕ → Steps Unit
  | 0 => return ()
  | k + 1 => do tick; padE k

/-- Runs `m`; returns also the number of steps that `m` has paid. -/
def meter (m : Steps α) : Steps (α × ℕ) := ⟨(m.val, m.cost), m.cost⟩

def pow2 (d : ℕ) : ℕ := 2 ^ d

/-! ### Values and steps -/

@[simp] theorem lenE_val (l : List α) : (lenE l).val = l.length := by induction l <;> simp_all [lenE]
@[simp] theorem lenE_cost (l : List α) : (lenE l).cost = l.length := by induction l <;> simp_all [lenE]; omega
@[simp] theorem walkE_cost (l : List α) : (walkE l).cost = l.length := by induction l <;> simp_all [walkE]; omega
@[simp] theorem mapE_val (f : α → β) (l : List α) : (mapE f l).val = l.map f := by induction l <;> simp_all [mapE]
@[simp] theorem mapE_cost (f : α → β) (l : List α) : (mapE f l).cost = l.length := by induction l <;> simp_all [mapE]; omega

@[simp] theorem partE_val (p : α → Bool) (l : List α) : (partE p l).val = (l.filter p, l.filter fun x => !p x) := by
  induction l with
  | nil => rfl
  | cons x l ih => cases h : p x <;> simp [partE, ih, h]

@[simp] theorem partE_cost (p : α → Bool) (l : List α) : (partE p l).cost = l.length := by induction l <;> simp_all [partE]; omega

@[simp] theorem splitE_val (k : ℕ) (l : List α) : (splitE k l).val = (l.take k, l.drop k) := by
  induction l generalizing k with
  | nil => simp [splitE]
  | cons x l ih => cases k <;> simp [splitE, ih]

@[simp] theorem splitE_cost (k : ℕ) (l : List α) : (splitE k l).cost = l.length := by
  induction l generalizing k with
  | nil => simp [splitE]
  | cons x l ih => cases k <;> simp [splitE, ih] <;> omega

@[simp] theorem revE_val (l acc : List α) : (revE l acc).val = l.reverse ++ acc := by induction l generalizing acc <;> simp_all [revE]
@[simp] theorem revE_cost (l acc : List α) : (revE l acc).cost = l.length := by induction l generalizing acc <;> simp_all [revE]; omega
@[simp] theorem zipE_val (l : List α) (k : ℕ) : (zipE l k).val = l.zipIdx k := by induction l generalizing k <;> simp_all [zipE]
@[simp] theorem zipE_cost (l : List α) (k : ℕ) : (zipE l k).cost = l.length := by induction l generalizing k <;> simp_all [zipE]; omega

@[simp] theorem fmapE_val (f : α → Option β) (l : List α) : (fmapE f l).val = l.filterMap f := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [fmapE, val_bind, val_pure, ih, List.filterMap_cons]; cases f x <;> rfl

@[simp] theorem fmapE_cost (f : α → Option β) (l : List α) : (fmapE f l).cost = l.length := by induction l <;> simp_all [fmapE]; omega

@[simp] theorem findE_val (p : α → Bool) (l : List α) : (findE p l).val = l.find? p := by
  induction l with
  | nil => rfl
  | cons x l ih => cases h : p x <;> simp [findE, ih, h]

@[simp] theorem findE_cost (p : α → Bool) (l : List α) : (findE p l).cost = l.length := by induction l <;> simp_all [findE]; omega

theorem mergeE_spec (le : α → α → Bool) (l l' : List α) : (mergeE le l l').val = List.merge l l' le ∧ (mergeE le l l').cost = l.length + l'.length := by
  fun_induction mergeE le l l' with
  | case1 => simp
  | case2 y ys ih =>
    obtain ⟨h, h'⟩ := ih
    simp only [List.length_nil, List.length_cons, List.nil_merge] at h h' ⊢
    exact ⟨by simp [h], by simp [h']; omega⟩
  | case3 x xs ih =>
    obtain ⟨h, h'⟩ := ih
    simp only [List.length_nil, List.length_cons, List.merge_right] at h h' ⊢
    exact ⟨by simp [h], by simp [h']; omega⟩
  | case4 x xs y ys ih ih' =>
    simp only [List.length_cons] at ih ih' ⊢
    by_cases h : le x y
    · simp [h, ih.1, ih.2]; omega
    · simp [h, ih'.1, ih'.2]; omega

@[simp] theorem mergeE_val (le : α → α → Bool) (l l' : List α) : (mergeE le l l').val = List.merge l l' le := (mergeE_spec le l l').1
@[simp] theorem mergeE_cost (le : α → α → Bool) (l l' : List α) : (mergeE le l l').cost = l.length + l'.length := (mergeE_spec le l l').2

@[simp] theorem padE_cost (k : ℕ) : (padE k).cost = k := by induction k <;> simp_all [padE]; omega
@[simp] theorem meter_val (m : Steps α) : (meter m).val = (m.val, m.cost) := rfl
@[simp] theorem meter_cost (m : Steps α) : (meter m).cost = m.cost := rfl

end RangeLIS.Machine.Hand

translate RangeLIS.Machine.Hand.lenE RangeLIS.Machine.Hand.mapE RangeLIS.Machine.Hand.partE RangeLIS.Machine.Hand.splitE RangeLIS.Machine.Hand.revE
  RangeLIS.Machine.Hand.zipE RangeLIS.Machine.Hand.fmapE RangeLIS.Machine.Hand.findE RangeLIS.Machine.Hand.mergeE RangeLIS.Machine.Hand.padE
  RangeLIS.Machine.Hand.walkE RangeLIS.Charges.pow2S

namespace RangeLIS.Machine.Hand

open Steps V RangeLIS.Machine C.RangeLIS.Machine.Hand

/-- The number is at most the largest budget of the machine, so it fits. All conditions below speak of numbers in this form; how large the budget may
be is said only in `Basic.lean`. -/
def Tiny (σ : Setting) (a : ℕ) : Prop := a ≤ σ.fast.lim

/-- As `Tiny`, or every number fits. The second case is for jobs that are stopped before their end: about them nothing is known in `σ`, and they are looked at in a setting without a largest number.
On a machine of the statement some number does not fit, and then this is `Tiny` (`small_iff`). -/
def Small (σ : Setting) (a : ℕ) : Prop := Tiny σ a ∨ ∀ z : ℤ, σ.fits z = true

theorem Tiny.small {σ : Setting} {a : ℕ} (h : Tiny σ a) : Small σ a := Or.inl h
theorem Tiny.mono {σ : Setting} {a b : ℕ} (h : Tiny σ b) (le : a ≤ b) : Tiny σ a := le.trans h
theorem Tiny.fits {σ : Setting} {a : ℕ} (h : Tiny σ a) : σ.fits a := Setting.nat h
theorem Tiny.fits' {σ : Setting} {a b : ℕ} (h : Tiny σ b) (le : a ≤ b) : σ.fits a := (h.mono le).fits
theorem Tiny.of_lim {σ : Setting} {a : ℕ} (h : a ≤ σ.lim) : Tiny σ a := h.trans σ.lim_le
theorem small_iff {σ : Setting} {a : ℕ} {z : ℤ} (hz : σ.fits z = false) : Small σ a ↔ Tiny σ a := or_iff_left fun h => by simp [h z] at hz
theorem Small.mono {σ : Setting} {a b : ℕ} (h : Small σ b) (le : a ≤ b) : Small σ a := h.imp (fun h => h.mono le) id
theorem Small.fits {σ : Setting} {a : ℕ} (h : Small σ a) : σ.fits a := h.elim Tiny.fits fun h => h _
theorem Small.fits' {σ : Setting} {a b : ℕ} (h : Small σ b) (le : a ≤ b) : σ.fits a := (h.mono le).fits
theorem Small.fitsInt {σ : Setting} {a : ℕ} {z : ℤ} (h : Small σ a) (le : z.natAbs ≤ a) : σ.fits z := h.elim (fun h => σ.small _ (le.trans h)) fun h => h _
theorem Small.of_lim {σ : Setting} {a : ℕ} (h : a ≤ σ.lim) : Small σ a := (Tiny.of_lim h).small

/-! ### What the passes need: the numbers that they make fit, and the function is only called on elements of the list -/

variable {α β : Type} (σ : Setting)

theorem lenE_safe {l : List α} (h : Small σ l.length) : lenE.Safe σ α l :=
  ⟨fun l => Small σ l.length, h, fun l h => ⟨fun x xs e => by subst e; exact h.mono (by simp), fun x xs e y ey => by subst e ey; exact h.fits' (by simp)⟩⟩

theorem mapE_safe {f : α → β} {l : List α} {D : α → Prop} (h : ∀ x ∈ l, D x) : mapE.Safe σ α β f l D :=
  ⟨fun l => ∀ x ∈ l, D x, h, fun l h => ⟨fun x xs e y hy => h y (e ▸ List.mem_cons_of_mem _ hy), fun x xs e => h x (e ▸ List.mem_cons_self)⟩⟩

theorem partE_safe {p : α → Bool} {l : List α} {D : α → Prop} (h : ∀ x ∈ l, D x) : partE.Safe σ α p l D :=
  ⟨fun l => ∀ x ∈ l, D x, h, fun l h => ⟨fun x xs e y hy => h y (e ▸ List.mem_cons_of_mem _ hy), fun x xs e => h x (e ▸ List.mem_cons_self)⟩⟩

theorem fmapE_safe {f : α → Option β} {l : List α} {D : α → Prop} (h : ∀ x ∈ l, D x) : fmapE.Safe σ α β f l D :=
  ⟨fun l => ∀ x ∈ l, D x, h, fun l h => ⟨fun x xs e y hy => h y (e ▸ List.mem_cons_of_mem _ hy), fun x xs e => h x (e ▸ List.mem_cons_self)⟩⟩

theorem findE_safe {p : α → Bool} {l : List α} {D : α → Prop} (h : ∀ x ∈ l, D x) : findE.Safe σ α p l D :=
  ⟨fun l => ∀ x ∈ l, D x, h, fun l h => ⟨fun x xs e y hy => h y (e ▸ List.mem_cons_of_mem _ hy), fun x xs e => h x (e ▸ List.mem_cons_self)⟩⟩

theorem zipE_safe {l : List α} {k : ℕ} (h : Small σ (k + l.length)) : zipE.Safe σ α l k := by
  refine ⟨fun l k => Small σ (k + l.length), h, fun l k h => ⟨?_, ?_⟩⟩
  all_goals rintro x xs rfl; simp only [List.length_cons] at h; first | exact h.mono (by omega) | exact h.fits' (by omega)

theorem mergeE_safe {le : α → α → Bool} {D : α → α → Prop} {l l' : List α} (h : ∀ x ∈ l, ∀ y ∈ l', D x y) : mergeE.Safe σ α le l l' D := by
  refine ⟨fun l l' => ∀ x ∈ l, ∀ y ∈ l', D x y, h, fun l l' h => ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> subst_vars <;> intros <;> first
    | exact h _ List.mem_cons_self _ List.mem_cons_self
    | exact h _ (by simp_all) _ (by simp_all)

theorem pow2S_safe {d : ℕ} (h : Tiny σ (2 ^ d)) : C.RangeLIS.Charges.pow2S.Safe σ d := by
  refine ⟨fun d => Tiny σ (2 ^ d), h, fun d h => ⟨?_, ?_⟩⟩
  · rintro x rfl; exact h.mono (by rw [pow_succ]; omega)
  · rintro x rfl _ rfl; rw [Charges.pow2S_val]; exact h.fits' (by rw [pow_succ]; omega)

/-! ### Two rules: `meter` and `pow2` -/

variable {σ} {n K : ℕ} {ρ : V} {ca : V} {ka : ℕ} {A : Ty α}

/-- From `(a, c)` to `((a, c), c)`. -/
@[cert] theorem meterRule {m : Steps α} (h : Cert σ n K ρ m ca (Ty.steps A) ka) :
    Cert σ n K ρ (meter m) (seq ca (both ident snd)) (Ty.steps (A.prod (Ty.nat σ))) (ka + 7) := fun hn hc => by
  have hc : m.cost ≤ n := hc
  obtain ⟨_, ⟨v, rfl, h1⟩, h2⟩ := h hn hc
  refine ⟨_, ⟨_, rfl, v, _, rfl, h1, rfl, σ.lim_fits (hc.trans hn)⟩, (h2.seq (Ev.ident.both Ev.snd)).mono ?_⟩
  change σ.W * (ka + K * m.cost) + (1 + 1 + 3) + 2 ≤ σ.W * (ka + 7 + K * m.cost)
  have := σ.one
  simp only [Nat.mul_add]
  omega

/-- `2 ^ d` in the time of a constant number of steps: `d` is at most `2 L`. -/
@[cert] theorem pow2Rule {d : ℕ} (slow : σ.Slow 1) (h : Cert σ n K ρ d ca (Ty.nat σ) ka) (small : Tiny σ (2 ^ d)) :
    Cert σ n K ρ (pow2 d) (seq ca (seq (seq (path []) C.RangeLIS.Charges.pow2S.code) Machine.fst)) (Ty.nat σ)
      (ka + (C.RangeLIS.Charges.pow2S.k + C.RangeLIS.Charges.pow2S.req * 3 + 60)) := Cert.of_free fun hn => by
  obtain ⟨v, h1, e1⟩ := h.free hn
  have hd : d ≤ σ.L - 1 := (Nat.pow_le_pow_iff_right (by norm_num)).1 (le_trans small σ.fast.lim_le)
  have hc : (Charges.pow2S d).cost ≤ σ.L - 1 + 1 := by rw [Charges.pow2S_cost]; omega
  have cert : Cert σ.fast σ.fast.lim C.RangeLIS.Charges.pow2S.req v (Charges.pow2S d) _ (Ty.steps (Ty.nat σ.fast)) _ :=
    C.RangeLIS.Charges.pow2S.cert d (at_ (m := σ.fast.lim) (A := Ty.nat σ.fast) h1 [] rfl rfl) le_rfl (pow2S_safe σ.fast small)
  have cert' : Cert σ.fast _ _ _ (Charges.pow2S d) _ (Ty.steps ((Ty.nat σ).at n)) _ := fun x y => by
    obtain ⟨_, ⟨w, rfl, h⟩, e⟩ := cert x y
    exact ⟨_, ⟨w, rfl, h⟩, e⟩
  obtain ⟨w, h6, e4⟩ := absorb cert' (hc.trans (pow_big σ)) (b := 3) (s := 0) (by have := σ.pos; have := slow.le; omega) (Charges.pow2S_val d)
  refine ⟨w, h6, (e1.seq e4).mono ?_⟩
  simp only [List.length_nil]
  generalize C.RangeLIS.Charges.pow2S.k = k at *
  generalize C.RangeLIS.Charges.pow2S.req = r at *
  tb σ

end RangeLIS.Machine.Hand
