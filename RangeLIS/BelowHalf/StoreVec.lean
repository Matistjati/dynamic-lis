module

public import RangeLIS.BelowHalf.StoreCost

/-!
# Part 3, stores: the lazy store is correct and cheap: `vecGood`

* `Vec.Is mins f lo hi v F`: the store `v` on `lo … hi`, started from `f`, stands for `F`; with `mins`, its nodes know their least values.
* **`vecGood`**: with `L = lg n`, a reading takes at most `L + 3 + κ` steps, a change `(4 L + 5)(2 κ + 1)`, a minimum `(4 L + 9)(κ + 1)`, the first or last
  place with a value at most `c` that times `L`. `start` takes `L + 1`.
* `IsFirst.zero`, `IsLast.zero`: for a function that is never negative these are the first and the last zero.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Store

open Steps DynLIS.CubeBlock
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (mid mid_le halves wide wide_spec first last Up Down first_iff last_iff first_range last_range first_cost_le last_cost_le Cheap)

variable {f F : ℤ → ℤ} {l h c lo hi : ℤ} {C : Cold} {κ n : ℕ} {mins : Prop} {v : Vec}

/-! ### First and last places -/

theorem IsFirst.zero {o : Option ℤ} (H : IsFirst f l h 0 o) (hf : ∀ i, l ≤ i → i ≤ h → 0 ≤ f i) :
    (∀ i ∈ o, (l ≤ i ∧ i ≤ h ∧ f i = 0) ∧ ∀ j, l ≤ j → j < i → f j ≠ 0) ∧ (o = none ↔ ∀ i, l ≤ i → i ≤ h → f i ≠ 0) := by
  cases o with
  | none => exact ⟨by simp, by simpa using fun i h1 h2 => (H i h1 h2).ne'⟩
  | some i =>
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := H
    have h5 : f i = 0 := le_antisymm h3 (hf i h1 h2)
    refine ⟨fun j hj => ?_, by simpa using ⟨i, h1, h2, h5⟩⟩
    obtain rfl := Option.some.inj hj
    exact ⟨⟨h1, h2, h5⟩, fun j j1 j2 => (h4 j j1 j2).ne'⟩

theorem IsLast.zero {o : Option ℤ} (H : IsLast f l h 0 o) (hf : ∀ i, l ≤ i → i ≤ h → 0 ≤ f i) :
    (∀ i ∈ o, (l ≤ i ∧ i ≤ h ∧ f i = 0) ∧ ∀ j, i < j → j ≤ h → f j ≠ 0) ∧ (o = none ↔ ∀ i, l ≤ i → i ≤ h → f i ≠ 0) := by
  cases o with
  | none => exact ⟨by simp, by simpa using fun i h1 h2 => (H i h1 h2).ne'⟩
  | some i =>
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := H
    have h5 : f i = 0 := le_antisymm h3 (hf i h1 h2)
    refine ⟨fun j hj => ?_, by simpa using ⟨i, h1, h2, h5⟩⟩
    obtain rfl := Option.some.inj hj
    exact ⟨⟨h1, h2, h5⟩, fun j j1 j2 => (h4 j j1 j2).ne'⟩

/-! ### The store -/

namespace Vec

/-- The store `v` on `lo … hi`, started from the function `f`, stands for `F`. -/
structure Is (mins : Prop) (f : ℤ → ℤ) (lo hi : ℤ) (v : Vec) (F : ℤ → ℤ) : Prop where
  lo_eq : v.lo = lo
  hi_eq : v.hi = hi
  wide : hi + 1 - lo ≤ 2 ^ v.d
  small : ∀ n : ℕ, hi - lo ≤ n → v.d ≤ lg n + 1
  dep : v.t.dep ≤ v.d + 1
  val : ∀ i, lo ≤ i → i ≤ hi → v.t.val f lo (hi + 1) i = F i
  right : mins → v.t.Right f lo (hi + 1)

theorem start_is (hlo : lo ≤ hi) : Is mins f lo hi (start lo hi).val f := by
  obtain ⟨h1, h2, h3, -⟩ := wide_spec (hi - lo).toNat
  refine ⟨rfl, rfl, ?_, fun n hn => ?_, Nat.zero_le _, fun i _ _ => rfl, fun _ => trivial⟩
  · simp only [start, val_bind, val_pure]; omega
  · exact h3.trans (Nat.succ_le_succ (K3.lg_mono (by omega)))

theorem start_cost (hlo : lo ≤ hi) (hn : hi - lo ≤ n) : (start lo hi).cost ≤ lg n + 1 := by
  obtain ⟨-, -, -, h4⟩ := wide_spec (hi - lo).toNat
  have := K3.lg_mono (show (hi - lo).toNat ≤ n by omega)
  simp only [start, cost_bind, cost_pure]; omega

theorem get_spec (hC : C.Reads κ lo hi f) (H : Is mins f lo hi v F) (hn : hi - lo ≤ n) {i : ℤ} (h1 : lo ≤ i) (h2 : i ≤ hi) :
    (v.get C i).val = F i ∧ (v.get C i).cost ≤ lg n + 3 + κ := by
  have hd := H.small n hn; have ht := H.dep
  have := Node.read_cost (hC.cost i h1 h2) v.t lo (hi + 1)
  refine ⟨?_, ?_⟩
  · rw [← H.val i h1 h2, get, H.lo_eq, H.hi_eq]; exact Node.read_val (hC.val i h1 h2) _ _ _
  · rw [get, H.lo_eq, H.hi_eq]; omega

/-- Both kinds of change. -/
theorem edit_is (hM : mins → C.Mins lo hi f) (H : Is mins f lo hi v F) (hlo : lo ≤ hi) (set : Bool) (l h c : ℤ) :
    Is mins f lo hi ⟨v.lo, v.hi, v.d, (v.t.edit C set l h v.d c v.lo (v.hi + 1)).val⟩
      fun i => if l ≤ i ∧ i ≤ h then (if set then c else F i + c) else F i := by
  refine ⟨H.lo_eq, H.hi_eq, H.wide, H.small, Node.edit_dep set l h v.d c _ _ _ H.dep, fun i h1 h2 => ?_, fun hm => ?_⟩
  · rw [H.lo_eq, H.hi_eq, Node.edit_val set l h v.d c lo (hi + 1) v.t H.wide h1 (by omega), H.val i h1 h2]
  · rw [H.lo_eq, H.hi_eq]; exact Node.edit_right (hM hm) set l h v.d c lo (hi + 1) v.t (H.right hm) le_rfl (by omega) le_rfl

theorem edit_steps (hC : C.Reads κ lo hi f) (H : Is mins f lo hi v F) (hlo : lo ≤ hi) (hn : hi - lo ≤ n) (set : Bool) (l h c : ℤ) :
    (v.t.edit C set l h v.d c v.lo (v.hi + 1)).cost ≤ (4 * lg n + 5) * (2 * κ + 1) := by
  rw [H.lo_eq, H.hi_eq]
  exact (Node.edit_cost hC set v.d c v.t le_rfl (by omega) le_rfl).trans (Nat.mul_le_mul_right _ (by have := H.small n hn; omega))

theorem least_spec (hC : C.Reads κ lo hi f) (hM : C.Mins lo hi f) (hm : mins) (H : Is mins f lo hi v F) (hn : hi - lo ≤ n) (h1 : lo ≤ l) (h2 : l ≤ h)
    (h3 : h ≤ hi) : IsLow F l h (v.least C l h).val ∧ (v.least C l h).cost ≤ (4 * lg n + 9) * (κ + 1) := by
  rw [least, H.lo_eq, H.hi_eq]
  constructor
  · have := Node.low_val hM l h v.t lo (hi + 1) (H.right hm) le_rfl le_rfl (by omega)
    rw [max_eq_left h1, add_sub_cancel_right, min_eq_left h3] at this
    exact this.congr fun i i1 i2 => (H.val i (by omega) (by omega)).symm
  · exact (Node.low_cost hC v.t lo (hi + 1) le_rfl le_rfl (by omega) h2 (by omega) (by omega)).trans
      (Nat.mul_le_mul_right _ (by have := H.small n hn; have := H.dep; omega))

theorem firstLe_spec (hC : C.Reads κ lo hi f) (hM : C.Mins lo hi f) (hm : mins) (H : Is mins f lo hi v F) (hn : hi - lo ≤ n) (h1 : lo ≤ l)
    (h3 : h ≤ hi) (c : ℤ) : IsFirst F l h c (v.firstLe C l h c).val ∧ (v.firstLe C l h c).cost ≤ lg n * ((4 * lg n + 9) * (κ + 1) + 1) + 1 := by
  have low := fun i (i1 : l ≤ i) (i2 : i ≤ h) => least_spec (n := n) hC hM hm H hn h1 (show l ≤ i from i1) (show i ≤ hi by omega) (l := l) (h := i)
  have up : Up l h fun i => do let m ← v.least C l i; return decide (m ≤ c) := fun i j i1 i2 i3 hi => by
    simp only [val_bind, val_pure, decide_eq_true_eq] at hi ⊢
    obtain ⟨x, x1, x2, x3⟩ := (low i i1 (by omega)).1.1
    exact ((low j (by omega) i3).1.2 x x1 (by omega)).trans (by omega)
  have key := fun i i1 i2 => first_iff up (i := i) i1 i2
  simp only [val_bind, val_pure, decide_eq_true_eq] at key
  constructor
  · simp only [firstLe, val_bind, val_pure]
    generalize hr : (first l h fun i => do let m ← v.least C l i; return decide (m ≤ c)).val = r at key
    by_cases hl : l ≤ h
    · have := first_range (fun i => do let m ← v.least C l i; return decide (m ≤ c)) (show l ≤ h + 1 by omega)
      rw [hr] at this
      have small : ∀ j, l ≤ j → j ≤ h → j < r → c < F j := fun j j1 j2 j3 => by
        by_contra hc
        have := (key j j1 j2).1 (((low j j1 j2).1.2 j j1 le_rfl).trans (by omega)); omega
      split_ifs with hrh
      · refine ⟨⟨this.1, hrh, ?_⟩, fun j j1 j2 => small j j1 (by omega) j2⟩
        obtain ⟨x, x1, x2, x3⟩ := (low r this.1 hrh).1.1
        have e : x = r := by
          by_contra hx
          have := small x x1 (by omega) (by omega)
          have := (key r (by omega) hrh).2 le_rfl; omega
        have := (key r (by omega) hrh).2 le_rfl
        rw [e] at x3; omega
      · exact fun j j1 j2 => small j j1 j2 (by omega)
    · rw [K3.first_empty _ (by omega)] at hr
      rw [ite_eq_right (by omega)]
      exact fun j j1 j2 => by omega
  · simp only [firstLe, cost_bind, cost_pure, add_zero]
    refine first_cost_le (by omega) fun i i1 i2 => ?_
    simpa using (low i i1 i2).2

theorem lastLe_spec (hC : C.Reads κ lo hi f) (hM : C.Mins lo hi f) (hm : mins) (H : Is mins f lo hi v F) (hn : hi - lo ≤ n) (h1 : lo ≤ l)
    (h3 : h ≤ hi) (c : ℤ) : IsLast F l h c (v.lastLe C l h c).val ∧ (v.lastLe C l h c).cost ≤ lg n * ((4 * lg n + 9) * (κ + 1) + 1) + 1 := by
  have low := fun i (i1 : l ≤ i) (i2 : i ≤ h) => least_spec (n := n) hC hM hm H hn (show lo ≤ i by omega) (show i ≤ h from i2) h3 (l := i) (h := h)
  have down : Down l h fun i => do let m ← v.least C i h; return decide (m ≤ c) := fun i j i1 i2 i3 hj => by
    simp only [val_bind, val_pure, decide_eq_true_eq] at hj ⊢
    obtain ⟨x, x1, x2, x3⟩ := (low j (by omega) i3).1.1
    exact ((low i i1 (by omega)).1.2 x (by omega) x2).trans (by omega)
  have key := fun i i1 i2 => last_iff down (i := i) i1 i2
  simp only [val_bind, val_pure, decide_eq_true_eq] at key
  constructor
  · simp only [lastLe, val_bind, val_pure]
    generalize hr : (last l h fun i => do let m ← v.least C i h; return decide (m ≤ c)).val = r at key
    by_cases hl : l ≤ h
    · have := last_range (fun i => do let m ← v.least C i h; return decide (m ≤ c)) (show l ≤ h + 1 by omega)
      rw [hr] at this
      have small : ∀ j, l ≤ j → j ≤ h → r < j → c < F j := fun j j1 j2 j3 => by
        by_contra hc
        have := (key j j1 j2).1 (((low j j1 j2).1.2 j le_rfl j2).trans (by omega)); omega
      split_ifs with hrh
      · refine ⟨⟨hrh, this.2, ?_⟩, fun j j1 j2 => small j (by omega) j2 j1⟩
        obtain ⟨x, x1, x2, x3⟩ := (low r hrh this.2).1.1
        have e : x = r := by
          by_contra hx
          have := small x (by omega) x2 (by omega)
          have := (key r hrh (by omega)).2 le_rfl; omega
        have := (key r hrh (by omega)).2 le_rfl
        rw [e] at x3; omega
      · exact fun j j1 j2 => small j j1 j2 (by omega)
    · rw [ite_eq_right (by rw [← hr, last, val_bind, val_pure, K3.first_empty _ (by omega)]; omega)]
      exact fun j j1 j2 => by omega
  · simp only [lastLe, cost_bind, cost_pure, add_zero]
    refine last_cost_le (by omega) fun i i1 i2 => ?_
    simpa using (low i i1 i2).2

end Vec

/-- **The lazy store.** -/
def vecGood : {P // VecGood Vec.Is P} := by
  obtain ⟨P, hP⟩ : Cheap fun n κ => (4 * lg n + 9) * (2 * κ + 1) + (lg n * ((4 * lg n + 9) * (κ + 1) + 1) + 1) := by cheap
  have hS : ∀ n κ, lg n + 1 ≤ P.unit n κ ∧ lg n + 3 + κ ≤ P.unit n κ ∧ (4 * lg n + 5) * (2 * κ + 1) ≤ P.unit n κ ∧
      (4 * lg n + 9) * (κ + 1) ≤ P.unit n κ ∧ lg n * ((4 * lg n + 9) * (κ + 1) + 1) + 1 ≤ P.unit n κ := fun n κ => by
    have := hP n κ
    beta_reduce at this
    have a : (4 * lg n + 9) * (2 * κ + 1) = 8 * (lg n * κ) + 4 * lg n + 18 * κ + 9 := by ring
    have b : (4 * lg n + 5) * (2 * κ + 1) = 8 * (lg n * κ) + 4 * lg n + 10 * κ + 5 := by ring
    have c : (4 * lg n + 9) * (κ + 1) = 4 * (lg n * κ) + 4 * lg n + 9 * κ + 9 := by ring
    refine ⟨by omega, by omega, by omega, by omega, by omega⟩
  refine ⟨P, fun n κ lo hi C f hlo hn hC => ⟨⟨fun mins => Vec.start_is hlo, (Vec.start_cost hlo hn).trans (hS n 0).1⟩, fun mins v F hM H =>
    ⟨fun i h1 h2 => ?_, fun l h c => ?_, fun l h c => ?_, fun hm => ⟨fun l h h1 h2 h3 => ?_, fun l h c h1 h3 => ⟨?_, ?_⟩⟩⟩⟩⟩
  · obtain ⟨a, b⟩ := Vec.get_spec (n := n) hC H hn h1 h2; exact ⟨a, b.trans (hS n κ).2.1⟩
  · refine ⟨by have := Vec.edit_is hM H hlo false l h c; simp only [Bool.false_eq_true, ↓reduceIte] at this; exact this, le_trans ?_ (hS n κ).2.2.1⟩
    simpa [Vec.add] using Vec.edit_steps hC H hlo hn false l h c
  · refine ⟨by have := Vec.edit_is hM H hlo true l h c; simp only [↓reduceIte] at this; exact this, le_trans ?_ (hS n κ).2.2.1⟩
    simpa [Vec.set] using Vec.edit_steps hC H hlo hn true l h c
  · obtain ⟨a, b⟩ := Vec.least_spec (n := n) hC (hM hm) hm H hn h1 h2 h3; exact ⟨a, b.trans (hS n κ).2.2.2.1⟩
  · obtain ⟨a, b⟩ := Vec.firstLe_spec (n := n) hC (hM hm) hm H hn h1 h3 c; exact ⟨a, b.trans (hS n κ).2.2.2.2⟩
  · obtain ⟨a, b⟩ := Vec.lastLe_spec (n := n) hC (hM hm) hm H hn h1 h3 c; exact ⟨a, b.trans (hS n κ).2.2.2.2⟩

end RangeLIS.BelowHalf.Store
