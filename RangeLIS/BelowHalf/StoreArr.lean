module

public import RangeLIS.BelowHalf.StoreContracts

/-!
# Part 3, stores: arrays with sharing are correct and cheap: `tableGood`

A path of the tree over `lo … hi` is copied by `put`; everything else is shared with the old array, which stays as it was. With `L = lg n`, `start` takes
`L + 1` steps, `get` and `put` at most `L + 2`.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Store

open Steps DynLIS.CubeBlock
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (mid mid_le halves wide_spec Cheap)

variable {α : Type} {lo hi i j : ℤ}

namespace Arr

def dep : Arr α → ℕ
  | node l r => max l.dep r.dep + 1
  | _ => 0

/-- Entries at single places only. -/
def Ok : Arr α → ℤ → ℤ → Prop
  | nil, _, _ => True
  | leaf _, a, b => b ≤ a + 1
  | node l r, a, b => l.Ok a (mid a b) ∧ r.Ok (mid a b) b

theorem Ok.halves {t : Arr α} {a b : ℤ} (H : t.Ok a b) : t.left.Ok a (mid a b) ∧ t.right.Ok (mid a b) b := by
  cases t with
  | nil => exact ⟨trivial, trivial⟩
  | leaf x => exact ⟨trivial, trivial⟩
  | node l r => exact H

theorem look_split (t : Arr α) {a b : ℤ} (H : t.Ok a b) (hab : a + 1 < b) :
    (look i t a b).val = if i < mid a b then (look i t.left a (mid a b)).val else (look i t.right (mid a b) b).val := by
  cases t with
  | nil => simp [look, left, right]
  | leaf x => simp only [Ok] at H; omega
  | node l r => simp [look, left, right]

theorem look_cost (i : ℤ) : ∀ (t : Arr α) (a b : ℤ), (look i t a b).cost ≤ t.dep + 1 := by
  intro t
  induction t with
  | nil => intro a b; simp [look, dep]
  | leaf x => intro a b; simp [look, dep]
  | node l r hl hr =>
    intro a b
    have h1 := hl a (mid a b)
    have h2 := hr (mid a b) b
    simp only [look, dep, cost_bind, cost_tick, cost_ite]
    split_ifs <;> omega

theorem put_ok (i : ℤ) (x : α) : ∀ (d : ℕ) (a b : ℤ) (t : Arr α), t.Ok a b → t.dep ≤ d → b - a ≤ 2 ^ d → a ≤ i → i < b →
    (put i x d a b t).val.Ok a b ∧ (put i x d a b t).val.dep ≤ d ∧ (put i x d a b t).cost ≤ d + 1 ∧
      ∀ j, a ≤ j → j < b → (look j (put i x d a b t).val a b).val = if j = i then some x else (look j t a b).val := by
  intro d
  induction d with
  | zero =>
    intro a b t _ _ h1 h2 h3
    rw [pow_zero] at h1
    refine ⟨?_, Nat.zero_le _, by simp [put], fun j h4 h5 => ?_⟩
    · simp only [put, val_bind, val_pure, Ok]; omega
    · rw [ite_eq_left (show j = i by omega)]; simp [put, look]
  | succ d ih =>
    intro a b t H hd h1 h2 h3
    obtain ⟨h4, h5⟩ := halves h1
    have hm := mid_le a b
    have dl : t.left.dep ≤ d := by cases t <;> simp only [dep, left] at hd ⊢ <;> omega
    have dr : t.right.dep ≤ d := by cases t <;> simp only [dep, right] at hd ⊢ <;> omega
    simp only [put, val_bind, val_ite, cost_bind, cost_tick, cost_ite]
    by_cases c : i < mid a b
    · obtain ⟨p1, p2, p3, p4⟩ := ih a (mid a b) t.left H.halves.1 dl h4 h2 c
      simp only [c, ↓reduceIte, val_pure, cost_pure]
      refine ⟨⟨p1, H.halves.2⟩, by simp only [dep]; omega, by omega, fun j j1 j2 => ?_⟩
      simp only [look, val_bind, val_ite]
      by_cases e : j < mid a b
      · rw [ite_eq_left e, p4 j j1 e]
        by_cases hab : a + 1 < b
        · rw [look_split t H hab, ite_eq_left e]
        · rw [ite_eq_left (show j = i by omega), ite_eq_left (show j = i by omega)]
      · rw [ite_eq_right e, ite_eq_right (show ¬ j = i by omega), look_split t H (by omega), ite_eq_right e]
    · obtain ⟨p1, p2, p3, p4⟩ := ih (mid a b) b t.right H.halves.2 dr h5 (by omega) h3
      simp only [c, ↓reduceIte, val_pure, cost_pure]
      refine ⟨⟨H.halves.1, p1⟩, by simp only [dep]; omega, by omega, fun j j1 j2 => ?_⟩
      simp only [look, val_bind, val_ite]
      by_cases e : j < mid a b
      · rw [ite_eq_left e, ite_eq_right (show ¬ j = i by omega), look_split t H (by omega), ite_eq_left e]
      · rw [ite_eq_right e, p4 j (by omega) j2]
        by_cases hab : a + 1 < b
        · rw [look_split t H hab, ite_eq_right e]
        · rw [ite_eq_left (show j = i by omega), ite_eq_left (show j = i by omega)]

end Arr

/-- The array `T` with the indices `lo … hi` has the entries `F`. -/
structure Table.Is (lo hi : ℤ) (T : Table α) (F : ℤ → Option α) : Prop where
  lo_eq : T.lo = lo
  hi_eq : T.hi = hi
  wide : hi + 1 - lo ≤ 2 ^ T.d
  small : ∀ n : ℕ, hi - lo ≤ n → T.d ≤ lg n + 1
  ok : T.t.Ok lo (hi + 1)
  dep : T.t.dep ≤ T.d
  val : ∀ i, lo ≤ i → i ≤ hi → (Arr.look i T.t lo (hi + 1)).val = F i

/-- **Arrays with sharing.** -/
def tableGood : {P // TableGood Table.Is P} := by
  obtain ⟨P, hP⟩ : Cheap fun n _ => lg n + 2 := by cheap
  refine ⟨P, fun α n lo hi hlo hn => ⟨⟨?_, ?_⟩, fun T F H i h1 h2 => ⟨⟨?_, ?_⟩, fun x => ⟨?_, ?_⟩⟩⟩⟩
  · obtain ⟨a, b, c, -⟩ := wide_spec (hi - lo).toNat
    refine ⟨rfl, rfl, ?_, fun n hn => c.trans (Nat.succ_le_succ (K3.lg_mono (by omega))), trivial, Nat.zero_le _, fun i _ _ => rfl⟩
    simp only [Table.start, val_bind, val_pure]; omega
  · obtain ⟨-, -, -, d⟩ := wide_spec (hi - lo).toNat
    have := K3.lg_mono (show (hi - lo).toNat ≤ n by omega)
    have : lg n + 2 ≤ P.unit n 0 := hP n 0
    simp only [Table.start, cost_bind, cost_pure]; omega
  · rw [Table.get, H.lo_eq, H.hi_eq]; exact H.val i h1 h2
  · have := Arr.look_cost i T.t T.lo (T.hi + 1)
    have := H.dep; have := H.small n hn; have : lg n + 2 ≤ P.unit n 0 := hP n 0
    rw [Table.get]; omega
  · obtain ⟨a, b, -, d⟩ := Arr.put_ok i x T.d lo (hi + 1) T.t H.ok H.dep H.wide h1 (by omega)
    refine ⟨H.lo_eq, H.hi_eq, H.wide, H.small, ?_, ?_, fun j j1 j2 => ?_⟩
    · simp only [Table.put, val_bind, val_pure, H.lo_eq, H.hi_eq]; exact a
    · simp only [Table.put, val_bind, val_pure, H.lo_eq, H.hi_eq]; exact b
    · simp only [Table.put, val_bind, val_pure, H.lo_eq, H.hi_eq]; rw [d j j1 (by omega), H.val j j1 j2]
  · obtain ⟨-, -, c, -⟩ := Arr.put_ok i x T.d lo (hi + 1) T.t H.ok H.dep H.wide h1 (by omega)
    have := H.small n hn; have : lg n + 2 ≤ P.unit n 0 := hP n 0
    simp only [Table.put, cost_bind, cost_pure, H.lo_eq, H.hi_eq]; omega

end RangeLIS.BelowHalf.Store
