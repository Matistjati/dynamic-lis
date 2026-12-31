import RangeLIS.PaperText.CTimePre

/-! # Time, 33: preprocessing as a counted program

`initT`: "We go through the blocks from left to right": build the copy of the block from the tails before it, then add the points of the block to the tails. "The sets of tails at the
boundaries are versions of one tree that is changed by copying paths." `initT_spec`: the first state is right, in `O(n'·(β + M(τ+1)))` steps: "`Õ(n'M) = Õ(n)`". -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText Steps

variable {c : Par} {Q τ b1 lam β : ℕ} {b2 : ℕ → ℕ → ℕ} {χ : Fin Q → ℕ} {A : Arr}

/-- Add the points at the positions `h+1, …, h+m` to the tails (the last block can end behind position `n`). -/
def addT (c : Par) (Dc : Dict c.Y τ) (a : Array (Option ℤ)) : ℕ → ℕ → Dc.δ → Steps Dc.δ
  | 0, _, t => do tick; return t
  | m+1, h, t => do
    tick
    let t' ← (match (if h+1 ≤ c.n then a[h+1]! else none) with
      | none => pure t
      | some v => do
        let o ← Dc.next t (key c.n c.U (h+1) v - 1)
        moveT Dc true (key c.n c.U (h+1) v) (lastOf c.Y o) t)
    addT c Dc a m (h+1) t'

/-- The set of tails after the first `h` positions. -/
def tailsAt (c : Par) (A : Arr) (h : ℕ) : Finset ℕ := tailsOf c.Y (prof 1 (pts c.n c.U A) h)

theorem tailsAt_block (k : ℕ) : tailsAt c A (k * c.M) = c.tails A k := by
  have : prof 1 (pts c.n c.U A) (k * c.M) = prof c.M (pts c.n c.U A) k := by funext z; unfold prof; rw [mul_one]
  unfold tailsAt; rw [this]; rfl

theorem addT_spec {Dc : Dict c.Y τ} (hS : 1 ≤ c.S) (hA : Small c.n c.U A) {a : Array (Option ℤ)} (ha : Cells c A a) : ∀ m h t, Dc.rep (tailsAt c A h) t →
    Dc.rep (tailsAt c A (h+m)) (addT c Dc a m h t).val ∧ (addT c Dc a m h t).cost ≤ m * (3 * τ + 1) + 1 := by
  have hP : IsPts (c.n' * c.M * 1) c.Y (pts c.n c.U A) := by rw [mul_one]; exact isPts_all hS hA
  intro m; induction m with
  | zero => intro h t ht; exact ⟨ht, by simp [addT]⟩
  | succ m ih =>
    intro h t ht
    have p0 := isProf_prof hP h; have p1 := isProf_prof hP (h+1)
    have e0 : ∀ z, (prof 1 (pts c.n c.U A) (h+1) z : ℤ) = fo 1 (blk 1 (pts c.n c.U A) (h+1)) (prof 1 (pts c.n c.U A) h) z := fun z => eq_profile hP (k := h+1) (by omega) z
    rw [blk_one (by omega)] at e0
    have step : ∀ {s : Steps Dc.δ}, s = (match (if h+1 ≤ c.n then a[h+1]! else none) with
      | none => pure t
      | some v => do
        let o ← Dc.next t (key c.n c.U (h+1) v - 1)
        moveT Dc true (key c.n c.U (h+1) v) (lastOf c.Y o) t) → Dc.rep (tailsAt c A (h+1)) s.val ∧ s.cost ≤ 3 * τ := fun {s} hs => by
      have ec1 : h+1 ≤ c.n → (if h+1 ≤ c.n then a[h+1]! else none) = A (h+1) := fun h1 => by rw [ite_eq_left h1]; exact ha.2 _ (by omega) h1
      have ec2 : ¬ h+1 ≤ c.n → (if h+1 ≤ c.n then a[h+1]! else none) = none := fun h1 => ite_eq_right h1
      have stay : (∀ z, (prof 1 (pts c.n c.U A) (h+1) z : ℤ) = fo 1 ∅ (prof 1 (pts c.n c.U A) h) z) → tailsAt c A (h+1) = tailsAt c A h := fun h2 =>
        tailsOf_congr fun z hz => by have := h2 z; rw [fo_none p0 hz] at this; exact_mod_cast this
      by_cases h1 : h + 1 ≤ c.n
      · have ec := ec1 h1; rw [ite_eq_left h1] at e0; rw [ec] at hs
        rcases e : A (h+1) with _ | v
        · rw [e] at hs e0; dsimp only at hs e0; subst hs; rw [stay e0]; exact ⟨ht, Nat.zero_le _⟩
        · rw [e] at hs e0; dsimp only at hs e0; subst hs
          have hm : (h+1, key c.n c.U (h+1) v) ∈ pts c.n c.U A := mem_pts.2 ⟨by simp, h1, by simp [e], by simp [e]⟩
          have hy := hP.key _ hm
          simp only [val_bind, cost_bind]
          obtain ⟨n1, n2⟩ := Dc.next_ok ht (key c.n c.U (h+1) v - 1) (by have := hy.2; omega)
          obtain ⟨u1, u2⟩ := moveT_spec Dc true (show key c.n c.U (h+1) v ≤ c.Y from hy.2) (lastOf_le n1) ht
          have := tails_add p0 p1 hy.1 hy.2 (fun z _ => e0 z) n1
          unfold tailsAt at u1 ⊢
          rw [this] at u1; exact ⟨u1, by omega⟩
      · have ec := ec2 h1; rw [ite_eq_right h1] at e0; rw [ec] at hs; dsimp only at hs; subst hs; rw [stay e0]; exact ⟨ht, Nat.zero_le _⟩
    rw [addT]
    simp only [val_bind, cost_bind, cost_tick]
    obtain ⟨s1, s2⟩ := step rfl
    generalize (match (if h+1 ≤ c.n then a[h+1]! else none) with
      | none => pure t
      | some v => do
        let o ← Dc.next t (key c.n c.U (h+1) v - 1)
        moveT Dc true (key c.n c.U (h+1) v) (lastOf c.Y o) t : Steps Dc.δ) = s at *
    obtain ⟨r1, r2⟩ := ih (h+1) s.val s1
    refine ⟨by rw [show h + (m+1) = h + 1 + m by omega]; exact r1, ?_⟩
    rw [add_mul]; omega

variable {Sc : Scores c.S c.M c.Y τ b1 b2} {Dc : Dict c.Y τ}

/-- Preprocessing from block `k+1` on: `m` blocks. -/
def initL (Bd : Builder c Q Sc Dc lam β) (χ : Fin Q → ℕ) (a : Array (Option ℤ)) : ℕ → ℕ → Array Dc.δ → Array (Slot Q Sc Dc) → Steps (Array Dc.δ × Array (Slot Q Sc Dc))
  | 0, _, tl, cp => do tick; return (tl, cp)
  | m+1, k, tl, cp => do
    tick
    let b ← Bd.build χ a (k+1) tl[k]!
    let cp' ← writeA cp (k+1) ⟨b.1, b.2, 0⟩
    let t' ← addT c Dc a c.M (k * c.M) tl[k]!
    let tl' ← writeA tl (k+1) t'
    initL Bd χ a m (k+1) tl' cp'

/-- **Preprocessing.** -/
def initT (Bd : Builder c Q Sc Dc lam β) (χ : Fin Q → ℕ) (a : Array (Option ℤ)) : Steps (TSt c Q Sc Dc) := do
  let l1 ← replicateL (c.n' + 1) Dc.nil
  let tl ← toArrayL l1
  let l2 ← replicateL (c.n' + 1) (default : Slot Q Sc Dc)
  let cp ← toArrayL l2
  let r ← initL Bd χ a c.n' 0 tl cp
  return ⟨a, r.1, r.2⟩

theorem initL_spec (Bd : Builder c Q Sc Dc lam β) (hS : 1 ≤ c.S) (hA : Small c.n c.U A) {a : Array (Option ℤ)} (ha : Cells c A a) : ∀ m k tl cp, k + m = c.n' →
    tl.size = c.n' + 1 → cp.size = c.n' + 1 → (∀ j ≤ k, Dc.rep (c.tails A j) tl[j]!) →
    (∀ j, 1 ≤ j → j ≤ k → Stored c χ Sc Dc lam ((c.skInit A).cop j) (cnt (c.tails A (j-1))) cp[j]!) →
    (initL Bd χ a m k tl cp).val.1.size = c.n' + 1 ∧ (initL Bd χ a m k tl cp).val.2.size = c.n' + 1 ∧ (∀ j ≤ c.n', Dc.rep (c.tails A j) (initL Bd χ a m k tl cp).val.1[j]!) ∧
    (∀ j, 1 ≤ j → j ≤ c.n' → Stored c χ Sc Dc lam ((c.skInit A).cop j) (cnt (c.tails A (j-1))) (initL Bd χ a m k tl cp).val.2[j]!) ∧
    (initL Bd χ a m k tl cp).cost ≤ m * (β + c.M * (3 * τ + 1) + 4) + 1 := by
  intro m; induction m with
  | zero => intro k tl cp hk s1 s2 h1 h2; rw [add_zero] at hk; subst hk; exact ⟨s1, s2, h1, h2, by simp [initL]⟩
  | succ m ih =>
    intro k tl cp hk s1 s2 h1 h2
    obtain ⟨u1, u2, u3⟩ := Bd.ok (χ := χ) (k := k+1) (t := tl[k]!) hA ha (by omega) (by omega) (h1 k le_rfl)
    obtain ⟨w1, w2⟩ := addT_spec (Dc := Dc) hS hA ha c.M (k * c.M) tl[k]! (by rw [tailsAt_block]; exact h1 k le_rfl)
    rw [show k * c.M + c.M = (k+1) * c.M by ring, tailsAt_block] at w1
    rw [initL]
    simp only [val_bind, cost_bind, cost_tick, val_writeA, cost_writeA]
    generalize Bd.build χ a (k+1) tl[k]! = b at *
    generalize addT c Dc a c.M (k * c.M) tl[k]! = t' at *
    obtain ⟨r1, r2, r3, r4, r5⟩ := ih (k+1) (tl.setIfInBounds (k+1) t'.val) (cp.setIfInBounds (k+1) ⟨b.val.1, b.val.2, 0⟩) (by omega) (by rw [Array.size_setIfInBounds, s1])
      (by rw [Array.size_setIfInBounds, s2])
      (fun j hj => by
        rw [get_set _ _ _ _ (by omega)]; split_ifs with e
        · subst e; exact w1
        · exact h1 j (by omega))
      (fun j j1 j2 => by
        rw [get_set _ _ _ _ (by omega)]; split_ifs with e
        · subst e; exact ⟨u1, u2, rfl⟩
        · exact h2 j j1 (by omega))
    refine ⟨r1, r2, r3, r4, ?_⟩
    rw [add_mul]; omega

/-- **Preprocessing makes the right first state**, in `n'·(β + M(3τ+1) + 8) + 9` steps. -/
theorem initT_spec (Bd : Builder c Q Sc Dc lam β) (hS : 1 ≤ c.S) (hA : Small c.n c.U A) {a : Array (Option ℤ)} (ha : Cells c A a) :
    RepT c χ Sc Dc lam (c.skInit A) (initT Bd χ a).val ∧ (initT Bd χ a).cost ≤ c.n' * (β + c.M * (3 * τ + 1) + 8) + 9 := by
  have g0 : c.tails A 0 = ∅ := by
    have hp := (isProf_prof (isPts_all hS hA) 0)
    refine filter_eq_empty_iff.2 fun z hz => ?_
    have : ∀ z, prof c.M (pts c.n c.U A) 0 z = 0 := fun z => by
      unfold prof; rw [filter_eq_empty_iff.2 fun d hd => ?_, len_empty]
      have := (mem_pts.1 hd).1; omega
    rw [this, this]; exact lt_irrefl 0
  obtain ⟨r1, r2, r3, r4, r5⟩ := initL_spec (χ := χ) Bd hS hA ha c.n' 0 (List.replicate (c.n' + 1) Dc.nil).toArray (List.replicate (c.n' + 1) (default : Slot Q Sc Dc)).toArray
    (by omega) (by simp) (by simp) (fun j hj => by
      rw [Nat.le_zero.1 hj, g0]
      have : (List.replicate (c.n' + 1) Dc.nil).toArray[0]! = Dc.nil := by simp
      rw [this]; exact Dc.nil_ok) (fun j j1 j2 => by omega)
  unfold initT
  simp only [val_bind, cost_bind, val_pure, cost_pure, val_replicateL, cost_replicateL, val_toArrayL, cost_toArrayL, List.length_replicate, add_zero]
  refine ⟨⟨ha, r1, r2, r3, r4⟩, ?_⟩
  have e : c.n' * (β + c.M * (3 * τ + 1) + 8) = c.n' * (β + c.M * (3 * τ + 1) + 4) + 4 * c.n' := by ring
  rw [e]; omega

end RangeLIS.PaperText.Cube
