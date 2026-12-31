module

public import RangeLIS.BelowHalf.FrameMain
public meta import RangeLIS.BelowHalf.FrameMain

/-!
# Range LIS with both operations below `√n`: `Parts` can be satisfied

A toy. The state of a term is the list of its present points, a query computes the score by brute force, and **that work is not charged**: one step for each operation, and one for each
point in `build`. So this proves nothing about range LIS in the cost model. It shows that the contracts of `Parts` do not contradict each other, and it is what the tests of the
frame run (`Tests/BelowFrame.lean`).

* `toy`: for all `a` and `c`. `toyOps` has two dials, `b` and `q`, for steps that are wasted in an edit and in a query, so that the tests can reach the limits.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Frame

open scoped Scale
open Steps WaveLIS
open Scale (side)

variable {a c : ℕ}

/-- Put `z` at its column. -/
def ins (z : Point) (l : List Point) : List Point := (l.filter fun p => decide (p.1 < z.1)) ++ z :: l.filter fun p => decide (z.1 < p.1)

def wasteS : ℕ → Steps Unit
  | 0 => do tick; return ()
  | k + 1 => do tick; wasteS k

structure ToyTerm where
  X : ℕ
  pts : List Point
deriving Repr

def toyOps (b q : ℕ) : TermOps where
  State := ToyTerm
  build env e := do
    tick
    wasteS e.pts.length
    return ⟨env.X, e.pts⟩
  edit _ s z up := do
    tick
    wasteS b
    return ⟨s.X, if up then ins z s.pts else s.pts.erase z⟩
  ask _ s i j := do
    tick
    wasteS q
    return strip s.pts 0 s.X i j

theorem wasteS_cost : ∀ k : ℕ, (wasteS k).cost = k + 1
  | 0 => rfl
  | k + 1 => by simp only [wasteS, cost_bind, cost_tick, wasteS_cost k]; omega

theorem ins_erase {z : Point} : ∀ {Z : List Point}, Sorted Z → z ∈ Z → ins z (Z.erase z) = Z
  | w :: Y, hs, hz => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hs
    by_cases e : w = z
    · subst e
      rw [List.erase_cons_head, ins, List.filter_eq_nil_iff.2 fun p hp => by have := h1 p hp; simp only [decide_eq_true_eq]; omega,
        List.filter_eq_self.2 fun p hp => decide_eq_true (h1 p hp)]
      rfl
    · have hz' : z ∈ Y := (List.mem_cons.1 hz).resolve_left (Ne.symm e)
      have lt := h1 z hz'
      have ih := ins_erase h2 hz'
      rw [List.erase_cons_tail (by simpa using e), ins, List.filter_cons_of_pos (by simpa using lt), List.filter_cons_of_neg (by simp only [decide_eq_true_eq]; omega), List.cons_append]
      exact congrArg (w :: ·) ih

theorem Sorted.nodup {Z : List Point} (h : Sorted Z) : Z.Nodup := List.Pairwise.imp (fun h e => by rw [e] at h; exact lt_irrefl _ h) h

theorem band_erase {Z : List Point} (h : Sorted Z) (z : Point) (l w : ℤ) : band (Z.erase z) l w = (band Z l w).erase z := by
  rw [h.nodup.erase_eq_filter, (Sorted.nodup (sorted_band h l w)).erase_eq_filter]
  unfold band
  rw [List.filter_filter, List.filter_filter]
  exact List.filter_congr fun _ _ => Bool.and_comm _ _

theorem band_unseen {Z : List Point} {z : Point} {l w : ℤ} (hz : ¬ (l < z.2 ∧ z.2 ≤ w)) (h : Sorted Z) : band (Z.erase z) l w = band Z l w := by
  rw [band_erase h]
  exact List.erase_of_not_mem fun m : z ∈ band Z l w => hz (of_decide_eq_true (List.mem_filter.1 m).2)

theorem strip_band {Z : List Point} {x₀ x₁ l w i j : ℤ} (hi : l ≤ i) (hj : j ≤ w) : strip (band Z l w) x₀ x₁ i j = strip Z x₀ x₁ i j := by
  unfold strip score band
  rw [List.filter_filter]
  congr 3
  refine List.filter_congr fun z _ => ?_
  rw [Bool.and_eq_left_iff_imp]
  simp only [WaveLIS.interior, decide_eq_true_eq]
  intro h
  omega

def toyInv (C : Ctx a c) (_ t : ℕ) (en : Entry) (x : ToyTerm) (φ : ℕ) : Prop := x = ⟨2 * C.f.length, band (C.pts t) en.term.l en.term.w⟩ ∧ φ = 0

theorem toy_good (k : Kind) : TermGood (toyOps 0 0) (toyInv (a := a) (c := c)) k 2 0 where
  build C s en _ hb _ := by
    obtain ⟨p, hp, he⟩ := hb
    have R2 := Scale.two_le_side C.n
    have h1 : 0 < side C.n * W⟮side C.n⟯ := by positivity
    simp only [toyOps, val_bind, cost_bind, cost_tick, val_pure, cost_pure, wasteS_cost, unit, pow_zero, Nat.mul_one]
    exact ⟨⟨by rw [(hp.entry en he).pts]; rfl, rfl⟩, by omega⟩
  keep C s t en x φ h _ _ ht see := by
    obtain ⟨rfl, rfl⟩ := h
    have nx := C.next ht
    refine ⟨congrArg _ ?_, rfl⟩
    split_ifs at nx with hf
    · rw [nx.2]; exact band_unseen see (C.sorted _)
    · rw [nx.2]; exact (band_unseen see (C.sorted _)).symm
  edit C s t en x φ h _ _ ht see := by
    obtain ⟨rfl, rfl⟩ := h
    have nx := C.next ht
    have R2 := Scale.two_le_side C.n
    have h1 : 0 < T⟮side C.n⟯ := by positivity
    simp only [toyOps, val_bind, cost_bind, cost_tick, val_pure, cost_pure, wasteS_cost, unit, pow_zero, Nat.mul_one]
    refine ⟨0, ⟨congrArg _ ?_, rfl⟩, by omega⟩
    split_ifs at nx ⊢ with hf
    · rw [nx.2, band_erase (C.sorted _)]
      exact ins_erase (sorted_band (C.sorted _) _ _) (List.mem_filter.2 ⟨nx.1, decide_eq_true see⟩)
    · rw [nx.2, band_erase (C.sorted _)]
  ask C s t en x φ h _ _ i j hij := by
    obtain ⟨rfl, rfl⟩ := h
    have R2 := Scale.two_le_side C.n
    have h1 : 0 < T⟮side C.n⟯ := by positivity
    simp only [toyOps, val_bind, cost_bind, cost_tick, val_pure, cost_pure, wasteS_cost, unit, pow_zero, Nat.mul_one]
    refine ⟨?_, by omega⟩
    rw [strip_band hij.1 hij.2.2.2.1, Ctx.H]
    unfold wide
    push_cast
    rfl

/-- **`Parts` can be satisfied.** -/
def toy (a c : ℕ) : Parts a c := ⟨toyOps 0 0, toyOps 0 0, toyOps 0 0, toyInv, toyInv, toyInv, 2, 0, toy_good _, toy_good _, toy_good _⟩

end RangeLIS.BelowHalf.Frame
