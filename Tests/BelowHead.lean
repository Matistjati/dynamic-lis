module

public import Tests.Lib.BelowHeadKit
public meta import Tests.Lib.BelowHeadKit

/-!
# The statement of `RangeLIS/Headline/BelowHalf.lean`: tests

1. The definitions in it against brute force that shares nothing with them.
2. **What it accepts though it is worthless:** `free_ok`, brute force that counts nothing; and a service with the toy `Parts`. So the statement cannot replace a look at the program.
3. **What it refuses**, proved: a program that ignores assignments (`deaf`), leaves out the last cell (`short`), or allows equal values (`weak`); one that is right on half of the tapes
   (`coin`); brute force that counts its work in the queries (`slowAsk`) or in the assignments (`slowSet`); a table of all answers, made in preprocessing (`table`).
2, and the wrong answers of 3, are in `Tests/Lib/BelowHeadKit.lean`. All programs in 2 and 3 keep the array as a list.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.HeadTests

open Steps RangeLIS.Headline
open Odds (tapes numBits numBits_le mem_tapes)

/-! ### 1. The definitions -/
#eval show IO Unit from do
  let mut seen := 0; let mut empty := 0; let mut equal := 0
  for n in [1, 2, 3, 4, 5] do
    for A in arrays 3 n do
      for (l, r) in (List.range (n + 1)).product (List.range n) do
        let t := table1 A.toArray l r
        need (rangeLis (A.map some) l r = t) s!"rangeLis {A} {l} {r}"
        seen := seen + 1
        if r < l then empty := empty + 1 else if t < r + 1 - l then equal := equal + 1
  IO.println s!"rangeLis: {seen} ranges, {empty} empty, {equal} with less than all cells"
  let mut s := 1; let mut asks := 0; let mut changed := 0
  for _ in List.range 400 do
    let n := 2 + pick s 7
    let mut A : List ℤ := []; let mut qs : List Req := []
    for _ in List.range n do s := rnd s; A := (pick s 5 : ℕ) :: A
    for _ in List.range 12 do
      s := rnd s
      let x := pick s n; let y := pick (rnd s) (n + 1); let z := pick (rnd (rnd s)) 5
      qs := (if pick (s + 2 ^ 40) 2 = 0 then .assign x z else .ask y x) :: qs
    let I := ideal (fixed qs) 12 A []
    need (I = script A qs) s!"ideal {A}"
    asks := asks + (I.filter fun e => e.1.isAsk).length
    changed := changed + if I.filter (·.1.isAsk) = script A (qs.filter Req.isAsk) then 0 else 1
  need (100 ≤ changed) "assignments without effect"
  IO.println s!"ideal: 400 transcripts, {asks} queries; {changed} would be different without the assignments"
  let L : List Event := [⟨.assign 0 1, .ack, 5⟩, ⟨.ask 0 0, .len 1, 100⟩, ⟨.assign 0 2, .ack, 7⟩, ⟨.ask 1 0, .len 0, 3⟩]
  need (updSteps L = 12 ∧ numUpd L = 2 ∧ askSteps L = [100, 3] ∧ updSteps (L.take 2) = 5) "accounts"
  need ((List.range 7).all fun k => (tapes k).card = 2 ^ k ∧ (words k).length = 2 ^ k ∧ (words k).Nodup ∧ (words k).all (decide <| · ∈ tapes k)) "tapes"

/-- The accounts are separate, and an expensive first assignment is not allowed for the sake of cheap later ones. -/
example : Below 6 [⟨.assign 0 1, .ack, 5⟩, ⟨.assign 0 1, .ack, 7⟩, ⟨.ask 0 0, .len 1, 6⟩] ∧ ¬ Below 6 [⟨.assign 0 1, .ack, 7⟩, ⟨.assign 0 1, .ack, 0⟩] := by
  refine ⟨⟨fun i => ?_, by norm_num [askSteps, Req.isAsk]⟩, fun h => ?_⟩
  · rcases i with _ | _ | _ | i <;> norm_num [updSteps, numUpd, Req.isAsk]
  · have := h.1 1
    norm_num [updSteps, numUpd, Req.isAsk] at this

variable {a c : ℕ} {S : Service (List Bool)} {stores : List Bool → List ℤ → Policy → ℕ → ℕ → Prop}

/-! ### 3. Refused: slow programs that count their work -/
/-- `n` is more than the bound of an operation, for some `n`. -/
theorem outgrow (C : ℕ) : ∃ n : ℕ, 1 ≤ n ∧ C * (n : ℝ) ^ (17 / 36 : ℝ) < n := by
  refine ⟨(C + 1) ^ 2, Nat.one_le_pow _ _ (by omega), ?_⟩
  have h1 : (1 : ℝ) ≤ (((C + 1) ^ 2 : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ (by omega)
  have h2 : (((C + 1) ^ 2 : ℕ) : ℝ) ^ (17 / 36 : ℝ) ≤ C + 1 := by
    refine (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (17 / 36 : ℝ) ≤ 1 / 2)).trans_eq ?_
    rw [← Real.sqrt_eq_rpow]; push_cast; exact Real.sqrt_sq (by positivity)
  push_cast at h2 ⊢
  nlinarith [Nat.cast_nonneg (α := ℝ) C]

/-- Reads the whole array in every query, or in every assignment. -/
def slowAsk : Service (List Bool) := naive (fun _ => return ()) (fun A p v => return A.set p v) fun _ A l r => do let _ ← lenL A; return truth A l r
def slowSet : Service (List Bool) := naive (fun _ => return ()) (fun A p v => do let _ ← lenL A; return A.set p v) fun _ A l r => return truth A l r

theorem slowAsk_no : ¬ BelowHalfFor a c slowAsk stores := by
  rintro ⟨C, p, H⟩
  obtain ⟨n, hn, lt⟩ := outgrow C
  have h := ((H n (List.replicate n 0) hn List.length_replicate).2.1 []).2 (fixed [.ask 0 0]) (fixed_valid (by simp [Req.Valid]; omega)) 1
  have := h.2.1.2 ((List.replicate n (0 : ℤ)).length + 1 + 0) (List.mem_singleton.2 rfl)
  simp only [List.length_replicate] at this; push_cast at this; linarith

theorem slowSet_no : ¬ BelowHalfFor a c slowSet stores := by
  rintro ⟨C, p, H⟩
  obtain ⟨n, hn, lt⟩ := outgrow C
  have h := ((H n (List.replicate n 0) hn List.length_replicate).2.1 []).2 (fixed [.assign 0 0]) (fixed_valid (by simp [Req.Valid]; omega)) 1
  have := h.2.1.1 1
  rw [show updSteps _ = (List.replicate n (0 : ℤ)).length + 1 + 0 from rfl, show numUpd _ = 1 from rfl, List.length_replicate] at this
  push_cast at this; linarith

/-- Reads the array `n` times in preprocessing (a table of all answers needs more), and answers at once. -/
def table : Service (List Bool) :=
  naive (fun A => do let _ ← traverseL (fun _ => lenL A) A; return ()) (fun A p v => return A.set p v) fun _ A l r => return truth A l r

theorem table_no : ¬ BelowHalfFor a c table stores := by
  rintro ⟨C, p, H⟩
  let K : ℝ := (4 + 2 * ((2 : ℕ) * p)) ^ p
  obtain ⟨m, hm⟩ := exists_nat_gt (C * K)
  have m0 : (0 : ℝ) < m := (by positivity : 0 ≤ C * K).trans_lt hm
  have m1 : 1 ≤ m := by exact_mod_cast m0
  have hn : 1 ≤ m ^ 2 := Nat.one_le_pow _ _ m1
  have h := ((H (m ^ 2) (List.replicate (m ^ 2) 0) hn List.length_replicate).2.1 []).1
  have cost : (table.start [] (List.replicate (m ^ 2) 0)).cost = (((List.replicate (m ^ 2) (0 : ℤ)).map fun _ => m ^ 2 + 1).sum + m ^ 2 + 1) + 0 + 0 := by
    change (traverseL (fun _ => lenL (List.replicate (m ^ 2) (0 : ℤ))) (List.replicate (m ^ 2) (0 : ℤ))).cost + 0 + 0 = _
    rw [cost_traverseL]; simp only [cost_lenL, List.length_replicate]
  rw [cost, List.map_replicate, List.sum_replicate, smul_eq_mul] at h
  have h' : m ^ 2 ≤ C * (Nat.log 2 (m ^ 2 + 2) + 1) ^ p := Nat.le_of_mul_le_mul_right (a := m ^ 2) (by nlinarith) hn
  have l := Scale.lg_pow (n := m ^ 2) hn p 2 (by norm_num)
  have r : ((m ^ 2 : ℕ) : ℝ) ^ (1 / ((2 : ℕ) : ℝ)) = m := by
    rw [show (1 / ((2 : ℕ) : ℝ)) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]; push_cast; exact Real.sqrt_sq m0.le
  rw [r] at l
  have h2 : ((m ^ 2 : ℕ) : ℝ) ≤ C * (PivotAlg.lg (m ^ 2) : ℝ) ^ p := by exact_mod_cast h'
  have h3 : (C : ℝ) * (PivotAlg.lg (m ^ 2) : ℝ) ^ p ≤ C * (K * m) := mul_le_mul_of_nonneg_left l (Nat.cast_nonneg _)
  push_cast at h2
  nlinarith

/-! ### The size of the constant -/
example {a c : ℕ} (P : Frame.Parts a c) : 2 ^ 91 ≤ 16 * P.C * (4 + 72 * P.p) ^ P.p := by
  have h1 : 2 ^ 45 ≤ P.C := by unfold Frame.Parts.C Account.bigC; have := P.lim_le; omega
  have h2 : 364 ^ 5 ≤ (4 + 72 * P.p) ^ P.p := (Nat.pow_le_pow_left (by unfold Frame.Parts.p; omega) 5).trans (Nat.pow_le_pow_right (by omega) (by unfold Frame.Parts.p; omega))
  exact le_trans (by norm_num) (Nat.mul_le_mul (Nat.mul_le_mul_left 16 h1) h2)

#eval IO.println "BELOW Head OK"

end RangeLIS.BelowHalf.HeadTests
