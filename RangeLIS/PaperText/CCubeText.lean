import RangeLIS.PaperText.CParams

/-! # Part (a) of Theorem 1.1 of paper 1 for the procedures of the text, said without the true history -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText

/-- The array after `i` assignments, if the reported lengths are `r` (the oldest first): assignment number `j` is the one that the adversary chooses
after the first `j` lengths, `j = 0, 1, …`. -/
def arrAt (A : Arr) (adv : List ℕ → ℕ × ℤ) (r : List ℕ) : ℕ → Arr
  | 0 => A
  | i+1 => Function.update (arrAt A adv r i) (adv (r.take i)).1 (some (adv (r.take i)).2)

theorem arrAt_congr {A : Arr} {adv : List ℕ → ℕ × ℤ} {r r' : List ℕ} : ∀ i, r.take i = r'.take i → arrAt A adv r i = arrAt A adv r' i := by
  intro i; induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro h
    have h1 : r.take i = r'.take i := by
      have := congrArg (List.take i) h; rwa [List.take_take, List.take_take, min_eq_left (Nat.le_succ i)] at this
    rw [arrAt, arrAt, ih h1, h1]

/-- The lengths of the true history are right. -/
theorem true_right {c : Par} (hS : 2 ≤ c.S) {A : Arr} (hA : Small c.n c.U A) {adv : List ℕ → ℕ × ℤ} (hadv : IsAdv c.n c.U adv) (t : ℕ) :
    (c.true A adv t).2.length = t ∧ (∀ i ≤ t, (c.true A adv t).2.take i = (c.true A adv i).2) ∧
    (c.true A adv t).1.A = arrAt A adv (c.true A adv t).2 t ∧
    ∀ i < t, (c.true A adv t).2[i]? = some (lisArr c.n (arrAt A adv (c.true A adv t).2 (i+1))) := by
  induction t with
  | zero => exact ⟨rfl, fun i hi => by rw [Nat.le_zero.1 hi]; rfl, rfl, fun i hi => by omega⟩
  | succ t ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    obtain ⟨a1, a2, a3⟩ := hadv (c.true A adv t).2
    have e : (c.true A adv (t+1)).2 = (c.true A adv t).2 ++ [lisArr c.n (c.true A adv (t+1)).1.A] := rfl
    have e1 : (c.true A adv (t+1)).1.A = Function.update (c.true A adv t).1.A (adv (c.true A adv t).2).1 (some (adv (c.true A adv t).2).2) :=
      (skAssign_inv hS (true_inv hS hA hadv t).1 a1 a2 a3).2.2.2
    have tk : ∀ i ≤ t, (c.true A adv (t+1)).2.take i = (c.true A adv t).2.take i := fun i hi => by
      rw [e, List.take_append_of_le_length (by omega)]
    have tt : (c.true A adv t).2.take t = (c.true A adv t).2 := List.take_of_length_le h1.le
    have e2 : (c.true A adv (t+1)).1.A = arrAt A adv (c.true A adv (t+1)).2 (t+1) := by
      rw [e1, arrAt, tk t le_rfl, tt, h3]; congr 1; exact arrAt_congr t (tk t le_rfl).symm
    refine ⟨by rw [e, List.length_append, h1]; rfl, fun i hi => ?_, e2, fun i hi => ?_⟩
    · rcases hi.eq_or_lt with rfl | hi
      · exact List.take_of_length_le (by rw [e, List.length_append, h1]; rfl)
      · rw [tk i (by omega), h2 i (by omega)]
    · rcases (Nat.lt_succ_iff.1 hi).eq_or_lt with rfl | hi
      · rw [← e2]; nth_rw 1 [e]; rw [List.getElem?_append_right (by omega), h1, Nat.sub_self]; rfl
      · rw [arrAt_congr (i+1) (tk (i+1) (by omega)), ← h4 i hi, e, List.getElem?_append_left (by omega)]

end RangeLIS.PaperText.Cube

namespace RangeLIS.PaperText

open RangeLIS.PaperText.Cube

/-- **Part (a) of Theorem 1.1 of paper 1 for the procedures of the text**, with the text's parameters `S = max(2, ⌈n^{1/3}⌉)`, `M = S²`, `Q = O(log n)`: "The structure
draws `O(log² n)` random bits once, in preprocessing. … With probability at least `1-n^{-B}` … after each of the `t` assignments the structure reports
`LIS(A[1..n])`." `r` are the reported lengths; `arrAt A adv r (i+1)` is the array after assignment number `i`. No program of the library is used.

**Covered:** all choices and searches of `Probe`, `External`, `Local`, the bands, `Walk` and `Event`, the moves of the tails, the times of the builds, the
random numbers, the adversary. **Not covered:** the stored structures. A copy is the list of its point sets, and the values that the procedures read are
computed anew from the definitions. So §"Changing the copy", the repairs of the trees in `External`, (F1), (F2), and how preprocessing finds the tails are not
part of this theorem. Also not the time: `thm_cube_counts` (`CCountCube.lean`)
has the numbers of probes, of seams, of rows of the trees that are built again, and of builds, but no steps. -/
theorem thm_cube_a {B : ℝ} (hB : 1 ≤ B) : ∃ K : ℝ, ∀ n U : ℕ, 2 ≤ n → ∃ Q : ℕ, ((Q * bits (cubePar n U).M : ℕ) : ℝ) ≤ K * Real.log n ^ 2 ∧
    ∀ A, Small n U A → ∀ adv, IsAdv n U adv → ∀ t : ℕ, (t : ℝ) ≤ (n : ℝ) ^ B →
      1 - (n : ℝ) ^ (-B) ≤ Pr fun χ : Rnd (cubePar n U).M Q =>
        let c := cubePar n U
        let r := (c.run (textOps c.S c.M c.Y Q) (fun q => (χ q : ℕ)) A adv t).2
        r.length = t ∧ ∀ i < t, r[i]? = some (lisArr n (arrAt A adv r (i+1))) := by
  obtain ⟨K, hK⟩ := thm_cube_a_text hB
  refine ⟨K, fun n U hn => ?_⟩
  obtain ⟨Q, h1, h2⟩ := hK n U hn
  refine ⟨Q, h1, fun A hA adv hadv t ht => (h2 A hA adv hadv t ht).trans (Pr_mono fun χ h => ?_)⟩
  have T := true_right (c := cubePar n U) (cubePar_S hn).1 hA hadv t
  dsimp only; rw [h t le_rfl]; exact ⟨T.1, T.2.2.2⟩

end RangeLIS.PaperText
