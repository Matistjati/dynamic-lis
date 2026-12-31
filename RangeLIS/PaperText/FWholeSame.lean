import RangeLIS.PaperText.FWholeHist
import RangeLIS.PaperText.EAnswers

/-!
# The counted program and the algorithm of `text_answers` give the same answers

`text_answers` (`E*.lean`) is about an algorithm `Whole.play` without costs, where five values are taken from their definitions.  The counted program is another definition.  Here both get **the same random numbers**, the words of one tape, and play against the
same adversary.  Where both are right, their lists of answers are equal, since each is the list of the true answers (`truth`); the adversary then has made the same requests to both.
-/

namespace RangeLIS.PaperText.Below
open RangeLIS.BelowHalf RangeLIS.Steps
open RangeLIS.BelowHalf.Odds (tapes numBits numDraws wordBits wordsS drawS drawS_val card_words card_tapes)
open RangeLIS.Headline (prob)
open RangeLIS.PaperText.E (Adversary lisT Op Done)

/-! ### The true run -/

/-- One operation with the right answer: the array and the answers so far, the newest first. -/
def truth (adv : Adversary) (x : (ℕ → ℤ) × List (Option ℕ)) : (ℕ → ℤ) × List (Option ℕ) :=
  match adv x.2 with
  | .assign h y => (Function.update x.1 h y, none :: x.2)
  | .report l r => (x.1, some (lisT x.1 l r) :: x.2)

/-- The run of `text_answers`, as long as it is right, is the true run. -/
theorem whole_truth {g : Whole.Par} {Q : ℕ} {χ : Fin Q → ℕ} {A : ℕ → ℤ} {adv : Adversary} {t : ℕ} (h : Whole.AllRight g χ A adv t) :
    ∀ s ≤ t, (Whole.play g χ A adv s).2 = (truth adv)^[s] (A, [])
  | 0, _ => rfl
  | s + 1, hs => by
    have ih := whole_truth h s (by omega)
    have now := h s (by omega)
    rw [Function.iterate_succ_apply', ← ih]
    change (Whole.operate (adv (Whole.play g χ A adv s).2.2) (Whole.play g χ A adv s)).2 = _
    generalize Whole.play g χ A adv s = x at now
    obtain ⟨σ, A', seen⟩ := x
    unfold truth
    dsimp only at now ⊢
    cases e : adv seen with
    | assign p y => rfl
    | report l r =>
      change (A', some (σ.ask l r) :: seen) = (A', some (lisT A' l r) :: seen)
      rw [now l r e]

/-- The run of a counted program, if it is right, is the true run: its answers in order, behind those that were there. -/
theorem program_truth {S : Service (List Bool)} {adv : Adversary} : ∀ (t : ℕ) (σ : S.State) (A : ℕ → ℤ) (seen : List (Option ℕ)), E.AllRight (E.play S adv t σ A seen) →
    ((E.play S adv t σ A seen).map Done.ans).reverse ++ seen = ((truth adv)^[t] (A, seen)).2
  | 0, _, _, _, _ => rfl
  | t + 1, σ, A, seen, h => by
    rw [Function.iterate_succ_apply]
    unfold E.play at h ⊢
    cases e : adv seen with
    | assign p y =>
      rw [e] at h
      have := program_truth t _ _ _ fun x hx => h x (List.mem_cons_of_mem _ hx)
      rw [show truth adv (A, seen) = (Function.update A p y, none :: seen) by unfold truth; simp only [e]]
      simpa using this
    | report l r =>
      rw [e] at h
      have now : some (S.ask σ (l - 1) (r - 1)).val = some (lisT A l r) := h _ List.mem_cons_self l r rfl
      have := program_truth t _ _ _ fun x hx => h x (List.mem_cons_of_mem _ hx)
      rw [show truth adv (A, seen) = (A, some (lisT A l r) :: seen) by unfold truth; simp only [e]]
      rw [now] at this
      simpa [now] using this

/-! ### The same random numbers -/

/-- The library and the text draw the same number of words, of the same size: `8(3B+12)b` numbers with `b = ⌈log₂ 64(n+2)⌉` bits. -/
theorem draws_eq (a n : ℕ) : QQ a n = numDraws a a n ∧ bits n = wordBits n := by
  have h : bits n = wordBits n := rfl
  refine ⟨?_, h⟩
  unfold QQ numDraws
  rw [h]; ring

theorem right_words {g : Whole.Par} {A : ℕ → ℤ} {adv : Adversary} {t : ℕ} (ws : List ℕ) {Q : ℕ} (χ : Fin Q → ℕ) (e : List.ofFn χ = ws) (h : Whole.AllRight g χ A adv t) : Whole.AllRight g (chiOf ws) A adv t := by
  have l : Q = ws.length := by rw [← e, List.length_ofFn]
  subst l
  have : χ = chiOf ws := List.ofFn_injective (e.trans (ofFn_chi ws).symm)
  rwa [← this]

/-- The words of a uniform tape are uniform and independent, as a statement about `prob`. -/
theorem prob_words (d b : ℕ) (q : List ℕ → Prop) : prob (Finset.univ : Finset (Omega d b)) (fun χ => q (List.ofFn (num χ))) = prob (tapes (d * b)) fun w => q (wordsS b d w).val := by
  classical
  have cw := card_words d b q
  have c1 : (Finset.univ : Finset (Omega d b)).card = (tapes (d * b)).card := by
    rw [card_tapes, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul, Nat.mul_comm]
  unfold prob
  rw [c1]
  exact congrArg (fun k : ℕ => (k : ℝ) / (tapes (d * b)).card) cw.symm

/-- `text_answers` with the words of the tape as its random numbers. -/
theorem text_answers_tape {B : ℝ} (hB : 1 ≤ B) {n : ℕ} (hn : 1 ≤ n) (A : ℕ → ℤ) (adv : Adversary) (valid : ∀ seen, (adv seen).In n) (t : ℕ) (ht : (t : ℝ) ≤ (n : ℝ) ^ B) :
    1 - (n : ℝ) ^ (-B) ≤ prob (tapes (numBits ⌈B⌉₊ ⌈B⌉₊ n)) fun w => Whole.AllRight (Whole.textPar n) (chiOf (drawS ⌈B⌉₊ ⌈B⌉₊ n w).val) A adv t := by
  have main := text_answers B hB hn A adv valid t ht
  obtain ⟨e1, e2⟩ := draws_eq ⌈B⌉₊ n
  rw [e1, e2] at main
  let q : List ℕ → Prop := fun ws => Whole.AllRight (Whole.textPar n) (chiOf ws) A adv t
  have up := E.prob_up (Finset.univ : Finset (Omega (numDraws ⌈B⌉₊ ⌈B⌉₊ n) (wordBits n))) (p := fun χ => Whole.AllRight (Whole.textPar n) (num χ) A adv t)
    (q := fun χ => q (List.ofFn (num χ))) fun χ h => right_words _ (num χ) rfl h
  refine (main.trans up).trans ((prob_words _ _ q).le.trans (E.prob_up _ fun w h => ?_))
  change q (drawS ⌈B⌉₊ ⌈B⌉₊ n w).val
  rw [drawS_val]
  exact h

/-- Two events with probability at least `1 - q` each happen together with probability at least `1 - 2q`. -/
theorem prob_both {Ω : Type*} {space : Finset Ω} (ne : space.Nonempty) {p₁ p₂ : Ω → Prop} {q : ℝ} (h1 : 1 - q ≤ prob space p₁) (h2 : 1 - q ≤ prob space p₂) : 1 - 2 * q ≤ prob space fun w => p₁ w ∧ p₂ w := by
  classical
  have c0 : (0 : ℝ) < space.card := by exact_mod_cast ne.card_pos
  unfold prob at h1 h2 ⊢
  rw [le_div_iff₀ c0] at h1 h2 ⊢
  have a := Finset.card_union_add_card_inter (space.filter p₁) (space.filter p₂)
  have b : (space.filter p₁ ∪ space.filter p₂).card ≤ space.card := Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  rw [← Finset.filter_and] at a
  have : ((space.filter p₁).card : ℝ) + (space.filter p₂).card ≤ space.card + (space.filter fun w => p₁ w ∧ p₂ w).card := by
    have : (space.filter p₁).card + (space.filter p₂).card ≤ space.card + (space.filter fun w => p₁ w ∧ p₂ w).card := by omega
    exact_mod_cast this
  have f1 : ((space.filter p₁).card : ℝ) = ((@Finset.filter Ω p₁ (fun a => Classical.propDecidable (p₁ a)) space).card : ℝ) := by congr!
  have f2 : ((space.filter p₂).card : ℝ) = ((@Finset.filter Ω p₂ (fun a => Classical.propDecidable (p₂ a)) space).card : ℝ) := by congr!
  have f3 : ((space.filter fun w => p₁ w ∧ p₂ w).card : ℝ) = ((@Finset.filter Ω (fun w => p₁ w ∧ p₂ w) (fun a => Classical.propDecidable _) space).card : ℝ) := by congr!
  rw [← f1] at h1; rw [← f2] at h2; rw [← f3]
  linarith

/-- **The same answers.**  A counted program `S` that is right with probability at least `1 - n^(-B)` gives, with probability at least `1 - 2n^(-B)` over one tape, the same list of answers as the algorithm of `text_answers` with the words of that tape, against
the same adversary; and all of them are right. -/
theorem same_answers {B : ℝ} (hB : 1 ≤ B) {n : ℕ} (hn : 1 ≤ n) (A : ℕ → ℤ) (adv : Adversary) (valid : ∀ seen, (adv seen).In n) (t : ℕ) (ht : (t : ℝ) ≤ (n : ℝ) ^ B) {S : Service (List Bool)} (start : List Bool → S.State)
    (right : 1 - (n : ℝ) ^ (-B) ≤ prob (tapes (numBits ⌈B⌉₊ ⌈B⌉₊ n)) fun w => E.AllRight (E.play S adv t (start w) A [])) :
    1 - 2 * (n : ℝ) ^ (-B) ≤ prob (tapes (numBits ⌈B⌉₊ ⌈B⌉₊ n)) fun w => E.AllRight (E.play S adv t (start w) A []) ∧
      ((E.play S adv t (start w) A []).map Done.ans).reverse = (Whole.play (Whole.textPar n) (chiOf (drawS ⌈B⌉₊ ⌈B⌉₊ n w).val) A adv t).2.2 := by
  refine (prob_both (Odds.tapes_nonempty _) right (text_answers_tape hB hn A adv valid t ht)).trans (E.prob_up _ fun w h => ⟨h.1, ?_⟩)
  have a := program_truth t (start w) A [] h.1
  rw [List.append_nil] at a
  rw [a, whole_truth h.2 t le_rfl]

end RangeLIS.PaperText.Below
