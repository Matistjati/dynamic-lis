import RangeLIS.PaperText.ACertificateMain
import RangeLIS.PaperText.AIndex

set_option linter.style.longLine false
set_option linter.unusedVariables false

/-!
# Section 14 of paper 1: every condition of `thm:certificate`(b) is needed: the tools

`Inst` is an example for the case "Pairs", `PCond` lists the conditions of part (b); the two further corners count as two conditions.
`pairs_all`: all conditions together give `Δ = c` on the box; this is `thm_certificate_b` again. `PCond.needed` turns finitely many
computed tests into the statement that a condition is needed.

The examples are in `ACertNeededPairs.lean` (`pairs_needed`, and the two examples of Remark "needed": `rem_needed_corner`,
`rem_needed_snapshot`). The case "Weights" is in `ACertNeededWeights.lean`.
-/

namespace RangeLIS.PaperText

/-- An example: the words of the children in the present and in the snapshot, the box, four paths, the number `c`, and the numbers
`c_t` and `c_t⁰` of (eq:certified). -/
structure Inst where
  now : List (List ℕ)
  old : List (List ℕ)
  x₀ : ℕ
  x₁ : ℕ
  z₀ : ℕ
  z₁ : ℕ
  p : List ℕ
  p' : List ℕ
  q : List ℕ
  q' : List ℕ
  C : ℤ
  cs : List ℤ
  cs₀ : List ℤ

namespace Inst

variable (I : Inst)

/-- The number of children. -/
def k : ℕ := I.now.length
/-- The word of the child `t = 1, …, k`, from a list. -/
def words (L : List (List ℕ)) (t : ℕ) : List ℕ := L.getD (t - 1) []
/-- The path with the given heights. -/
def path (l : List ℕ) (t : ℕ) : ℕ := l.getD t 0

/-- What is always assumed: words, a box, and four paths with the right ends. -/
structure Base : Prop where
  pos : 1 ≤ I.k
  now : IsWord (concatW (words I.now) I.k)
  old : IsWord (concatW (words I.old) I.k)
  hX : I.x₀ ≤ I.x₁
  hZ : I.z₀ ≤ I.z₁
  h₀ : I.x₀ ≤ I.z₀
  h₁ : I.x₁ ≤ I.z₁
  hp : IsPath I.k (path I.p) I.x₀ I.z₀
  hp' : IsPath I.k (path I.p') I.x₁ I.z₁
  hq : IsPath I.k (path I.q) I.x₀ I.z₀
  hq' : IsPath I.k (path I.q') I.x₁ I.z₁

/-- `Δ` of the example. -/
noncomputable def D (x z : ℕ) : ℤ := Δ (words I.now) (words I.old) I.k x z

/-- The claim of the theorem: "Then `Δ = c` on the box `X × Z`." -/
def Claim : Prop := ∀ x z, I.x₀ ≤ x → x ≤ I.x₁ → I.z₀ ≤ z → z ≤ I.z₁ → x ≤ z → I.D x z = I.C

end Inst

/-- The conditions of `thm:certificate`(b). -/
inductive PCond where
  /-- `p` is optimal in the present -/
  | optP
  /-- `p'` is optimal in the present -/
  | optP'
  /-- `q` is optimal in the snapshot -/
  | optQ
  /-- `q'` is optimal in the snapshot -/
  | optQ'
  /-- `p ≤ p'` -/
  | ordP
  /-- `q ≤ q'` -/
  | ordQ
  /-- the first line of (eq:certified) -/
  | present
  /-- the second line of (eq:certified) -/
  | snapshot
  /-- `Δ(x₀,z₀) = c` -/
  | first
  /-- `Δ(x₁,z₁) = c` -/
  | last
  /-- "If the corridors are apart at some cut, suppose also that `Δ(x₀,z₁)` … `= c`" -/
  | upper
  /-- "If the corridors are apart at some cut, suppose also that … `Δ(x₁,z₀) = c`" -/
  | lower
  deriving DecidableEq

open Inst

/-- What a condition says about an example. -/
def PCond.Holds (I : Inst) : PCond → Prop
  | optP => pathVal (words I.now) I.k (path I.p) = transfer (concatW (words I.now) I.k) I.x₀ I.z₀
  | optP' => pathVal (words I.now) I.k (path I.p') = transfer (concatW (words I.now) I.k) I.x₁ I.z₁
  | optQ => pathVal (words I.old) I.k (path I.q) = transfer (concatW (words I.old) I.k) I.x₀ I.z₀
  | optQ' => pathVal (words I.old) I.k (path I.q') = transfer (concatW (words I.old) I.k) I.x₁ I.z₁
  | ordP => PathLE I.k (path I.p) (path I.p')
  | ordQ => PathLE I.k (path I.q) (path I.q')
  | present => ∃ c, CertLine (words I.now) (words I.old) I.k (path I.p) (path I.p') c
  | snapshot => ∃ c, CertLine (words I.now) (words I.old) I.k (path I.q) (path I.q') c
  | first => I.D I.x₀ I.z₀ = I.C
  | last => I.D I.x₁ I.z₁ = I.C
  | upper => (∃ t ≤ I.k, Apart (path I.p) (path I.p') (path I.q) (path I.q') t) → I.D I.x₀ I.z₁ = I.C
  | lower => (∃ t ≤ I.k, Apart (path I.p) (path I.p') (path I.q) (path I.q') t) → I.D I.x₁ I.z₀ = I.C

/-- **`thm:certificate`(b) once more**: the conditions of the list are those of the theorem. -/
theorem pairs_all (I : Inst) (hB : I.Base) (h : ∀ c : PCond, c.Holds I) : I.Claim := by
  obtain ⟨c, hc⟩ := h .present
  obtain ⟨c₀, hc₀⟩ := h .snapshot
  exact thm_certificate_b hB.pos hB.now hB.old
    ⟨hB.hX, hB.hZ, hB.h₀, hB.h₁, ⟨hB.hp, h .optP⟩, ⟨hB.hp', h .optP'⟩, ⟨hB.hq, h .optQ⟩, ⟨hB.hq', h .optQ'⟩, h .ordP, h .ordQ⟩
    ⟨c, c₀, hc, hc₀⟩ I.C (h .first) (h .last) fun ha => ⟨h .upper ha, h .lower ha⟩

/-! ### Checks that can be computed -/

namespace Inst

variable (I : Inst)

/-- `val` of a path, computed. -/
def valC (L : List (List ℕ)) (k : ℕ) (p : List ℕ) : ℕ := ((List.range k).map fun t => transferRec (words L (t + 1)) (path p t) (path p (t + 1))).sum
/-- `Δ`, computed. -/
def DC (x z : ℕ) : ℤ := (transferRec (concatW (words I.now) I.k) x z : ℤ) - transferRec (concatW (words I.old) I.k) x z
/-- One line of (eq:certified), as finitely many tests. -/
def LineC (p p' : List ℕ) (c : List ℤ) : Prop := ∀ t ∈ List.range I.k, ∀ a ∈ List.range (path p' t + 1), ∀ b ∈ List.range (path p' (t + 1) + 1), path p t ≤ a → path p (t + 1) ≤ b → a ≤ b →
  (transferRec (words I.now (t + 1)) a b : ℤ) - transferRec (words I.old (t + 1)) a b = c.getD t 0

instance (p p' : List ℕ) (c : List ℤ) : Decidable (I.LineC p p' c) := by unfold LineC; infer_instance

theorem pathVal_C (L : List (List ℕ)) (k : ℕ) (p : List ℕ) : pathVal (words L) k (path p) = valC L k p := by
  unfold pathVal valC
  rw [Finset.sum_range, ← List.sum_ofFn, List.range_eq_range', Nat.cast_list_sum, List.map_map]
  congr 1
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp [transfer_eq_rec, List.getElem_range']

theorem D_C (x z : ℕ) : I.D x z = I.DC x z := by simp only [D, Δ, DC, transfer_eq_rec]

theorem line_C {p p' : List ℕ} {c : List ℤ} (h : I.LineC p p' c) :
    ∃ c, CertLine (words I.now) (words I.old) I.k (path p) (path p') c :=
  ⟨fun t => c.getD (t - 1) 0, fun t ht a b h1 h2 h3 h4 h5 => by
    rw [transfer_eq_rec, transfer_eq_rec]; exact h t (List.mem_range.2 ht) a (List.mem_range.2 (by omega)) b (List.mem_range.2 (by omega)) h1 h3 h5⟩

/-- `Base`, as finitely many tests. -/
def BaseC : Prop := (1 ≤ I.k ∧ (concatW (words I.now) I.k).Nodup ∧ (∀ h ∈ concatW (words I.now) I.k, 0 < h) ∧
    (concatW (words I.old) I.k).Nodup ∧ (∀ h ∈ concatW (words I.old) I.k, 0 < h)) ∧
  (I.x₀ ≤ I.x₁ ∧ I.z₀ ≤ I.z₁ ∧ I.x₀ ≤ I.z₀ ∧ I.x₁ ≤ I.z₁) ∧
  ((path I.p 0 = I.x₀ ∧ path I.p I.k = I.z₀) ∧ (path I.p' 0 = I.x₁ ∧ path I.p' I.k = I.z₁) ∧
    (path I.q 0 = I.x₀ ∧ path I.q I.k = I.z₀) ∧ (path I.q' 0 = I.x₁ ∧ path I.q' I.k = I.z₁)) ∧
  ∀ t < I.k, path I.p t ≤ path I.p (t + 1) ∧ path I.p' t ≤ path I.p' (t + 1) ∧ path I.q t ≤ path I.q (t + 1) ∧ path I.q' t ≤ path I.q' (t + 1)

instance : Decidable I.BaseC := by unfold BaseC; infer_instance

theorem base_C (h : I.BaseC) : I.Base := by
  obtain ⟨⟨a1, a2, a3, a4, a5⟩, ⟨b1, b2, b3, b4⟩, ⟨⟨c1, c2⟩, ⟨c3, c4⟩, ⟨c5, c6⟩, c7, c8⟩, d⟩ := h
  exact ⟨a1, ⟨a2, a3⟩, ⟨a4, a5⟩, b1, b2, b3, b4, ⟨c1, c2, fun t ht => (d t ht).1⟩, ⟨c3, c4, fun t ht => (d t ht).2.1⟩,
    ⟨c5, c6, fun t ht => (d t ht).2.2.1⟩, ⟨c7, c8, fun t ht => (d t ht).2.2.2⟩⟩

end Inst

/-- The conditions, as finitely many tests. -/
def PCond.HoldsC (I : Inst) : PCond → Prop
  | optP => valC I.now I.k I.p = transferRec (concatW (words I.now) I.k) I.x₀ I.z₀
  | optP' => valC I.now I.k I.p' = transferRec (concatW (words I.now) I.k) I.x₁ I.z₁
  | optQ => valC I.old I.k I.q = transferRec (concatW (words I.old) I.k) I.x₀ I.z₀
  | optQ' => valC I.old I.k I.q' = transferRec (concatW (words I.old) I.k) I.x₁ I.z₁
  | ordP => ∀ t ≤ I.k, path I.p t ≤ path I.p' t
  | ordQ => ∀ t ≤ I.k, path I.q t ≤ path I.q' t
  | present => I.LineC I.p I.p' I.cs
  | snapshot => I.LineC I.q I.q' I.cs₀
  | first => I.DC I.x₀ I.z₀ = I.C
  | last => I.DC I.x₁ I.z₁ = I.C
  | upper => (∀ t ≤ I.k, max (path I.p t) (path I.q t) ≤ min (path I.p' t) (path I.q' t)) ∨ I.DC I.x₀ I.z₁ = I.C
  | lower => (∀ t ≤ I.k, max (path I.p t) (path I.q t) ≤ min (path I.p' t) (path I.q' t)) ∨ I.DC I.x₁ I.z₀ = I.C

instance (I : Inst) (c : PCond) : Decidable (c.HoldsC I) := by cases c <;> unfold PCond.HoldsC <;> infer_instance

theorem PCond.holds_C (I : Inst) (c : PCond) (h : c.HoldsC I) : c.Holds I := by
  cases c <;> simp only [Holds, HoldsC] at h ⊢
  case optP | optP' | optQ | optQ' => rw [pathVal_C, transfer_eq_rec, h]
  case ordP | ordQ => exact h
  case present | snapshot => exact I.line_C h
  case first | last => rw [D_C, h]
  case upper | lower =>
    rintro ⟨t, ht, ha⟩
    rcases h with h | h
    · have := h t ht
      exact absurd ⟨max (path I.p t) (path I.q t), by omega, by omega⟩ ha
    · rw [D_C]; exact h

/-- To show that `c` is needed: an example that passes all other tests, and a pair of the box where `Δ` is not `c`. -/
theorem PCond.needed (c : PCond) (I : Inst) (hB : I.BaseC) (h : ∀ c', c' ≠ c → c'.HoldsC I) (x z : ℕ)
    (hx : (I.x₀ ≤ x ∧ x ≤ I.x₁) ∧ (I.z₀ ≤ z ∧ z ≤ I.z₁) ∧ x ≤ z ∧ I.DC x z ≠ I.C) :
    ∃ I : Inst, I.Base ∧ (∀ c', c' ≠ c → c'.Holds I) ∧ ¬ I.Claim :=
  ⟨I, I.base_C hB, fun c' hc => c'.holds_C I (h c' hc), fun hcl => hx.2.2.2 (by
    rw [← I.D_C]; exact hcl x z hx.1.1 hx.1.2 hx.2.1.1 hx.2.1.2 hx.2.2.1)⟩

end RangeLIS.PaperText
