import RangeLIS.PaperText.ACertNeeded

set_option linter.style.longLine false
set_option linter.unusedVariables false

/-!
# Section 14 of paper 1: every condition of `thm:certificate`(a) is needed

The case "Weights", in the same way as `ACertNeeded.lean` and `ACertNeededPairs.lean`.
-/

namespace RangeLIS.PaperText

open Inst

/-- An example in the case "Weights": `om` lists the weights `ω(0), ω(1), …`. -/
structure WInst extends Inst where
  om : List ℤ

namespace WInst

variable (I : WInst)

/-- The weights. -/
def ω (z : ℕ) : ℤ := I.om.getD z 0

/-- What is always assumed: words, `X`, `Z` with `x₁ ≤ z₁`, and four paths with the right starts and with ends in `Z`. -/
structure Base : Prop where
  pos : 1 ≤ I.k
  now : IsWord (concatW (words I.now) I.k)
  old : IsWord (concatW (words I.old) I.k)
  hX : I.x₀ ≤ I.x₁
  hZ : I.z₀ ≤ I.z₁
  hXZ : I.x₁ ≤ I.z₁
  hp : IsPath I.k (path I.p) I.x₀ (path I.p I.k) ∧ I.z₀ ≤ path I.p I.k ∧ path I.p I.k ≤ I.z₁
  hp' : IsPath I.k (path I.p') I.x₁ (path I.p' I.k) ∧ I.z₀ ≤ path I.p' I.k ∧ path I.p' I.k ≤ I.z₁
  hq : IsPath I.k (path I.q) I.x₀ (path I.q I.k) ∧ I.z₀ ≤ path I.q I.k ∧ path I.q I.k ≤ I.z₁
  hq' : IsPath I.k (path I.q') I.x₁ (path I.q' I.k) ∧ I.z₀ ≤ path I.q' I.k ∧ path I.q' I.k ≤ I.z₁

/-- `g - g⁰`. -/
noncomputable def G (x : ℕ) : ℤ :=
  gain (concatW (words I.now) I.k) I.z₀ I.z₁ I.ω x - gain (concatW (words I.old) I.k) I.z₀ I.z₁ I.ω x

/-- The claim: "then `g - g⁰ = c` on `X`". -/
def Claim : Prop := ∀ x, I.x₀ ≤ x → x ≤ I.x₁ → I.G x = I.C

/-- `p` has the largest value for the start `x`, among the paths with allowed ends, for the words `L`. -/
def Best (L : List (List ℕ)) (x : ℕ) (p : List ℕ) : Prop := ∀ π, IsPath I.k π x (π I.k) → I.z₀ ≤ π I.k → π I.k ≤ I.z₁ →
  pathVal (words L) I.k π + I.ω (π I.k) ≤ pathVal (words L) I.k (path p) + I.ω (path p I.k)

end WInst

/-- The conditions of `thm:certificate`(a): the four paths are optimal, `p ≤ p'` and `q ≤ q'`, the two lines of (eq:certified), and
"`g - g⁰` has the same value `c` at `x₀` and at `x₁`" as two conditions. -/
inductive WCond where
  | optP | optP' | optQ | optQ' | ordP | ordQ | present | snapshot | first | last
  deriving DecidableEq

/-- What a condition says about an example. -/
def WCond.Holds (I : WInst) : WCond → Prop
  | optP => I.Best I.now I.x₀ I.p
  | optP' => I.Best I.now I.x₁ I.p'
  | optQ => I.Best I.old I.x₀ I.q
  | optQ' => I.Best I.old I.x₁ I.q'
  | ordP => PathLE I.k (path I.p) (path I.p')
  | ordQ => PathLE I.k (path I.q) (path I.q')
  | present => ∃ c, CertLine (words I.now) (words I.old) I.k (path I.p) (path I.p') c
  | snapshot => ∃ c, CertLine (words I.now) (words I.old) I.k (path I.q) (path I.q') c
  | first => I.G I.x₀ = I.C
  | last => I.G I.x₁ = I.C

/-- **`thm:certificate`(a) once more**: the conditions of the list are those of the theorem. -/
theorem weights_all (I : WInst) (hB : I.Base) (h : ∀ c : WCond, c.Holds I) : I.Claim := by
  obtain ⟨c, hc⟩ := h .present
  obtain ⟨c₀, hc₀⟩ := h .snapshot
  exact thm_certificate_a hB.pos hB.now hB.old
    ⟨hB.hX, hB.hZ, hB.hXZ, ⟨hB.hp, h .optP⟩, ⟨hB.hp', h .optP'⟩, ⟨hB.hq, h .optQ⟩, ⟨hB.hq', h .optQ'⟩, h .ordP, h .ordQ⟩
    ⟨c, c₀, hc, hc₀⟩ I.C (h .first) (h .last)

/-! ### Checks that can be computed -/

/-- The maximum of `f` on `lo, …, lo+d`. -/
def maxC (f : ℕ → ℤ) (lo : ℕ) : ℕ → ℤ
  | 0 => f lo
  | d + 1 => max (maxC f lo d) (f (lo + d + 1))

theorem maxC_spec (f : ℕ → ℤ) (lo : ℕ) : ∀ d, IsGreatest {v | ∃ z, (lo ≤ z ∧ z ≤ lo + d) ∧ f z = v} (maxC f lo d)
  | 0 => by
    refine ⟨⟨lo, by omega, rfl⟩, ?_⟩
    rintro v ⟨z, hz, rfl⟩
    obtain rfl : z = lo := by omega
    exact le_rfl
  | d + 1 => by
    obtain ⟨⟨z, hz, h1⟩, h2⟩ := maxC_spec f lo d
    refine ⟨?_, ?_⟩
    · rcases le_total (maxC f lo d) (f (lo + d + 1)) with h | h
      · exact ⟨lo + d + 1, by omega, (max_eq_right h).symm⟩
      · exact ⟨z, by omega, h1.trans (max_eq_left h).symm⟩
    · rintro v ⟨y, hy, rfl⟩
      rcases Nat.eq_or_lt_of_le hy.2 with h | h
      · rw [h]; exact le_max_right _ _
      · exact le_max_of_le_left (h2 ⟨y, ⟨hy.1, by omega⟩, rfl⟩)

namespace WInst

variable (I : WInst)

/-- `g` for the words `L`, computed. -/
def gC (L : List (List ℕ)) (x : ℕ) : ℤ :=
  maxC (fun z => (transferRec (concatW (words L) I.k) x z : ℤ) + I.ω z) (max x I.z₀) (I.z₁ - max x I.z₀)

theorem gain_C (L : List (List ℕ)) {x : ℕ} (hz : I.z₀ ≤ I.z₁) (hx : x ≤ I.z₁) :
    gain (concatW (words L) I.k) I.z₀ I.z₁ I.ω x = I.gC L x := by
  refine (gain_isGreatest hz hx).unique ?_
  have h := maxC_spec (fun z => (transferRec (concatW (words L) I.k) x z : ℤ) + I.ω z) (max x I.z₀) (I.z₁ - max x I.z₀)
  have e : {v | ∃ z, (I.z₀ ≤ z ∧ z ≤ I.z₁) ∧ x ≤ z ∧ (transfer (concatW (words L) I.k) x z : ℤ) + I.ω z = v} =
      {v | ∃ z, (max x I.z₀ ≤ z ∧ z ≤ max x I.z₀ + (I.z₁ - max x I.z₀)) ∧ (transferRec (concatW (words L) I.k) x z : ℤ) + I.ω z = v} := by
    ext v
    constructor
    · rintro ⟨z, h1, h2, h3⟩; exact ⟨z, by omega, by rw [← transfer_eq_rec]; exact h3⟩
    · rintro ⟨z, h1, h3⟩; exact ⟨z, by omega, by omega, by rw [transfer_eq_rec]; exact h3⟩
  rw [e]; exact h

theorem best_C (L : List (List ℕ)) (hk : 1 ≤ I.k) (hW : IsWord (concatW (words L) I.k)) {x : ℕ} {p : List ℕ} (hz : I.z₀ ≤ I.z₁) (hx : x ≤ I.z₁)
    (h : (valC L I.k p : ℤ) + I.ω (path p I.k) = I.gC L x) : I.Best L x p := fun π h1 h2 h3 => by
  have h4 : x ≤ π I.k := Corridor.Cert.path_le (isPath_iff.1 h1)
  have h5 := (path_max hk hW h4).2 ⟨π, h1, rfl⟩
  have h6 := (gain_isGreatest (w := concatW (words L) I.k) (ω := I.ω) hz hx).2 ⟨π I.k, ⟨h2, h3⟩, h4, rfl⟩
  rw [pathVal_C, h, ← I.gain_C L hz hx]; omega

/-- `Base`, as finitely many tests. -/
def BaseC : Prop := (1 ≤ I.k ∧ (concatW (words I.now) I.k).Nodup ∧ (∀ h ∈ concatW (words I.now) I.k, 0 < h) ∧
    (concatW (words I.old) I.k).Nodup ∧ (∀ h ∈ concatW (words I.old) I.k, 0 < h)) ∧
  (I.x₀ ≤ I.x₁ ∧ I.z₀ ≤ I.z₁ ∧ I.x₁ ≤ I.z₁) ∧
  ((path I.p 0 = I.x₀ ∧ I.z₀ ≤ path I.p I.k ∧ path I.p I.k ≤ I.z₁) ∧ (path I.p' 0 = I.x₁ ∧ I.z₀ ≤ path I.p' I.k ∧ path I.p' I.k ≤ I.z₁) ∧
    (path I.q 0 = I.x₀ ∧ I.z₀ ≤ path I.q I.k ∧ path I.q I.k ≤ I.z₁) ∧ (path I.q' 0 = I.x₁ ∧ I.z₀ ≤ path I.q' I.k ∧ path I.q' I.k ≤ I.z₁)) ∧
  ∀ t < I.k, path I.p t ≤ path I.p (t + 1) ∧ path I.p' t ≤ path I.p' (t + 1) ∧ path I.q t ≤ path I.q (t + 1) ∧ path I.q' t ≤ path I.q' (t + 1)

instance : Decidable I.BaseC := by unfold BaseC; infer_instance

theorem base_C (h : I.BaseC) : I.Base := by
  obtain ⟨⟨a1, a2, a3, a4, a5⟩, ⟨b1, b2, b3⟩, ⟨⟨c1, c2⟩, ⟨c3, c4⟩, ⟨c5, c6⟩, c7, c8⟩, d⟩ := h
  exact ⟨a1, ⟨a2, a3⟩, ⟨a4, a5⟩, b1, b2, b3, ⟨⟨c1, rfl, fun t ht => (d t ht).1⟩, c2⟩, ⟨⟨c3, rfl, fun t ht => (d t ht).2.1⟩, c4⟩,
    ⟨⟨c5, rfl, fun t ht => (d t ht).2.2.1⟩, c6⟩, ⟨⟨c7, rfl, fun t ht => (d t ht).2.2.2⟩, c8⟩⟩

end WInst

/-- The conditions, as finitely many tests. -/
def WCond.HoldsC (I : WInst) : WCond → Prop
  | optP => (valC I.now I.k I.p : ℤ) + I.ω (path I.p I.k) = I.gC I.now I.x₀
  | optP' => (valC I.now I.k I.p' : ℤ) + I.ω (path I.p' I.k) = I.gC I.now I.x₁
  | optQ => (valC I.old I.k I.q : ℤ) + I.ω (path I.q I.k) = I.gC I.old I.x₀
  | optQ' => (valC I.old I.k I.q' : ℤ) + I.ω (path I.q' I.k) = I.gC I.old I.x₁
  | ordP => ∀ t ≤ I.k, path I.p t ≤ path I.p' t
  | ordQ => ∀ t ≤ I.k, path I.q t ≤ path I.q' t
  | present => I.LineC I.p I.p' I.cs
  | snapshot => I.LineC I.q I.q' I.cs₀
  | first => I.gC I.now I.x₀ - I.gC I.old I.x₀ = I.C
  | last => I.gC I.now I.x₁ - I.gC I.old I.x₁ = I.C

instance (I : WInst) (c : WCond) : Decidable (c.HoldsC I) := by cases c <;> unfold WCond.HoldsC <;> infer_instance

theorem WCond.holds_C (I : WInst) (hB : I.Base) (c : WCond) (h : c.HoldsC I) : c.Holds I := by
  have h1 := hB.hX.trans hB.hXZ
  cases c <;> simp only [Holds, HoldsC] at h ⊢
  case optP => exact I.best_C _ hB.pos hB.now hB.hZ h1 h
  case optP' => exact I.best_C _ hB.pos hB.now hB.hZ hB.hXZ h
  case optQ => exact I.best_C _ hB.pos hB.old hB.hZ h1 h
  case optQ' => exact I.best_C _ hB.pos hB.old hB.hZ hB.hXZ h
  case ordP | ordQ => exact h
  case present | snapshot => exact I.line_C h
  case first => rw [WInst.G, I.gain_C _ hB.hZ h1, I.gain_C _ hB.hZ h1, h]
  case last => rw [WInst.G, I.gain_C _ hB.hZ hB.hXZ, I.gain_C _ hB.hZ hB.hXZ, h]

theorem WCond.needed (c : WCond) (I : WInst) (hB : I.BaseC) (h : ∀ c' ∈ [WCond.optP, .optP', .optQ, .optQ', .ordP, .ordQ, .present, .snapshot,
    .first, .last], c' ≠ c → c'.HoldsC I) (x : ℕ) (hx : (I.x₀ ≤ x ∧ x ≤ I.x₁) ∧ I.gC I.now x - I.gC I.old x ≠ I.C) :
    ∃ I : WInst, I.Base ∧ (∀ c', c' ≠ c → c'.Holds I) ∧ ¬ I.Claim :=
  ⟨I, I.base_C hB, fun c' hc => c'.holds_C I (I.base_C hB) (h c' (by cases c' <;> decide) hc), fun hcl => hx.2 (by
    have hB := I.base_C hB
    rw [← I.gain_C _ hB.hZ (hx.1.2.trans hB.hXZ), ← I.gain_C _ hB.hZ (hx.1.2.trans hB.hXZ)]
    exact hcl x hx.1.1 hx.1.2)⟩

/-- **Every single condition of `thm:certificate`(a) is needed**: for each there are words, weights and four paths such that all other
conditions hold, but `g - g⁰ = c` is false for a start in `X`. (The last number of an example is this start.) -/
theorem weights_needed (c : WCond) : ∃ I : WInst, I.Base ∧ (∀ c', c' ≠ c → c'.Holds I) ∧ ¬ I.Claim := by
  match c with
  | .optP =>
    exact WCond.needed _ ⟨⟨[[3], [1]], [[], []], 0, 2, 1, 3, [0, 3, 3], [2, 3, 3], [0, 1, 1], [2, 2, 2], 1, [1, 0], [0, 0]⟩, [2, 1, -1, -1]⟩
      (by decide) (by decide) 1 (by decide)
  | .optP' =>
    exact WCond.needed _ ⟨⟨[[3], [2, 1]], [[], [2, 3, 1]], 0, 2, 1, 3, [0, 0, 1], [2, 2, 2], [0, 0, 3], [2, 2, 3], 0, [0, 0], [0, -1]⟩, [1, 2, 1, 1]⟩
      (by decide) (by decide) 1 (by decide)
  | .optQ =>
    exact WCond.needed _ ⟨⟨[[], []], [[3], [1]], 0, 2, 1, 3, [0, 1, 1], [2, 2, 2], [0, 3, 3], [2, 3, 3], -1, [0, 0], [-1, 0]⟩, [2, 1, -1, -1]⟩
      (by decide) (by decide) 1 (by decide)
  | .optQ' =>
    exact WCond.needed _ ⟨⟨[[], [2, 3, 1]], [[3], [2, 1]], 0, 2, 1, 3, [0, 0, 3], [2, 2, 3], [0, 0, 1], [2, 2, 2], 0, [0, 1], [0, 0]⟩, [1, 2, 1, 1]⟩
      (by decide) (by decide) 1 (by decide)
  | .ordP =>
    exact WCond.needed _ ⟨⟨[[], [1, 3], [2]], [[], [], [2]], 0, 2, 4, 4, [0, 0, 4, 4], [2, 2, 3, 4], [0, 1, 1, 4], [2, 2, 2, 4], 1, [0, 0, 0], [0, 0, 0]⟩, [0, 0, 0, 0, 0]⟩
      (by decide) (by decide) 1 (by decide)
  | .ordQ =>
    exact WCond.needed _ ⟨⟨[[], [], [2]], [[], [1, 3], [2]], 0, 2, 4, 4, [0, 1, 1, 4], [2, 2, 2, 4], [0, 0, 4, 4], [2, 2, 3, 4], -1, [0, 0, 0], [0, 0, 0]⟩, [0, 0, 0, 0, 0]⟩
      (by decide) (by decide) 1 (by decide)
  | .present =>
    exact WCond.needed _ ⟨⟨[[3, 2, 1]], [[2]], 0, 2, 1, 3, [0, 1], [2, 3], [0, 2], [2, 2], 1, [], [0]⟩, [0, 0, -1, -1]⟩
      (by decide) (by decide) 1 (by decide)
  | .snapshot =>
    exact WCond.needed _ ⟨⟨[[2]], [[3, 2, 1]], 0, 2, 1, 3, [0, 2], [2, 2], [0, 1], [2, 3], -1, [0], []⟩, [0, 0, -1, -1]⟩
      (by decide) (by decide) 1 (by decide)
  | .first =>
    exact WCond.needed _ ⟨⟨[[2]], [[]], 0, 1, 0, 2, [0, 2], [1, 2], [0, 0], [1, 1], 1, [1], [0]⟩, [0, -1, -1]⟩
      (by decide) (by decide) 0 (by decide)
  | .last =>
    exact WCond.needed _ ⟨⟨[[1]], [[1, 2]], 0, 1, 0, 2, [0, 0], [1, 1], [0, 2], [1, 2], 0, [0], [-1]⟩, [1, -1, -1]⟩
      (by decide) (by decide) 1 (by decide)

/-- All conditions together are possible, also with corridors that are apart. -/
example : ∃ I : WInst, I.Base ∧ (∀ c : WCond, c.Holds I) ∧ ∃ t ≤ I.k, Apart (path I.p) (path I.p') (path I.q) (path I.q') t := by
  have hB : WInst.Base ⟨⟨[[2], [], [3]], [[], [], []], 0, 1, 3, 4, [0, 2, 2, 3], [1, 2, 2, 4], [0, 0, 3, 3], [1, 1, 4, 4], 2, [1, 0, 1],
    [0, 0, 0]⟩, []⟩ := WInst.base_C _ (by decide)
  exact ⟨_, hB, fun c => c.holds_C _ hB (by cases c <;> decide), 1, by decide, fun ⟨h, h1, h2⟩ => absurd (h1.1.trans h2.2) (by decide)⟩

end RangeLIS.PaperText
