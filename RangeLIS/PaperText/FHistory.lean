import RangeLIS.PaperText.FTurn
import RangeLIS.PaperText.FOnePair

/-!
# Lemma "All pairs" (a section of an earlier version of the text) and the paragraph "The true history"

The adversary is a function from the answers so far to the next operation.  The true history is the sequence of
operations that arises if every answer is right.  It is defined here without the random numbers, so it is fixed
before they are drawn.  The rectangles in use may depend on the random numbers in any way: the event says that *all*
high rectangles that satisfy the conditions of "in use" are good.
-/

namespace RangeLIS.PaperText.Below
open Finset RangeLIS.BelowHalf

/-- The outer world of the structure: the file (deterministic, Lemma "File") turns an operation into a sequence of
events, and `ans` is the right answer. -/
structure World (Op Ans : Type) where
  /-- states of array and file -/
  F : Type
  init : F
  /-- the points of a state -/
  pts : F → Finset Pt
  /-- the events of an operation -/
  evs : F → Op → List Ev
  next : F → Op → F
  /-- the right answer to an operation -/
  ans : F → Op → Ans

namespace World
variable {Op Ans : Type} (W : World Op Ans) (adv : List Ans → Op)

/-- **The true history**: state and answers after `t` operations, if every answer is right. -/
def hist : ℕ → W.F × List Ans
  | 0 => (W.init, [])
  | t + 1 =>
    (W.next (hist t).1 (adv (hist t).2), (hist t).2 ++ [W.ans (hist t).1 (adv (hist t).2)])

/-- The events of the first `t` operations of the true history. -/
def events : ℕ → List Ev
  | 0 => []
  | t + 1 => events t ++ W.evs (W.hist adv t).1 (adv (W.hist adv t).2)

/-- What Lemma "File" says and what is used here: the points are always in different slots and heights, each event
is possible when it comes, the events lead to the next state, and an operation has at most `4X` events. -/
structure Ok (X : ℕ) : Prop where
  one : OneEach (W.pts W.init)
  run : ∀ f o, OneEach (W.pts f) → OkRun (W.pts f) (W.evs f o)
  next : ∀ f o, W.pts (W.next f o) = runEv (W.pts f) (W.evs f o)
  few : ∀ f o, (W.evs f o).length ≤ 4 * X

variable {W adv}

theorem Ok.hist {X : ℕ} (h : W.Ok X) : ∀ t, OkRun (W.pts W.init) (W.events adv t) ∧
    W.pts (W.hist adv t).1 = runEv (W.pts W.init) (W.events adv t) ∧ (W.events adv t).length ≤ 4 * X * t
  | 0 => ⟨trivial, rfl, by simp [events]⟩
  | t + 1 => by
    obtain ⟨h1, h2, h3⟩ := Ok.hist h t
    have h4 := h1.one h.one
    refine ⟨okRun_append.2 ⟨h1, ?_⟩, ?_, ?_⟩
    · rw [← h2]; exact h.run _ _ (h2 ▸ h4)
    · rw [World.events, runEv_append, ← h2]; exact h.next _ _
    · rw [World.events, List.length_append]
      have := h.few (W.hist adv t).1 (adv (W.hist adv t).2)
      rw [Nat.mul_succ]; omega

end World

/-! ### Dates and rectangles in use -/

/-- The points at the date `d` (after `d` events), in the grid or in the turned grid. -/
def ptsAt (X n : ℕ) (P : Finset Pt) (es : List Ev) (g : Bool) (d : ℕ) : Finset Pt :=
  if g then turn X n (runEv P (es.take d)) else runEv P (es.take d)

/-- The events between two dates, in the grid or in the turned grid. -/
def evsAt (X n : ℕ) (es : List Ev) (g : Bool) (d₀ d : ℕ) : List Ev :=
  if g then ((es.take d).drop d₀).map (Ev.turn X n) else (es.take d).drop d₀

theorem ptsAt_run {X n : ℕ} {P : Finset Pt} {es : List Ev} (h : OkRun P es) (hP : OneEach P) (g : Bool)
    {d₀ d : ℕ} (hd : d₀ ≤ d) : OneEach (ptsAt X n P es g d₀) ∧
      OkRun (ptsAt X n P es g d₀) (evsAt X n es g d₀ d) ∧
      ptsAt X n P es g d = runEv (ptsAt X n P es g d₀) (evsAt X n es g d₀ d) := by
  obtain ⟨h1, h2, h3⟩ := between_dates h hd
  have h4 := h1.one hP
  cases g
  · exact ⟨h4, h2, h3⟩
  · refine ⟨turn_one h4, turn_okRun h2, ?_⟩
    simp only [ptsAt, evsAt, ite_true]
    rw [h3, turn_run]

/-- A high rectangle in use at a date: `g` says in which grid; the partition was made at the date `d₀` for the slab
`(a,b]` and the heights `[xm,xp]` with the numbers `Pm` and `V`; it is in use at `d ≥ d₀` as long as at most `V`
events in the slab with a height in the range have happened since `d₀`.  This covers small pieces (`Pm = V = S`, at
most `S` events in the piece) and the outer level (`Pm = S²`, `V = H`, at most `E ≤ H` events). -/
structure InUse where
  g : Bool
  d₀ : ℕ
  d : ℕ
  a : ℤ
  b : ℤ
  xm : ℤ
  xp : ℤ
  Pm : ℕ
  V : ℕ
  η : Term

/-- The conditions of `InUse`. -/
structure InUse.Ok (X n : ℕ) (P : Finset Pt) (es : List Ev) (u : InUse) : Prop where
  dates : u.d₀ ≤ u.d ∧ u.d ≤ es.length
  slab : 0 ≤ u.a ∧ u.a ≤ u.b ∧ u.b ≤ X
  range : 0 ≤ u.xm ∧ u.xm ≤ u.xp ∧ u.xp ≤ n
  scale : 1 ≤ u.V
  term : u.η ∈ terms (ptsAt X n P es u.g u.d₀) u.a u.b u.Pm u.V u.xm u.xp
  high : u.η.isHigh
  life : ((evsAt X n es u.g u.d₀ u.d).filter fun e => decide (e.InBox u.a u.b u.xm u.xp)).length ≤ u.V

/-- The rectangle is good at the date `d`. -/
def InUse.Good (X n : ℕ) (P : Finset Pt) (es : List Ev) (u : InUse) {Q : ℕ} (χ : Fin Q → ℕ) : Prop :=
  u.η.Good (ptsAt X n P es u.g u.d₀) u.a u.b u.V χ (ptsAt X n P es u.g u.d)

/-- A *case*: grid, two dates, slab, heights `x₁, z₂, x, z`. -/
abbrev Case := (Bool × ℕ × ℕ) × (ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ)

/-- "for which the conditions of Lemma "Bad ranks" hold in the true history". -/
def Case.Ok (X n : ℕ) (P : Finset Pt) (es : List Ev) : Case → Prop
  | ((g, d₀, d), (a, b), (x₁, z₂, x, z)) =>
    d₀ ≤ d ∧ a ≤ b ∧ x₁ < z₂ ∧ 0 ≤ x₁ ∧ z₂ ≤ n ∧ 1 ≤ tr (ptsAt X n P es g d₀) a b x₁ z₂ ∧
    256 * ((evsAt X n es g d₀ d).filter fun e => decide (e.InBox a b x₁ z₂)).length ≤
      tr (ptsAt X n P es g d₀) a b x₁ z₂ ∧
    x₁ ≤ x ∧ x ≤ z ∧ z ≤ z₂ ∧
    254 * tr (ptsAt X n P es g d₀) a b x₁ z₂ ≤ 256 * tr (ptsAt X n P es g d₀) a b x z

/-- The case fails: at least a quarter of the layers do not hit. -/
def Case.Fails (X n : ℕ) (P : Finset Pt) (es : List Ev) {Q : ℕ} (χ : Fin Q → ℕ) : Case → Prop
  | ((g, d₀, d), (a, b), (x₁, z₂, x, z)) =>
    Q ≤ 4 * misses χ (ptsAt X n P es g d₀) (ptsAt X n P es g d) a b x₁ z₂ x z

/-- "There are at most …" cases with coordinates in the grid. -/
def cases (X n M : ℕ) : Finset Case :=
  (univ ×ˢ range (M + 1) ×ˢ range (M + 1)) ×ˢ (Icc 0 (X : ℤ) ×ˢ Icc 0 (X : ℤ)) ×ˢ
    (Icc 0 (n : ℤ) ×ˢ Icc 0 (n : ℤ) ×ˢ Icc 0 (n : ℤ) ×ˢ Icc 0 (n : ℤ))

/-- "So if no case fails, then all high rectangles in use are good." -/
theorem good_of_cases {X n : ℕ} {P : Finset Pt} {es : List Ev} (h : OkRun P es) (hP : OneEach P) {Q : ℕ}
    (χ : Fin Q → ℕ) (hno : ¬ ∃ c ∈ cases X n es.length, c.Ok X n P es ∧ c.Fails X n P es χ)
    (u : InUse) (hu : u.Ok X n P es) : u.Good X n P es χ := by
  intro _ x z hm
  obtain ⟨h1, -, -⟩ := ptsAt_run (X := X) (n := n) h hP u.g hu.dates.1
  obtain ⟨l1, l2, l3⟩ := high_loss h1.slotInj hu.slab.2.1 hu.scale hu.term hu.high hm
  have r1 := termsAux_range _ _ _ _ hu.term
  set x₁ := u.η.x₁ (ptsAt X n P es u.g u.d₀) u.a u.b u.V
  set z₂ := u.η.z₂ (ptsAt X n P es u.g u.d₀) u.a u.b u.V
  have b1 := r1.1 x₁ (lo_mem ⟨x, hm.1⟩)
  have b2 := r1.2 z₂ (hi_mem ⟨z, hm.2.1⟩)
  have b3 : x₁ ≤ x := lo_le hm.1
  have b4 : z ≤ z₂ := le_hi hm.2.1
  have hd := hu.dates
  have hs := hu.slab
  have hr := hu.range
  by_contra hg
  refine hno ⟨((u.g, u.d₀, u.d), (u.a, u.b), (x₁, z₂, x, z)), ?_, ?_, ?_⟩
  · simp only [cases, mem_product, mem_univ, mem_range, mem_Icc, true_and]
    have := hm.2.2
    refine ⟨⟨by omega, by omega⟩, ⟨⟨by omega, by omega⟩, by omega, by omega⟩, ⟨by omega, by omega⟩,
      ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega, by omega⟩
  · have hV := hu.scale
    refine ⟨hd.1, hs.2.1, l3, by omega, by omega, by omega, ?_, b3, hm.2.2, b4, l2⟩
    refine le_trans (Nat.mul_le_mul_left _ (le_trans ?_ hu.life)) l1
    rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
    refine List.countP_mono_left fun e _ he => ?_
    have := of_decide_eq_true he
    exact decide_eq_true ⟨this.1, this.2.1, by have := this.2.2.1; omega, by have := this.2.2.2; omega⟩
  · change Q ≤ 4 * misses χ _ _ u.a u.b x₁ z₂ x z
    unfold GoodPair at hg
    unfold misses
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin Q))) fun q =>
      Hits (ptsAt X n P es u.g u.d) u.a u.b (layer (ptsAt X n P es u.g u.d₀) u.a u.b x₁ z₂ (χ q)) x z
    rw [card_univ, Fintype.card_fin] at this
    omega

end RangeLIS.PaperText.Below
