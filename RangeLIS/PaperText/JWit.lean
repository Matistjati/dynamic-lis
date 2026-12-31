import RangeLIS.PaperText.JMeet

/-!
# One live maximum of the text: the new slack and the new witness

* `slackT_spec`: `slackT` adds `h'(s) - h(s)` to the slack of every row; every interval of rows is changed by itself, since no row is in two intervals of the same kind.
* `writeT_spec`: for each `φ` the rows with `u'(s) = φ(s)` are found and written; the other rows keep their witness.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below

open RangeLIS.Steps RangeLIS.BelowHalf RangeLIS.BelowHalf.Store RangeLIS.BelowHalf.Dual
open RangeLIS.BelowHalf.Meet
open DynLIS.CubeOuter (Price lg)

variable {B : Base} {n κ K U : ℕ} {S : Shape} {M M' : Mat} {b b' G G' u p q p' q' α β g₀ : ℤ → ℤ} {E : Event} {A : ℤ → ℤ → Prop} {J : ℤ × ℤ}
  {I I' : ℤ → Steps (ℤ × ℤ)}

/-! ### The new slack -/

/-- Which change it is: for the weights the ends of the empty patch are behind all columns; for a patch, `J` are the columns at which some best row of the lower state gains. -/
def KindT (B : Base) (S : Shape) (b : ℤ → ℤ) (M : Mat) (G : ℤ → ℤ) (A : ℤ → ℤ → Prop) (α : ℤ → ℤ) (J : ℤ × ℤ) : Prop :=
  (∀ z, S.Row z → B.x1 < α z) ∨ ∀ x, S.Col x → ((J.1 ≤ x ∧ x < J.2 + 1) ↔ ∃ t, Wins S b M G t x ∧ A t x)

/-- Four additions, each on its own interval, if no place is in two intervals of the same kind. -/
theorem four_adds {P Q P' Q' : Prop} [Decidable P] [Decidable Q] [Decidable P'] [Decidable Q'] (h : ¬ (P ∧ Q)) (h' : ¬ (P' ∧ Q')) (x c y : ℤ) :
    (if Q' then (if P' then (if Q then (if P then x + -c else x) + -c else (if P then x + -c else x)) + c else (if Q then (if P then x + -c else x) + -c else (if P then x + -c else x))) + c
      else (if P' then (if Q then (if P then x + -c else x) + -c else (if P then x + -c else x)) + c else (if Q then (if P then x + -c else x) + -c else (if P then x + -c else x)))) =
      x + c * ((y + (if P ∨ Q then -1 else 0) + if P' ∨ Q' then 1 else 0) - y) := by
  have e₁ : ∀ x : ℤ, (if Q then (if P then x + -c else x) + -c else (if P then x + -c else x)) = x + c * (if P ∨ Q then -1 else 0) := fun x => by
    by_cases p : P
    · have q : ¬ Q := fun q => h ⟨p, q⟩
      simp [p, q]
    · by_cases q : Q <;> simp [p, q]
  have e₂ : ∀ x : ℤ, (if Q' then (if P' then x + c else x) + c else (if P' then x + c else x)) = x + c * (if P' ∨ Q' then 1 else 0) := fun x => by
    by_cases p : P'
    · have q : ¬ Q' := fun q => h' ⟨p, q⟩
      simp [p, q]
    · by_cases q : Q' <;> simp [p, q]
  rw [e₂, e₁]; ring

/-- `M`, `G` is the lower and `M'`, `G'` the higher state. -/
theorem slackT_spec (F : Fr B n κ S) (hU : Adds B g₀ U) {v : Vec} {H : ℤ → ℤ} (hv : Vec.Is True g₀ B.lo B.hi v H) (hM : Rising S M) (hM' : Rising S M')
    (hG : Top S b M G) (hE : Edit S M M' A) (L : Rows S K M G p q I) (L' : Rows S K M' G' p' q' I') (D : Marks E κ S A α β)
    (hJ : Grows S G G' fun x => J.1 ≤ x ∧ x < J.2 + 1) (kind : KindT B S b M G A α J) (c : ℤ) : let r := slackT B v E J I I' c;
    (∃ H', Vec.Is True g₀ B.lo B.hi r.val H' ∧ ∀ z x x', S.Row z → Sits S M G z x → Sits S M' G' z x' →
      H' z = H z + c * ((G' x' - M' z x') - (G x - M z x))) ∧ r.cost ≤ 4 * (two n (K + κ) + κ) + 4 * U := by
  by_cases h : J.1 ≤ J.2
  · have T := turns F hM hM' hE L L' D J
    obtain ⟨s1, -, c1⟩ := meets_spec F hM hM' hE L D B.x0 (J.1 - 1)
    obtain ⟨s2, -, c2⟩ := meets_spec F hM hM' hE L D (J.2 + 1) B.x1
    obtain ⟨s3, -, c3⟩ := below_spec F hM' L' D h
    obtain ⟨s4, -, c4⟩ := above_spec F hM' L' D h
    simp only [ite_eq_left h] at T
    simp only [slackT, ite_eq_left h, val_bind, cost_bind]
    revert T s1 s2 s3 s4 c1 c2 c3 c4
    generalize meets B I E B.x0 (J.1 - 1) = d₁
    generalize meets B I E (J.2 + 1) B.x1 = d₂
    generalize below B I' E J.1 J.2 = e₁
    generalize above B I' E J.1 J.2 = e₂
    intro s1 c1 s2 c2 s3 c3 s4 c4 T
    obtain ⟨a1, k1⟩ := hU _ _ hv d₁.val.1 d₁.val.2 (-c)
    obtain ⟨a2, k2⟩ := hU _ _ a1 d₂.val.1 d₂.val.2 (-c)
    obtain ⟨a3, k3⟩ := hU _ _ a2 e₁.val.1 e₁.val.2 c
    obtain ⟨a4, k4⟩ := hU _ _ a3 e₂.val.1 e₂.val.2 c
    refine ⟨⟨_, a4, fun z x x' hz hx hx' => ?_⟩, by omega⟩
    have step := gaps_step F.good hE hJ T hz hx hx'
    -- first kind
    have one : ¬ ((d₁.val.1 ≤ z ∧ z ≤ d₁.val.2) ∧ d₂.val.1 ≤ z ∧ z ≤ d₂.val.2) := by
      rintro ⟨h1, h2⟩
      obtain ⟨y₁, i1, i2, i3, i4⟩ := (s1 z hz).2 h1
      obtain ⟨y₂, j1, j2, j3, j4⟩ := (s2 z hz).2 h2
      rcases kind with k | k
      · have := k z hz; have := (D.ends.mem z hz _).1 i2; omega
      · have := no_firstT F.good hM hM' hE hG k i1 j1 i2 j2 (by omega : y₁ < J.1) (by omega) ⟨le_rfl, by omega⟩
        omega
    -- second kind
    have two' : ¬ ((e₁.val.1 ≤ z ∧ z ≤ e₁.val.2) ∧ e₂.val.1 ≤ z ∧ z ≤ e₂.val.2) := by
      rintro ⟨h1, h2⟩
      obtain ⟨y₁, i1, i2, i3⟩ := (s3 z hz).2 h1
      obtain ⟨y₂, j1, j2, j3⟩ := (s4 z hz).2 h2
      rcases kind with k | k
      · have := k z hz; have := D.ends.le z hz; have := (F.col.1 (F.good.first j1.1)).2; omega
      · exact no_secondT F.good hM hM' hE D.ends hG k hz (F.good.first i1.1) (F.good.first j1.1) i3 j3 i2 j2
    rw [step]
    exact four_adds one two' _ _ _
  · obtain ⟨s1, -, c1⟩ := meets_spec F hM hM' hE L D B.x0 B.x1
    simp only [slackT, ite_eq_right h, val_bind, cost_bind]
    revert s1 c1
    generalize meets B I E B.x0 B.x1 = d₁
    intro s1 c1
    obtain ⟨a1, k1⟩ := hU _ _ hv d₁.val.1 d₁.val.2 (-c)
    refine ⟨⟨_, a1, fun z x x' hz hx hx' => ?_⟩, by omega⟩
    have h1 := change_down F.good hE hJ hx hx'
    have h2 := change_up F.good hE hJ hx hx'
    obtain ⟨h3, h4⟩ := change_unit F.good hE hJ hx hx'
    have n2 : ¬ G x - M z x < G' x' - M' z x' := fun l => by
      obtain ⟨y, -, h5, -⟩ := h2.1 (by omega); omega
    have e1 : G' x' - M' z x' = G x - M z x - 1 ↔ d₁.val.1 ≤ z ∧ z ≤ d₁.val.2 := by
      rw [h1, ← s1 z hz]
      constructor
      · rintro ⟨y, i1, i2, -⟩
        have := F.col.1 (F.good.first i1.1); exact ⟨y, i1, i2, this.1, by omega⟩
      · rintro ⟨y, i1, i2, -⟩; exact ⟨y, i1, i2, by omega⟩
    beta_reduce
    by_cases hd : d₁.val.1 ≤ z ∧ z ≤ d₁.val.2
    · rw [ite_eq_left hd, e1.2 hd]; ring
    · rw [ite_eq_right hd, show G' x' - M' z x' = G x - M z x by have := mt e1.1 hd; omega]; ring

/-! ### The new witness -/

/-- "`u'(s)`, so `u'(s) = min(max(u(s), i₀'(s)), i₁'(s))`" -/
theorem nearestT_spec (hS : S.Good) {x : ℤ → Steps ℤ} {K' : ℕ} (H : Rows S K' M' G' p' q' I) (hx : ∀ z, S.Row z → (x z).val = u z ∧ (x z).cost ≤ K) {z : ℤ}
    (hz : S.Row z) : (nearestT I x z).val = clamp (u z) (p' z) (q' z) ∧ (nearestT I x z).cost ≤ K' + K := by
  obtain ⟨h1, h2⟩ := H.read z hz
  obtain ⟨h3, h4⟩ := hx z hz
  have := ends_ne hS H.ends hz
  simp only [nearestT, val_bind, val_pure, cost_bind, cost_pure, h1, h3]
  exact ⟨by unfold clamp; omega, by omega⟩

/-- The cost of one function `φ` in `writeT`. -/
def writeCT (n K U : ℕ) : ℕ := two n (2 * K) + K + U + 1

/-- **The witness is written**: a row gets `f(s) = u'(s)`, or it keeps its value and `f(s)` is none of the numbers `φ(s)`. -/
theorem writeT_spec (F : Fr B n κ S) {u₀ f : ℤ → ℤ} {w : ℤ → Steps ℤ} {φ : ℕ → ℤ → Steps ℤ} (hw : ∀ z, S.Row z → (w z).val = f z ∧ (w z).cost ≤ K) (hf : Up S f)
    (hU : ∀ v H, Vec.Is False u₀ B.lo B.hi v H → ∀ l h c, Vec.Is False u₀ B.lo B.hi (v.set B.u l h c).val (fun i => if l ≤ i ∧ i ≤ h then c else H i) ∧
      (v.set B.u l h c).cost ≤ U) : ∀ (ks : List ℕ) (v : Vec) (H : ℤ → ℤ), (∀ k ∈ ks, (Down S fun z => (φ k z).val) ∧ ∀ z, S.Row z → (φ k z).cost ≤ K) →
    Vec.Is False u₀ B.lo B.hi v H → ∃ H', Vec.Is False u₀ B.lo B.hi (writeT B w φ ks v).val H' ∧
      (∀ z, S.Row z → H' z = f z ∨ H' z = H z ∧ ∀ k ∈ ks, f z ≠ (φ k z).val) ∧ (writeT B w φ ks v).cost ≤ writeCT n K U * ks.length + 1 := by
  intro ks
  induction ks with
  | nil => intro v H _ hv; exact ⟨H, hv, fun z _ => Or.inr ⟨rfl, by simp⟩, by simp [writeT]⟩
  | cons k ks ih =>
    intro v H he hv
    obtain ⟨e1, e2⟩ := he k (by simp)
    obtain ⟨b1, b2, b3⟩ := both_rows (K := 2 * K) F (P := fun z => (φ k z).val ≤ f z) (Q := fun z => f z ≤ (φ k z).val)
      (s := fun s => do let x ← w s; let y ← φ k s; return decide (0 ≤ x - y)) (t := fun s => do let x ← w s; let y ← φ k s; return decide (x - y ≤ 0))
      (fun z hz => by
        have := (hw z hz).2; have := e2 z hz
        simp only [val_bind, val_pure, cost_bind, cost_pure, decide_eq_true_eq, (hw z hz).1, sub_nonneg, true_and]; omega)
      (fun z hz => by
        have := (hw z hz).2; have := e2 z hz
        simp only [val_bind, val_pure, cost_bind, cost_pure, decide_eq_true_eq, (hw z hz).1, sub_nonpos, true_and]; omega)
      (fun y z hy hz h h' => (e1 y z hy hz h).trans (h'.trans (hf y z hy hz h))) (fun y z hy hz h h' => (hf y z hy hz h).trans (h'.trans (e1 y z hy hz h)))
    simp only [writeT, val_bind, cost_bind, cost_tick, List.length_cons, Nat.mul_add, Nat.mul_one]
    revert b1 b2 b3
    generalize both B.lo B.hi _ _ = r
    intro b1 b2 b3
    by_cases hr : r.val.1 ≤ r.val.2
    · have r1 : S.Row r.val.1 := F.row.2 ⟨b2.1, hr.trans b2.2⟩
      obtain ⟨w1, k1⟩ := hw _ r1
      simp only [ite_eq_left hr, val_bind, cost_bind, w1]
      obtain ⟨v1, v2⟩ := hU v H hv r.val.1 r.val.2 (f r.val.1)
      obtain ⟨H', i1, i2, i3⟩ := ih _ _ (fun e' h => he e' (by simp [h])) v1
      refine ⟨H', i1, fun z hz => ?_, by unfold writeCT at i3 ⊢; omega⟩
      rcases i2 z hz with h | ⟨h, h'⟩
      · exact Or.inl h
      · by_cases hz' : r.val.1 ≤ z ∧ z ≤ r.val.2
        · -- `φ` is constant on the interval
          have a := (b1 _ r1).2 ⟨le_rfl, hr⟩
          have c := (b1 z hz).2 hz'
          have := e1 _ _ r1 hz hz'.1
          have := hf _ _ r1 hz hz'.1
          beta_reduce at *
          rw [h, ite_eq_left hz']; exact Or.inl (by omega)
        · rw [h, ite_eq_right hz']
          refine Or.inr ⟨rfl, fun e' he' => ?_⟩
          rcases List.mem_cons.1 he' with rfl | he'
          · exact fun heq => hz' ((b1 z hz).1 ⟨heq.ge, heq.le⟩)
          · exact h' e' he'
    · simp only [ite_eq_right hr]
      obtain ⟨H', i1, i2, i3⟩ := ih v H (fun e' h => he e' (by simp [h])) hv
      refine ⟨H', i1, fun z hz => ?_, by unfold writeCT at i3 ⊢; omega⟩
      rcases i2 z hz with h | ⟨h, h'⟩
      · exact Or.inl h
      · refine Or.inr ⟨h, fun e' he' => ?_⟩
        rcases List.mem_cons.1 he' with rfl | he'
        · intro heq
          have := (b1 z hz).1 ⟨heq.ge, heq.le⟩; omega
        · exact h' e' he'

end RangeLIS.PaperText.Below
