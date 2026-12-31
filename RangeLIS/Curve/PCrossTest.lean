import RangeLIS.Curve.LTextTwo
import RangeLIS.Curve.QRawLess

/-!
# lem:term-tests, lem:dates → def:certified: **`certified_of_test`**

**Paper:** `def:certified`, `lem:term-tests`, `lem:dates`.

The library's `Test` keeps for "both boxes in the same high rectangle" the cell `c`, the contacts that were returned, and that every layer with four contacts passes.  The text says: at least `4ηQ + 1` layers pass and have the same relation.  Here the second follows from the first, with the numbers of the text: `η ≤ 1/343`, `Q ≥ 320`, and no first contact in at most `Q/20` layers for each of the four pairs.

`Test` says nothing about the cell.  `TestIn K` is the same test, and says that its cells satisfy `K`; `CellText` is what the text says about a high rectangle: the legs are ordered scores on `z ≥ ζ(s)`, `Q ≥ 320`, density `1 - η`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Text

open RangeLIS.BelowHalf.Meet (Mat Shape)

/-- `Test`, where the cells are known to satisfy `K`. -/
inductive TestIn (K : Cell → Prop) (f : Factor) (B : Bool → Box) : Prop
  | plain : (∀ d, FlatOn f.F f.gain (B d)) → TestIn K f B
  | same (c : Cell) (con : Bool → Bool → Fin c.Q → Option ℤ) : K c → c.Good f → (∀ d, Inside f.F (B d) c.box) → Contacts c f B con →
      (∀ γ (s : Bool → Bool → ℤ), (∀ d e, con d e γ = some (s d e)) → ∀ d, FlatOn (c.layer γ).FA (c.layer γ).first.gain ⟨(B d).r₁, (B d).r₂, s d false, s d true⟩ ∧
        FlatOn (c.layer γ).FC (c.layer γ).last.gain ⟨s d false, s d true, (B d).c₁, (B d).c₂⟩) → TestIn K f B
  | edge (d : Bool) (c : Cell) : K c → (∀ x j, c.box.Has x j → f.F x j) → Inside f.F (B d) c.box → Misses f.F (B !d) c.box → Lines f.gain (B d) c.box →
      (FlatOn f.F f.gain (B !d) ∨ ∃ c' : Cell, K c' ∧ (∀ x j, c'.box.Has x j → f.F x j) ∧ Inside f.F (B !d) c'.box ∧ Misses f.F (B d) c'.box ∧ Lines f.gain (B !d) c'.box) → TestIn K f B

/-- It is the library's test. -/
theorem TestIn.test {K : Cell → Prop} {f : Factor} {B : Bool → Box} (h : TestIn K f B) : Test f B := by
  cases h with
  | plain h => exact .plain h
  | same c con _ h1 h2 h3 h4 => exact .same c con h1 h2 h3 h4
  | edge d c _ h1 h2 h3 h4 h5 => exact .edge d c.box h1 h2 h3 h4 (h5.imp id fun ⟨c', _, h⟩ => ⟨c'.box, h⟩)

/-- Both legs of the layer are given on the pairs `z ≥ ζ(s)` with a map `ζ` that does not decrease. -/
def Shaped (l : Layer) : Prop := ∃ A C : Shape, (l.FA = A.Feas ∧ l.FC = C.Feas) ∧ (∀ s s', A.Row s → A.Row s' → s ≤ s' → A.adm s ≤ A.adm s') ∧ ∀ s s', C.Row s → C.Row s' → s ≤ s' → C.adm s ≤ C.adm s'

/-- **A high rectangle of the text**: its layers, `Q ≥ 320`, and density: each pair is missed by at most `ηQ` layers at each date. -/
structure CellText (η : ℝ) (f : Factor) (c : Cell) : Prop where
  shaped : ∀ γ, Shaped (c.layer γ)
  layers : 320 ≤ c.Q
  dense : ∀ d x j, c.box.Has x j → (Nat.card {γ // ¬ ∃ p, (c.layer γ).Hits f d x j p} : ℝ) ≤ η * c.Q

/-! ### Counting -/

open Classical in
/-- "If no layer flags a box, then at least `(1 - 4/20) Q` layers pass, and at least `4Q/15` of them have the same relation.  So `4Q/15 ≥ 4ηQ + 1`." -/
theorem many_same {Q : ℕ} {η : ℝ} (hη : η ≤ 1 / 343) (hQ : 320 ≤ Q) {N : Bool → Bool → Fin Q → Prop} (hn : ∀ d e, 20 * Nat.card {γ // N d e γ} ≤ Q) {P : Relation → Fin Q → Prop} (hP : ∀ γ, (∀ d e, ¬ N d e γ) → ∃ r, P r γ) :
    ∃ r, 4 * η * Q + 1 ≤ Nat.card {γ // P r γ} := by
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype] at hn ⊢
  by_contra hc
  push Not at hc
  have cover : (Finset.univ : Finset (Fin Q)) ⊆ (((({γ | N false false γ} : Finset (Fin Q)) ∪ ({γ | N false true γ} : Finset (Fin Q))) ∪ (({γ | N true false γ} : Finset (Fin Q)) ∪ ({γ | N true true γ} : Finset (Fin Q)))) ∪
      ((({γ | P .below γ} : Finset (Fin Q)) ∪ ({γ | P .above γ} : Finset (Fin Q))) ∪ ({γ | P .meet γ} : Finset (Fin Q)))) := fun γ _ => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    by_cases h1 : ∀ d e, ¬ N d e γ
    · obtain ⟨r, hr⟩ := hP γ h1
      cases r
      · exact Or.inr (Or.inl (Or.inl hr))
      · exact Or.inr (Or.inl (Or.inr hr))
      · exact Or.inr (Or.inr hr)
    · push Not at h1
      obtain ⟨d, e, h1⟩ := h1
      cases d <;> cases e
      · exact Or.inl (Or.inl (Or.inl h1))
      · exact Or.inl (Or.inl (Or.inr h1))
      · exact Or.inl (Or.inr (Or.inl h1))
      · exact Or.inl (Or.inr (Or.inr h1))
  have c0 := Finset.card_le_card cover
  rw [Finset.card_univ, Fintype.card_fin] at c0
  have u1 := Finset.card_union_le ((({γ | N false false γ} : Finset (Fin Q)) ∪ ({γ | N false true γ} : Finset (Fin Q))) ∪ (({γ | N true false γ} : Finset (Fin Q)) ∪ ({γ | N true true γ} : Finset (Fin Q))))
    ((({γ | P .below γ} : Finset (Fin Q)) ∪ ({γ | P .above γ} : Finset (Fin Q))) ∪ ({γ | P .meet γ} : Finset (Fin Q)))
  have u2 := Finset.card_union_le (({γ | N false false γ} : Finset (Fin Q)) ∪ ({γ | N false true γ} : Finset (Fin Q))) (({γ | N true false γ} : Finset (Fin Q)) ∪ ({γ | N true true γ} : Finset (Fin Q)))
  have u3 := Finset.card_union_le ({γ | N false false γ} : Finset (Fin Q)) ({γ | N false true γ} : Finset (Fin Q))
  have u4 := Finset.card_union_le ({γ | N true false γ} : Finset (Fin Q)) ({γ | N true true γ} : Finset (Fin Q))
  have u5 := Finset.card_union_le (({γ | P .below γ} : Finset (Fin Q)) ∪ ({γ | P .above γ} : Finset (Fin Q))) ({γ | P .meet γ} : Finset (Fin Q))
  have u6 := Finset.card_union_le ({γ | P .below γ} : Finset (Fin Q)) ({γ | P .above γ} : Finset (Fin Q))
  have n1 := hn false false; have n2 := hn false true; have n3 := hn true false; have n4 := hn true true
  have p1 := hc .below; have p2 := hc .above; have p3 := hc .meet
  generalize ({γ | P .below γ} : Finset (Fin Q)).card = a at *
  generalize ({γ | P .above γ} : Finset (Fin Q)).card = b at *
  generalize ({γ | P .meet γ} : Finset (Fin Q)).card = c at *
  have s : 4 * Q ≤ 5 * (a + b + c) := by omega
  have s' : (4 : ℝ) * Q ≤ 5 * (a + b + c) := by exact_mod_cast s
  have q' : (320 : ℝ) ≤ Q := by exact_mod_cast hQ
  have e : η * Q ≤ 1 / 343 * Q := mul_le_mul_of_nonneg_right hη (by linarith)
  linarith

open Classical in
/-- Density: the layers that hit, from the layers that miss. -/
theorem hits_of_misses {Q : ℕ} {η : ℝ} {H : Fin Q → Prop} (h : (Nat.card {γ // ¬ H γ} : ℝ) ≤ η * Q) : (1 - η) * Q ≤ Nat.card {γ // H γ} := by
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype] at h ⊢
  have a := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin Q))) H
  rw [Finset.card_univ, Fintype.card_fin] at a
  have a : (({γ | H γ} : Finset (Fin Q)).card : ℝ) + ({γ | ¬ H γ} : Finset (Fin Q)).card = Q := by exact_mod_cast a
  linarith

/-! ### From the test to,, -/

variable {S : Shape} {σ : Bool → Mat} {η : ℝ} {X : Bool → Box}

theorem border_of {b b' z : Box} (e : Ends S.Feas b) (h1 : ∀ x j, z.Has x j → S.Feas x j) (h2 : Inside S.Feas b z) (h3 : Misses S.Feas b' z) (h4 : Lines (Factor.gain ⟨S.Feas, σ⟩) b z) : Border S (change σ) b b' := by
  have w := e.inside h2
  exact ⟨z, h1, fun x j h => ⟨⟨w.1.1.trans h.1.1, h.1.2.trans w.1.2⟩, w.2.1.trans h.2.1, h.2.2.trans w.2.2⟩, fun ⟨x, j, g1, g2, g3⟩ => h3 x j g2 g1 g3, ⟨h4.1 _ (Or.inl rfl), h4.1 _ (Or.inr rfl)⟩, h4.2 _ (Or.inl rfl), h4.2 _ (Or.inr rfl)⟩

theorem scored_of {A : Shape} {f : Factor} (e : f.F = A.Feas) (g : f.Good) (m : ∀ s s', A.Row s → A.Row s' → s ≤ s' → A.adm s ≤ A.adm s') (d : Bool) : Scored A (f.M d) :=
  ⟨m, fun s s' z z' h1 h2 h3 h4 => g.rises d s s' z z' h1.le h2.le (by rw [e]; exact h3) (by rw [e]; exact h4)⟩

theorem certified_same (hη : η ≤ 1 / 343) (ends : ∀ d, Ends S.Feas (X d)) {c : Cell} {con : Bool → Bool → Fin c.Q → Option ℤ} (hK : CellText η ⟨S.Feas, σ⟩ c) (hc : c.Good ⟨S.Feas, σ⟩) (hin : ∀ d, Inside S.Feas (X d) c.box) (hcon : Contacts c ⟨S.Feas, σ⟩ X con)
    (legs : ∀ γ (s : Bool → Bool → ℤ), (∀ d e, con d e γ = some (s d e)) → ∀ d, FlatOn (c.layer γ).FA (c.layer γ).first.gain ⟨(X d).r₁, (X d).r₂, s d false, s d true⟩ ∧
      FlatOn (c.layer γ).FC (c.layer γ).last.gain ⟨s d false, s d true, (X d).c₁, (X d).c₂⟩) : Certified S σ η X := by
  choose A C hs mA mC using hK.shaped
  have inz : ∀ d x j, (X d).Has x j → c.box.Has x j := fun d x j h => by
    have w := (ends d).inside (hin d)
    exact ⟨⟨w.1.1.trans h.1.1, h.1.2.trans w.1.2⟩, w.2.1.trans h.2.1, h.2.2.trans w.2.2⟩
  let R : HighRect := ⟨c.box, c.Q, fun γ => ⟨A γ, C γ, (c.layer γ).A, (c.layer γ).C⟩⟩
  have hit : ∀ γ d x j p, (R.layer γ).Contact σ d x j p ↔ (c.layer γ).Hits ⟨S.Feas, σ⟩ d x j p := fun γ d x j p => by
    unfold Layer.Hits; rw [(hs γ).1, (hs γ).2]; exact Iff.rfl
  have g : R.Good S σ := by
    refine ⟨hc.full, fun γ d => scored_of (f := (c.layer γ).first) (hs γ).1 (hc.first γ) (mA γ) d, fun γ d => scored_of (f := (c.layer γ).last) (hs γ).2 (hc.last γ) (mC γ) d, fun γ d x p j h1 h2 => ?_⟩
    exact hc.offer γ d x p j h1 (by rw [(hs γ).1]; exact h2.1) (by rw [(hs γ).2]; exact h2.2)
  have dense : ∀ d, R.Dense σ η d := fun d x j h => by
    have := hits_of_misses (hK.dense d x j h)
    simpa only [hit] using this
  have pass : ∀ γ, (∀ d e, ¬ con d e γ = none) → ∃ r, PassesWith (R.layer γ) σ X r := fun γ h => by
    obtain ⟨s, hs'⟩ : ∃ s : Bool → Bool → ℤ, ∀ d e, con d e γ = some (s d e) := ⟨fun d e => (con d e γ).getD 0, fun d e => by
      obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (h d e); simp [hv]⟩
    have low : ∀ d, IsLeast {p | (c.layer γ).Hits ⟨S.Feas, σ⟩ d (X d).r₁ (X d).c₁ p} (s d false) := fun d => by simpa using hcon.right d false γ _ (by rw [hs']; rfl)
    have high : ∀ d, IsLeast {p | (c.layer γ).Hits ⟨S.Feas, σ⟩ d (X d).r₂ (X d).c₂ p} (s d true) := fun d => by simpa using hcon.right d true γ _ (by rw [hs']; rfl)
    have sle : ∀ d, s d false ≤ s d true := fun d => first_contacts (hc.first γ).fair (hc.last γ).fair (fun x p j => hc.offer γ d x p j) (inz _ _ _ ⟨⟨le_rfl, (ends d).1.1⟩, le_rfl, (ends d).1.2⟩)
      (inz _ _ _ ⟨⟨(ends d).1.1, le_rfl⟩, (ends d).1.2, le_rfl⟩) (ends d).1.1 (ends d).1.2 (low d) (high d).1
    have first : ∀ τ, (R.layer γ).First σ τ (X τ).r₁ (X τ).c₁ (s τ false) ∧ (R.layer γ).First σ τ (X τ).r₂ (X τ).c₂ (s τ true) := fun τ => by
      unfold Legs.First; simp only [hit]; exact ⟨low τ, high τ⟩
    have flat : ∀ τ, FlatOn (A γ).Feas (change (c.layer γ).A) ⟨(X τ).r₁, (X τ).r₂, s τ false, s τ true⟩ ∧ FlatOn (C γ).Feas (change (c.layer γ).C) ⟨s τ false, s τ true, (X τ).c₁, (X τ).c₂⟩ := fun τ => by
      rw [← (hs γ).1, ← (hs γ).2]; exact legs γ s hs' τ
    have sf := sle false; have st := sle true
    have key : ∀ r : Relation, r.Holds (s false false, s false true) (s true false, s true true) → PassesWith (R.layer γ) σ X r := fun r hr => ⟨fun τ => (s τ false, s τ true), first, flat, hr⟩
    by_cases h1 : s false true < s true false
    · exact ⟨.below, key _ h1⟩
    · by_cases h2 : s true true < s false false
      · exact ⟨.above, key _ h2⟩
      · exact ⟨.meet, key _ ⟨max (s false false) (s true false), ⟨le_max_left _ _, max_le sf (by omega)⟩, le_max_right _ _, max_le (by omega) st⟩⟩
  obtain ⟨r, hr⟩ := many_same hη hK.layers hcon.many pass
  exact .same R r g inz dense hr

/-- **From the library's test to def:certified**, with the numbers of the text: `η ≤ 1/343`, `Q ≥ 320` (`CellText`). -/
theorem certified_of_test (hη : η ≤ 1 / 343) (ends : ∀ d, Ends S.Feas (X d)) (h : TestIn (CellText η ⟨S.Feas, σ⟩) ⟨S.Feas, σ⟩ X) : Certified S σ η X := by
  cases h with
  | plain h => exact .plain h
  | same c con h0 h1 h2 h3 h4 => exact certified_same hη ends h0 h1 h2 h3 h4
  | edge d c _ h1 h2 h3 h4 h5 =>
    refine .border d (border_of (ends d) h1 h2 h3 h4) (h5.imp id ?_)
    rintro ⟨c', -, g1, g2, g3, g4⟩
    exact border_of (ends _) g1 g2 g3 g4

end RangeLIS.Curve.Text
