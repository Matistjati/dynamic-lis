import RangeLIS.PaperText.JWit

/-!
# One live maximum of the text: start, reading, and the interval `J`

* `LiveT.old`: the three stores as a version of the library, so that its lemmas about reading apply.  The programs `contactT`, `readT`, `inJT`, `columnT`, `intervalT` are then the library's (`rfl`), and the place for the weights is never read.
* `IsT.at_`: what the parts need of a version.  `intervalT_spec`: `J` is the set of the columns whose maximum changes, and in the lower state it is the set of the columns at which some best row gains (`KindT`).
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below

open RangeLIS.Steps RangeLIS.BelowHalf RangeLIS.BelowHalf.Store RangeLIS.BelowHalf.Dual
open RangeLIS.BelowHalf.Meet
open DynLIS.CubeOuter (Price lg)

variable {B : Base} {n κ K : ℕ} {S : Shape} {M M' M₀ : Mat} {b b' G G' u p q p' q' α β b₀ G₀ g₀ u₀ : ℤ → ℤ} {E : Event} {A Q : ℤ → ℤ → Prop} {R : LiveT}
  {m m' : ℤ → ℤ → Steps ℤ} {J : ℤ × ℤ}

/-! ### The programs that the library has too -/

/-- The three stores as a version of the library.  The first place is that of the weights; it is not read. -/
def LiveT.old (R : LiveT) : Roots := ⟨R.g, R.g, R.u, R.e⟩

theorem contactT_eq (B : Base) (m : ℤ → ℤ → Steps ℤ) (R : LiveT) : contactT B m R = ends B m R.old := rfl
theorem readT_eq (B : Base) (m : ℤ → ℤ → Steps ℤ) (R : LiveT) : readT B m R = ask B m R.old := rfl
theorem inJT_eq (B : Base) (m : ℤ → ℤ → Steps ℤ) (R : LiveT) (E : Event) : inJT B m R E = hit B m R.old E := rfl
theorem columnT_eq (B : Base) (m : ℤ → ℤ → Steps ℤ) (R : LiveT) (E : Event) : columnT B m R E = spot B m R.old E := rfl
theorem intervalT_eq (B : Base) (m : ℤ → ℤ → Steps ℤ) (R : LiveT) (E : Event) : intervalT B m R E = changed B m R.old E := rfl

/-! ### One version -/

/-- What the changes of the stores of the slack and of the witness cost and do. -/
structure StoresT (B : Base) (K : ℕ) (g₀ u₀ : ℤ → ℤ) : Prop where
  e : Adds B g₀ K
  u : ∀ v H, Vec.Is False u₀ B.lo B.hi v H → ∀ l h c, Vec.Is False u₀ B.lo B.hi (v.set B.u l h c).val (fun i => if l ≤ i ∧ i ≤ h then c else H i) ∧
    (v.set B.u l h c).cost ≤ K

/-- The store of the maxima: reading, and adding on an interval. -/
theorem maxT {P : Price} (hP : VecGood Vec.Is P) (F : Fr B n κ S) (H : B.Good κ S M₀ b₀ G₀ g₀ u₀) {v : Vec} {W : ℤ → ℤ} (h : Vec.Is False G₀ B.x0 B.x1 v W) :
    (∀ z, S.Col z → (v.get B.G z).val = W z ∧ (v.get B.G z).cost ≤ P.unit n κ) ∧
      ∀ l h c, Vec.Is False G₀ B.x0 B.x1 (v.add B.G l h c).val (fun i => if l ≤ i ∧ i ≤ h then W i + c else W i) ∧ (v.add B.G l h c).cost ≤ P.unit n κ := by
  obtain ⟨-, s1, -, -⟩ := stores hP F F.wide H
  exact ⟨fun z hz => (s1 _ _ h).1 z (F.col.1 hz).1 (F.col.1 hz).2, (s1 _ _ h).2⟩

theorem storesT {P : Price} (hP : VecGood Vec.Is P) (F : Fr B n κ S) (H : B.Good κ S M₀ b₀ G₀ g₀ u₀) : StoresT B (P.unit n κ) g₀ u₀ :=
  have s := (stores hP F F.wide H).1
  ⟨s.z, s.u⟩

/-- One version, for its state and a reader of its scores. -/
theorem IsT.at_ {P : Price} (hP : VecGood Vec.Is P) (F : Fr B n κ S) (H : B.Good κ S M₀ b₀ G₀ g₀ u₀) (I : IsT B S G₀ g₀ u₀ R M b G) (hm : ReadsMat m κ S M) :
    ∃ g u p q, At B S κ (P.unit n κ) R.old M b G g u p q m ∧ Vec.Is False u₀ B.lo B.hi R.u u ∧ Vec.Is True g₀ B.lo B.hi R.e g := by
  obtain ⟨-, -, s2, s3⟩ := stores hP F F.wide H
  obtain ⟨u, u1, u2, u3⟩ := I.wit
  obtain ⟨g, g1, g2⟩ := I.slack
  obtain ⟨p, q, hI⟩ := exists_ends F.good I.rising I.top
  exact ⟨g, u, p, q, ⟨I.rising, I.top, ⟨hm, (maxT hP F H I.max).1⟩, fun z hz => s2 _ _ u1 z (F.row.1 hz).1 (F.row.1 hz).2, u2, u3, g2, s3 _ _ g1, hI⟩, u1, g1⟩

/-! ### The interval `J` -/

/-- The old version is the lower one (`up`) or the higher one.  In the lower one, `J` is as `KindT` says. -/
def SideT (B : Base) (E : Event) (S : Shape) (M : Mat) (b G : ℤ → ℤ) (M' : Mat) (b' G' : ℤ → ℤ) (A : ℤ → ℤ → Prop) (α : ℤ → ℤ) (J : ℤ × ℤ) : Prop :=
  (E.up = true ∧ Edit S M M' A ∧ (Grows S G G' fun x => J.1 ≤ x ∧ x < J.2 + 1) ∧ KindT B S b M G A α J) ∨
    (E.up = false ∧ Edit S M' M A ∧ (Grows S G' G fun x => J.1 ≤ x ∧ x < J.2 + 1) ∧ KindT B S b' M' G' A α J)

/-- For a patch, `J` are the columns at which some best row of the lower state gains. -/
theorem kindT_of (F : Fr B n κ S) (D : Raise E κ S A α β b M b' M' Q) (hG : Top S b M G) (hG' : Top S b' M' G')
    (hJ : Grows S G G' fun x => J.1 ≤ x ∧ x < J.2 + 1) (kind : (∀ z, S.Row z → B.x1 < α z) ∨ E.wt = none) : KindT B S b M G A α J := by
  rcases kind with h | h
  · exact Or.inl h
  · refine Or.inr fun x hx => ?_
    have e : G' x = G x + 1 ↔ ∃ t, Wins S b M G t x ∧ A t x := by
      rw [gain_low F.good D.raised hG hG' hx]
      exact exists_congr fun t => and_congr_right fun _ => D.matrix h t x
    rw [← e]
    by_cases j : J.1 ≤ x ∧ x < J.2 + 1
    · exact iff_of_true j ((hJ x hx).1 j)
    · exact iff_of_false j (by rw [(hJ x hx).2 j]; omega)

/-- **The interval `J`**: the new maxima differ from the old ones by the sign, exactly on `J`. -/
theorem intervalT_spec {g : ℤ → ℤ} (F : Fr B n κ S) (a : At B S κ K R.old M b G g u p q m) (hM' : Rising S M') (hG' : Top S b' M' G')
    (D : (E.up = true ∧ Raise E κ S A α β b M b' M' Q ∧ ∃ l r, Grows S G G' fun x => l ≤ x ∧ x < r) ∨ (E.up = false ∧ Raise E κ S A α β b' M' b M Q)) :
    let J := intervalT B m R E
    (∀ x, S.Col x → G' x = if J.val.1 ≤ x ∧ x ≤ J.val.2 then G x + sign E.up else G x) ∧ (J.val.1 ≤ J.val.2 → B.x0 ≤ J.val.1 ∧ J.val.2 ≤ B.x1) ∧
      J.cost ≤ changedC n κ K := by
  rw [intervalT_eq]
  rcases D with ⟨up, D, conv⟩ | ⟨up, D⟩
  · obtain ⟨c1, c2, c3⟩ := changed_low F a D hM' hG' conv up
    refine ⟨fun x hx => ?_, c2, c3⟩
    have h1 := c1 x hx
    have h2 := gain_unit F.good D.raised a.top hG' hx
    simp only [sign, up, ↓reduceIte]
    split_ifs with h
    · exact h1.2 h
    · have := mt h1.1 h; omega
  · obtain ⟨c1, c2, c3⟩ := changed_high F a D hG' up
    refine ⟨fun x hx => ?_, c2, c3⟩
    have h1 := c1 x hx
    have h2 := gain_unit F.good D.raised hG' a.top hx
    simp only [sign, up, Bool.false_eq_true, ↓reduceIte]
    split_ifs with h
    · have := h1.2 h; omega
    · have := mt h1.1 h; omega

end RangeLIS.PaperText.Below
