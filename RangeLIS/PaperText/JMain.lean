import RangeLIS.PaperText.JChange

/-!
# One live maximum of the text is correct and cheap: `liveGoodT`

`moveT`: one change, for weights and patches at once.  **`liveGoodT`**: the contract `LiveGoodT` of `JSpec.lean`, that is, `lem:live` for the programs `liveStartT`, `readT`, `changeT`.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below

open RangeLIS.Steps RangeLIS.BelowHalf RangeLIS.BelowHalf.Store RangeLIS.BelowHalf.Dual
open RangeLIS.BelowHalf.Meet
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (Cheap)

variable {B : Base} {n κ K : ℕ} {S : Shape} {M M' M₀ : Mat} {b b' G G' g u p q α β b₀ G₀ g₀ u₀ : ℤ → ℤ} {E : Event} {A Q : ℤ → ℤ → Prop} {R : LiveT}
  {m m' : ℤ → ℤ → Steps ℤ} {J : ℤ × ℤ}

/-- The cost of `finishT`. -/
def finishCT (n κ K : ℕ) : ℕ := 4 * (two n (rowC n κ K + contactCT n κ K + κ) + κ) + 5 * K + (writeCT n (contactCT n κ K + K + κ) K * 8 + 1)

theorem finishT_spec (F : Fr B n κ S) (St : StoresT B K g₀ u₀) (H : At B S κ K R.old M b G g u p q m) (he : Vec.Is True g₀ B.lo B.hi R.e g)
    (hu : Vec.Is False u₀ B.lo B.hi R.u u) {W : Vec} (hW : Vec.Is False G₀ B.x0 B.x1 W G') (D : Marks E κ S A α β)
    (hM' : Rising S M') (hG' : Top S b' M' G') (see : Sees S κ K M' G' m' (W.get B.G)) (side : SideT B E S M b G M' b' G' A α J)
    (wt : (E.wt = none ∧ b' = b) ∨ ∃ w, E.wt = some w ∧ b' = fun z => if w.1 ≤ z ∧ z ≤ w.2 then b z + sign E.up else b z) :
    let r := finishT B m' R E J (contactT B m R) W
    (IsT B S G₀ g₀ u₀ r.val.1 M' b' G' ∧ r.val.2 = J) ∧ r.cost ≤ finishCT n κ K := by
  obtain ⟨p', q', hI'⟩ := exists_ends F.good hM' hG'
  have tame : Tame S M G M' G' J.1 (J.2 + 1) α β := by
    rcases side with ⟨-, hE, hJ, -⟩ | ⟨-, hE, hJ, -⟩
    · exact tame_of_edit F.good hE D.ends hJ
    · exact (tame_of_edit F.good hE D.ends hJ).symm
  have new := newContactT_spec F H.rising H.top hM' hG' see hI' D tame H.wit H.sit
  obtain ⟨e1, e2⟩ := slack_right F St H he D hM' side new wt hG'
  obtain ⟨w1, w2⟩ := wit_right F St H hu D hM' hI' side new
  have e3 : R.old.u = R.u := rfl
  rw [e3] at e1 e2 w1 w2
  simp only [finishT, val_bind, val_pure, cost_bind, cost_pure]
  exact ⟨⟨⟨hM', hG', hW, w1, e1⟩, trivial⟩, by unfold finishCT; omega⟩

/-- The cost of `changeT`. -/
def changeCT (n κ K : ℕ) : ℕ := changedC n κ K + K + finishCT n κ K

/-- **One change**, of the weights or by a patch. -/
theorem moveT {P : Price} (hP : VecGood Vec.Is P) (F : Fr B n κ S) (H : B.Good κ S M₀ b₀ G₀ g₀ u₀) (I : IsT B S G₀ g₀ u₀ R M b G) (hm : ReadsMat m κ S M)
    (hm' : ReadsMat m' κ S M') (hM' : Rising S M')
    (wt : (E.wt = none ∧ b' = b) ∨ ∃ w, E.wt = some w ∧ b' = fun z => if w.1 ≤ z ∧ z ≤ w.2 then b z + sign E.up else b z)
    (kind : (∀ z, S.Row z → B.x1 < α z) ∨ E.wt = none)
    (D : (E.up = true ∧ Raise E κ S A α β b M b' M' Q ∧ ∀ G', Top S b' M' G' → ∃ l r, Grows S G G' fun x => l ≤ x ∧ x < r) ∨
      (E.up = false ∧ Raise E κ S A α β b' M' b M Q)) :
    MovesT B S G₀ g₀ u₀ (changeT B m m' R E) M' b' G (sign E.up) (changeCT n κ (P.unit n κ)) := by
  obtain ⟨g, u, p, q, a, hu, he⟩ := I.at_ hP F H hm
  obtain ⟨T, hT⟩ := exists_top F.good (by rw [F.lo_eq, F.hi_eq]; have := F.some; omega) b' M'
  obtain ⟨e1, e2⟩ := changeT_eq B m m' R E
  obtain ⟨c1, c2, c3⟩ := intervalT_spec F a hM' hT (D.imp_left fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3 T hT⟩)
  revert e1 e2 c1 c2 c3
  generalize intervalT B m R E = J
  intro e1 e2 c1 c2 c3
  obtain ⟨w1, w2⟩ := (maxT hP F H I.max).2 J.val.1 J.val.2 (sign E.up)
  have marks : Marks E κ S A α β := by rcases D with ⟨-, D, -⟩ | ⟨-, D⟩ <;> exact D.marks
  have hG' := top_congr F.good hT fun x hx => (c1 x hx).symm
  have side : SideT B E S M b G M' b' (fun x => if J.val.1 ≤ x ∧ x ≤ J.val.2 then G x + sign E.up else G x) A α J.val := by
    rcases D with ⟨up, D, -⟩ | ⟨up, D⟩
    · have hJ : Grows S G (fun x => if J.val.1 ≤ x ∧ x ≤ J.val.2 then G x + sign E.up else G x) fun x => J.val.1 ≤ x ∧ x < J.val.2 + 1 := fun x _ => by
        simp only [sign, up, ↓reduceIte, Int.lt_add_one_iff]
        exact ⟨fun h => ite_eq_left h, fun h => ite_eq_right h⟩
      exact Or.inl ⟨up, D.edit, hJ, kindT_of F D I.top hG' hJ kind⟩
    · have hJ : Grows S (fun x => if J.val.1 ≤ x ∧ x ≤ J.val.2 then G x + sign E.up else G x) G fun x => J.val.1 ≤ x ∧ x < J.val.2 + 1 := fun x _ => by
        simp only [sign, up, Bool.false_eq_true, ↓reduceIte, Int.lt_add_one_iff]
        exact ⟨fun h => by rw [ite_eq_left h]; omega, fun h => (ite_eq_right h).symm⟩
      exact Or.inr ⟨up, D.edit, hJ, kindT_of F D hG' I.top hJ kind⟩
  obtain ⟨⟨f1, f2⟩, f3⟩ := finishT_spec F (storesT hP F H) a he hu w1 marks hM' hG' ⟨hm', (maxT hP F H w1).1⟩ side wt
  unfold MovesT
  rw [e1, e2, f2]
  exact ⟨f1, c2, by unfold changeCT; omega⟩

/-- **One live maximum, as the text has it** (`lem:live`). -/
def liveGoodT : {P // LiveGoodT P} := by
  obtain ⟨P₁, h₁⟩ := vecGood
  obtain ⟨P, hP⟩ : Cheap fun n κ => changeCT n κ (P₁.unit n κ) + (3 * P₁.unit n κ + two n (rowC n κ (P₁.unit n κ))) + 3 * P₁.unit n κ := by
    unfold changeCT changedC spotC finishCT writeCT contactCT rowC two
    cheap
  have hP' : ∀ n κ, changeCT n κ (P₁.unit n κ) + (3 * P₁.unit n κ + two n (rowC n κ (P₁.unit n κ))) + 3 * P₁.unit n κ ≤ P.unit n κ := hP
  refine ⟨P, fun n κ B S M₀ b₀ G₀ g₀ u₀ H hr hc => ?_⟩
  have F := H.fr hr hc
  have pr := hP' n κ
  refine ⟨⟨?_, ?_⟩, fun R M b G m I hm => ⟨fun x hx => ?_, fun up v w => ?_, fun E M' m' A α β hw hm' hM' HE hE => ?_⟩⟩
  · exact ⟨H.rising, H.top, (h₁ n κ B.x0 B.x1 B.G G₀ F.wide F.args H.coldG).1.1 _,
      ⟨u₀, (h₁ n κ B.lo B.hi B.u u₀ F.some F.rows H.coldU).1.1 _, H.sit, H.up⟩, g₀, (h₁ n κ B.lo B.hi B.z g₀ F.some F.rows H.coldZ.1).1.1 _, H.gap⟩
  · have c1 := (h₁ n κ B.lo B.hi B.b b₀ F.some F.rows H.coldB).1.2
    have c2 := (h₁ n κ B.x0 B.x1 B.G G₀ F.wide F.args H.coldG).1.2
    have := hP' n 0
    simp only [liveStartT, cost_bind, cost_pure]; omega
  · obtain ⟨g, u, p, q, a, -, -⟩ := I.at_ h₁ F H hm
    obtain ⟨a1, a2, a3, a4⟩ := ask_spec F a hx
    exact ⟨a1, a2, a3, by rw [readT_eq]; omega⟩
  · have mv := moveT (b' := fun z => if v ≤ z ∧ z ≤ w then b z + sign up else b z) (E := Event.weight B up v w) (A := fun _ _ => False) (α := fun _ => B.x1 + 1)
      (β := fun _ => B.x1 + 1) (Q := fun z _ => v ≤ z ∧ z ≤ w) h₁ F H I hm hm I.rising (Or.inr ⟨(v, w), rfl, rfl⟩) (Or.inl fun _ _ => by omega) (by
        cases up
        · refine Or.inr ⟨rfl, ?_⟩
          have := weight_raise S κ B false v w (fun z => if v ≤ z ∧ z ≤ w then b z + sign false else b z) M
          convert this using 2 with z
          simp only [sign, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> ring
        · refine Or.inl ⟨rfl, weight_raise S κ B true v w b M, fun G' hG' => ?_⟩
          exact grows_of F.good (weight_raise S κ B true v w b M).raised I.rising I.top hG' (a := fun _ => v) (e := fun _ => w + 1) antitone_const antitone_const
            fun z x _ => by omega)
    exact ⟨mv.1, mv.2.1, mv.2.2.trans (by omega)⟩
  · have mv := moveT (b' := b) (Q := A) h₁ F H I hm hm' hM' (Or.inl ⟨hw, rfl⟩) (Or.inr hw) (by
        rcases up : E.up with _ | _
        · simp only [up, Bool.false_eq_true, ↓reduceIte] at hE
          exact Or.inr ⟨rfl, matrix_raise hw hE HE b⟩
        · simp only [up, ↓reduceIte] at hE
          exact Or.inl ⟨rfl, matrix_raise hw hE HE b, fun G' hG' => grows_edit F.good F.ne hE hM' I.top hG'⟩)
    exact ⟨mv.1, mv.2.1, mv.2.2.trans (by omega)⟩

end RangeLIS.PaperText.Below
