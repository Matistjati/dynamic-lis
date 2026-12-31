module

public import RangeLIS.BelowHalf.LiveMain

/-!
# Part 5: the live weighted maximum is correct and cheap: `liveGood`

* `exists_top`: every matrix has its maxima. `Is.at_`: what the parts need of a version, from the state. `move`: one event, for weights and matrix at once.
* **`liveGood`**: the contract `LiveGood` of `LiveContracts.lean`.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Dual

open Steps Store
open Meet
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (Cheap)

variable {B : Base} {n κ K : ℕ} {S : Shape} {M M' M₀ : Mat} {b b' G G' b₀ G₀ g₀ u₀ α β : ℤ → ℤ} {E : Event} {A R : ℤ → ℤ → Prop} {V : Roots}
  {m m' : ℤ → ℤ → Steps ℤ}

theorem exists_top (hS : S.Good) (hl : S.lo < S.hi) (b : ℤ → ℤ) (M : Mat) : ∃ G, Top S b M G := by
  classical
  have key : ∀ x, ∃ v, S.Col x → (∀ z, S.Feas z x → b z + M z x ≤ v) ∧ ∃ z, S.Feas z x ∧ b z + M z x = v := fun x => by
    by_cases hx : S.Col x
    · obtain ⟨z, h1, h2⟩ := ((Finset.Ico S.lo S.hi).filter fun z => S.Feas z x).exists_max_image (fun z => b z + M z x)
        ⟨S.lo, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨le_rfl, hl⟩, ⟨le_rfl, hl⟩, hx⟩⟩
      exact ⟨b z + M z x, fun _ => ⟨fun y hy => h2 y (Finset.mem_filter.2 ⟨Finset.mem_Ico.2 hy.1, hy⟩), z, (Finset.mem_filter.1 h1).2, rfl⟩⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose G hG using key
  exact ⟨G, fun z x h => (hG x (hS.first h)).1 z h, fun x hx => (hG x hx).2⟩

theorem top_congr (hS : S.Good) (h : Top S b M G) (e : ∀ x, S.Col x → G' x = G x) : Top S b M G' :=
  ⟨fun z x f => by rw [e x (hS.first f)]; exact h.le z x f, fun x hx => by rw [e x hx]; exact h.hit x hx⟩

/-! ### The state gives what the parts need -/

/-- What `VecGood` says about the four stores of `B`. -/
theorem stores {P : Price} (hP : VecGood Vec.Is P) (F : Fr B n κ S) (hx : B.x0 ≤ B.x1) (H : B.Good κ S M₀ b₀ G₀ g₀ u₀) :
    Stores B (P.unit n κ) b₀ G₀ g₀ u₀ ∧
    (∀ v W, Vec.Is False G₀ B.x0 B.x1 v W → (∀ x, B.x0 ≤ x → x ≤ B.x1 → (v.get B.G x).val = W x ∧ (v.get B.G x).cost ≤ P.unit n κ) ∧
      ∀ l h c, Vec.Is False G₀ B.x0 B.x1 (v.add B.G l h c).val (fun i => if l ≤ i ∧ i ≤ h then W i + c else W i) ∧ (v.add B.G l h c).cost ≤ P.unit n κ) ∧
    (∀ v W, Vec.Is False u₀ B.lo B.hi v W → ∀ z, B.lo ≤ z → z ≤ B.hi → (v.get B.u z).val = W z ∧ (v.get B.u z).cost ≤ P.unit n κ) ∧
    ∀ v W, Vec.Is True g₀ B.lo B.hi v W → ∀ l h, B.lo ≤ l → h ≤ B.hi → (IsFirst W l h 0 (v.firstLe B.z l h 0).val ∧ (v.firstLe B.z l h 0).cost ≤ P.unit n κ) ∧
      IsLast W l h 0 (v.lastLe B.z l h 0).val ∧ (v.lastLe B.z l h 0).cost ≤ P.unit n κ := by
  have pb := (hP n κ B.lo B.hi B.b b₀ F.some F.rows H.coldB).2 False
  have pG := (hP n κ B.x0 B.x1 B.G G₀ hx F.args H.coldG).2 False
  have pu := (hP n κ B.lo B.hi B.u u₀ F.some F.rows H.coldU).2 False
  have pz := (hP n κ B.lo B.hi B.z g₀ F.some F.rows H.coldZ.1).2 True
  exact ⟨⟨fun v W h => (pb v W False.elim h).2.1, fun v W h => (pz v W (fun _ => H.coldZ.2) h).2.1, fun v W h => (pu v W False.elim h).2.2.1⟩,
    fun v W h => ⟨(pG v W False.elim h).1, (pG v W False.elim h).2.1⟩, fun v W h => (pu v W False.elim h).1,
    fun v W h l k h1 h2 => ((pz v W (fun _ => H.coldZ.2) h).2.2.2 trivial).2 l k 0 h1 h2⟩

theorem Base.Good.fr (H : B.Good κ S M₀ b₀ G₀ g₀ u₀) (h1 : B.hi - B.lo ≤ n) (h2 : B.x1 - B.x0 ≤ n) : Fr B n κ S :=
  ⟨H.shape, H.some, H.begins, H.good, H.adm, h1, h2⟩

theorem Fr.wide (F : Fr B n κ S) : B.x0 ≤ B.x1 := by
  have h := F.good.full B.lo (F.row.2 ⟨le_rfl, F.some⟩)
  rw [F.stop_eq, ← F.begins] at h; omega

/-- One version, for its state and a reader of its matrix. -/
theorem Is.at_ {P : Price} (hP : VecGood Vec.Is P) (F : Fr B n κ S) (H : B.Good κ S M₀ b₀ G₀ g₀ u₀) (I : Is B S b₀ G₀ g₀ u₀ V M b G) (hm : ReadsMat m κ S M) :
    ∃ g u p q, At B S κ (P.unit n κ) V M b G g u p q m ∧ Vec.Is False u₀ B.lo B.hi V.u u ∧ Vec.Is True g₀ B.lo B.hi V.z g := by
  obtain ⟨-, s1, s2, s3⟩ := stores hP F F.wide H
  obtain ⟨u, u1, u2, u3⟩ := I.rootU
  obtain ⟨g, g1, g2⟩ := I.rootZ
  obtain ⟨p, q, hI⟩ := exists_ends F.good I.rising I.top
  exact ⟨g, u, p, q, ⟨I.rising, I.top, ⟨hm, fun x hx => (s1 _ _ I.rootG).1 x (F.col.1 hx).1 (F.col.1 hx).2⟩,
    fun z hz => s2 _ _ u1 z (F.row.1 hz).1 (F.row.1 hz).2, u2, u3, g2, s3 _ _ g1, hI⟩, u1, g1⟩

/-! ### One event -/

/-- The cost of `edit`. -/
def editC (n κ K : ℕ) : ℕ := changedC n κ K + K + finishC n κ K

/-- **One event**, on the weights or on the matrix. -/
theorem move {P : Price} (hP : VecGood Vec.Is P) (F : Fr B n κ S) (H : B.Good κ S M₀ b₀ G₀ g₀ u₀) (I : Is B S b₀ G₀ g₀ u₀ V M b G) (hm : ReadsMat m κ S M)
    (hm' : ReadsMat m' κ S M') (hM' : Rising S M')
    (wt : (E.wt = none ∧ b' = b) ∨ ∃ w, E.wt = some w ∧ b' = fun z => if w.1 ≤ z ∧ z ≤ w.2 then b z + sign E.up else b z)
    (D : (E.up = true ∧ Raise E κ S A α β b M b' M' R ∧ ∀ G', Top S b' M' G' → ∃ l r, Grows S G G' fun x => l ≤ x ∧ x < r) ∨
      (E.up = false ∧ Raise E κ S A α β b' M' b M R)) :
    Moves B S b₀ G₀ g₀ u₀ (edit B m m' V E) M' b' G (sign E.up) (editC n κ (P.unit n κ)) := by
  obtain ⟨g, u, p, q, a, hu, hz⟩ := I.at_ hP F H hm
  obtain ⟨St, s1, -, -⟩ := stores hP F F.wide H
  obtain ⟨T, hT⟩ := exists_top F.good (by rw [F.lo_eq, F.hi_eq]; have := F.some; omega) b' M'
  obtain ⟨e1, e2⟩ := edit_eq B m m' V E
  obtain ⟨w1, w2⟩ := (s1 _ _ I.rootG).2 (changed B m V E).val.1 (changed B m V E).val.2 (sign E.up)
  have marks : Marks E κ S A α β := by rcases D with ⟨-, D, -⟩ | ⟨-, D⟩ <;> exact D.marks
  have low : (∀ x, S.Col x → T x = if (changed B m V E).val.1 ≤ x ∧ x ≤ (changed B m V E).val.2 then G x + sign E.up else G x) ∧
      ((changed B m V E).val.1 ≤ (changed B m V E).val.2 → B.x0 ≤ (changed B m V E).val.1 ∧ (changed B m V E).val.2 ≤ B.x1) ∧
      (changed B m V E).cost ≤ changedC n κ (P.unit n κ) := by
    rcases D with ⟨up, D, conv⟩ | ⟨up, D⟩
    · obtain ⟨c1, c2, c3⟩ := changed_low F a D hM' hT (conv T hT) up
      refine ⟨fun x hx => ?_, c2, c3⟩
      have h1 := c1 x hx
      have h2 := gain_unit F.good D.raised I.top hT hx
      simp only [sign, up, ↓reduceIte]
      split_ifs with h
      · exact h1.2 h
      · have := mt h1.1 h; omega
    · obtain ⟨c1, c2, c3⟩ := changed_high F a D hT up
      refine ⟨fun x hx => ?_, c2, c3⟩
      have h1 := c1 x hx
      have h2 := gain_unit F.good D.raised hT I.top hx
      simp only [sign, up, Bool.false_eq_true, ↓reduceIte]
      split_ifs with h
      · have := h1.2 h; omega
      · have := mt h1.1 h; omega
  obtain ⟨c1, c2, c3⟩ := low
  have hG' := top_congr F.good hT fun x hx => (c1 x hx).symm
  have side : Side E S M G M' (fun x => if (changed B m V E).val.1 ≤ x ∧ x ≤ (changed B m V E).val.2 then G x + sign E.up else G x) A (changed B m V E).val := by
    rcases D with ⟨up, D, -⟩ | ⟨up, D⟩
    · refine Or.inl ⟨up, D.edit, fun x _ => ?_⟩
      simp only [sign, up, ↓reduceIte, Int.lt_add_one_iff]
      exact ⟨fun h => ite_eq_left h, fun h => ite_eq_right h⟩
    · refine Or.inr ⟨up, D.edit, fun x _ => ?_⟩
      simp only [sign, up, Bool.false_eq_true, ↓reduceIte, Int.lt_add_one_iff]
      exact ⟨fun h => by rw [ite_eq_left h]; omega, fun h => (ite_eq_right h).symm⟩
  obtain ⟨⟨f1, f2⟩, f3⟩ := finish_spec F St a I.rootB hz hu w1 marks hM' hG' ⟨hm', fun x hx => (s1 _ _ w1).1 x (F.col.1 hx).1 (F.col.1 hx).2⟩ side wt
  unfold Moves
  rw [e1, e2, f2]
  exact ⟨f1, c2, by unfold editC; omega⟩

/-! ### The contract -/

theorem weight_raise (S : Shape) (κ : ℕ) (B : Base) (up : Bool) (v w : ℤ) (b : ℤ → ℤ) (M : Mat) :
    Raise (Event.weight B up v w) κ S (fun _ _ => False) (fun _ => B.x1 + 1) (fun _ => B.x1 + 1) b M (fun z => if v ≤ z ∧ z ≤ w then b z + 1 else b z) M
      fun z _ => v ≤ z ∧ z ≤ w where
  edit := edit_none S M
  marks := ⟨ends_none S _, fun _ _ => ⟨rfl, Nat.zero_le _⟩, fun _ _ => ⟨fun _ _ _ _ h => h.elim, fun h => absurd h (by simp [Event.weight]), Nat.zero_le _⟩⟩
  raised z x _ := ⟨fun h => by simp only [ite_eq_left h]; ring, fun h => by simp only [ite_eq_right h]⟩
  cols _ _ := ⟨fun z _ => by simp only [Event.weight, val_pure]; omega, Nat.zero_le _⟩
  cols_down _ _ _ _ _ := ⟨le_rfl, le_rfl⟩
  weight _ h _ _ := by obtain rfl := Option.some.inj h; exact Iff.rfl
  matrix h := by simp [Event.weight] at h

theorem matrix_raise (hw : E.wt = none) (hE : Edit S M M' A) (H : E.Reads κ S A α β) (b : ℤ → ℤ) : Raise E κ S A α β b M b M' A where
  edit := hE
  marks := H.marks
  raised := raised_edit b hE
  cols x hx := ⟨fun z _ => (H.cols x hx).1 z, (H.cols x hx).2⟩
  cols_down := H.cols_down
  weight w h := by rw [hw] at h; simp at h
  matrix _ _ _ := Iff.rfl

/-- **One live weighted maximum.** -/
def liveGood : {P // LiveGood P} := by
  obtain ⟨P₁, h₁⟩ := vecGood
  obtain ⟨P, hP⟩ : Cheap fun n κ => editC n κ (P₁.unit n κ) + (3 * P₁.unit n κ + two n (rowC n κ (P₁.unit n κ))) + 4 * P₁.unit n κ := by
    unfold editC changedC spotC finishC placeC freshC rowC two
    cheap
  have hP' : ∀ n κ, editC n κ (P₁.unit n κ) + (3 * P₁.unit n κ + two n (rowC n κ (P₁.unit n κ))) + 4 * P₁.unit n κ ≤ P.unit n κ := hP
  refine ⟨P, fun n κ B S M₀ b₀ G₀ g₀ u₀ H hr hc => ?_⟩
  have F := H.fr hr hc
  have pr := hP' n κ
  refine ⟨⟨?_, ?_⟩, fun R M b G m I hm => ⟨fun x hx => ?_, fun up v w => ?_, fun E M' m' A α β hw hm' hM' HE hE => ?_⟩⟩
  · exact ⟨H.rising, H.top, (h₁ n κ B.lo B.hi B.b b₀ F.some F.rows H.coldB).1.1 _, (h₁ n κ B.x0 B.x1 B.G G₀ F.wide F.args H.coldG).1.1 _,
      ⟨u₀, (h₁ n κ B.lo B.hi B.u u₀ F.some F.rows H.coldU).1.1 _, H.sit, H.up⟩, g₀, (h₁ n κ B.lo B.hi B.z g₀ F.some F.rows H.coldZ.1).1.1 _, H.gap⟩
  · have c1 := (h₁ n κ B.lo B.hi B.b b₀ F.some F.rows H.coldB).1.2
    have c2 := (h₁ n κ B.x0 B.x1 B.G G₀ F.wide F.args H.coldG).1.2
    have := hP' n 0
    simp only [start, cost_bind, cost_pure]; omega
  · obtain ⟨g, u, p, q, a, -, -⟩ := I.at_ h₁ F H hm
    obtain ⟨a1, a2, a3, a4⟩ := ask_spec F a hx
    exact ⟨a1, a2, a3, by omega⟩
  · have mv := move (b' := fun z => if v ≤ z ∧ z ≤ w then b z + sign up else b z) (E := Event.weight B up v w) (A := fun _ _ => False) (α := fun _ => B.x1 + 1)
      (β := fun _ => B.x1 + 1) (R := fun z _ => v ≤ z ∧ z ≤ w) h₁ F H I hm hm I.rising (Or.inr ⟨(v, w), rfl, rfl⟩) (by
        cases up
        · refine Or.inr ⟨rfl, ?_⟩
          have := weight_raise S κ B false v w (fun z => if v ≤ z ∧ z ≤ w then b z + sign false else b z) M
          convert this using 2 with z
          simp only [sign, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> ring
        · refine Or.inl ⟨rfl, weight_raise S κ B true v w b M, fun G' hG' => ?_⟩
          exact grows_of F.good (weight_raise S κ B true v w b M).raised I.rising I.top hG' (a := fun _ => v) (e := fun _ => w + 1) antitone_const antitone_const
            fun z x _ => by omega)
    exact ⟨mv.1, mv.2.1, mv.2.2.trans (by omega)⟩
  · have mv := move (b' := b) (A := A) (α := α) (β := β) (R := A) h₁ F H I hm hm' hM' (Or.inl ⟨hw, rfl⟩) (by
        rcases up : E.up with _ | _
        · simp only [up, Bool.false_eq_true, ↓reduceIte] at hE
          exact Or.inr ⟨rfl, matrix_raise hw hE HE b⟩
        · simp only [up, ↓reduceIte] at hE
          exact Or.inl ⟨rfl, matrix_raise hw hE HE b, fun G' hG' => grows_edit F.good F.ne hE hM' I.top hG'⟩)
    exact ⟨mv.1, mv.2.1, mv.2.2.trans (by omega)⟩

end RangeLIS.BelowHalf.Dual
