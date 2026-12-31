import RangeLIS.Curve.USGen
import RangeLIS.Curve.KSizeFindHigh

/-!
# The size of the stored numbers, searches 9: one term of either kind (`Item`)

**Paper:** `sec:formal`, "The size of the numbers".

`Space`: what the numbers of a generation need, for all its terms.  `ItemIn`: the numbers of the searches of one term at the key `b`.
`itemStart_in`, `itemMove_in`, `itemSet_in`: the programs `itemT`, `moveItemT`, `setItemT`, next to `item_start`, `item_move`, `item_set`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Size

open Steps WaveLIS
open RangeLIS.Curve.Ind (Fam Lent TermKit Desk₀ unitsOf)
open RangeLIS.BelowHalf.Store (Table)
open RangeLIS.Curve.Quest

variable {B : Lab} {g : Gen} {P : DynLIS.CubeOuter.Price} {x : Desk₀} {C : Term} {T H Z G : ℤ} {t b₀ U π a b D : ℕ} {i : Item} {real : Bool}

/-- **The numbers of a generation**: `H` bounds the axes, `Z` the entries, `T` the tables, `G` the tags of one key, `t` the keys and dates, `b₀` the depths of flat terms, `U` the units of one new family. -/
structure Space (T H Z G : ℤ) (t b₀ U : ℕ) (B : Lab) (g : Gen) : Prop where
  high : ∀ C ∈ g.terms, B.hi C = true → Room T H Z G (B.tale C) B.φ B.Λ B.W.n B.N
  names : |B.φ.n₀| ≤ H ∧ |B.φ.n₁| ≤ H
  box : ∀ C ∈ g.terms, (|C.dom.r₁| ≤ H ∧ |C.dom.r₂| ≤ H) ∧ |C.dom.c₁| ≤ H ∧ |C.dom.c₂| ≤ H ∧ |C.dom.c₂ + 1| ≤ H
  log : (B.N : ℤ) + 3 ≤ T
  tags : 0 ≤ G
  adopt : 50 * Z * (4 * B.H + 1) ≤ G
  feed : 50 * Z * (3 * U + 1) ≤ G
  keys : 2 * B.E + 1 ≤ t

/-- **The numbers of the searches of one term** at the key `b`. -/
def ItemIn (T H Z G : ℤ) (t b₀ b : ℕ) : Item → Prop
  | .high cs => HighIn T H Z G t b cs
  | .kin Ks v => KinIn H Z Ks ∧ v ≤ t
  | .flat c => ∃ X : Slab, SlabIn H H X ∧ (|X.x₀| ≤ H ∧ |X.x₁| ≤ H) ∧ X.d ≤ b₀ ∧ FlatIn T H H X t b c

theorem ItemIn.wait (h : ItemIn T H Z G t b₀ b i) (hG : 0 ≤ G) {b' : ℕ} (hb : b ≤ b') : ItemIn T H Z G t b₀ b' i := by
  cases i with
  | high cs => exact HighIn.wait h hG hb
  | kin Ks v => exact h
  | flat c => obtain ⟨X, h1, h2, h3, h4⟩ := h; exact ⟨X, h1, h2, h3, h4.mono le_rfl hb⟩

theorem sizeT_le : ∀ k w : ℕ, (sizeT k w).val ≤ k
  | 0, _ => le_rfl
  | k + 1, w => by
    simp only [sizeT, val_bind, val_ite, val_pure]
    split_ifs
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ (sizeT_le k _)

theorem flatSlab_in (h : Space T H Z G t b₀ U B g) (hC : C ∈ g.terms) (hL : B.Lends x π) (d : ℕ) : SlabIn H H (flatSlab x C d) := by
  obtain ⟨-, b1, -, b3⟩ := h.box C hC
  obtain ⟨n1, n2⟩ := hL.right.names
  exact ⟨by show |x.q.n₀| ≤ H ∧ |x.q.n₁| ≤ H; rw [n1, n2]; exact h.names, b1, b3⟩

/-! ### The birth -/

/-- **One term at its birth.** -/
theorem itemStart_in {P₁ : DynLIS.CubeOuter.Price} (h₁ : ClipBirthGood P₁) (hB : B.Ok g P) (hD : B.Desk g x B.u) (hC : C ∈ g.terms) (hL : B.Lends x π) (hS : Space T H Z G t b₀ U B g) (hb : x.kit.b ≤ b₀) : ItemIn T H Z G t b₀ (keyOf π B.u) (itemT x real π B.u B.N C).val := by
  obtain ⟨⟨k1, k2⟩, -, -⟩ := hB.price
  have sp := hB.span; have ky := hS.keys
  have hk := keyOf_half π B.u
  cases hh : B.hi C with
  | false =>
    obtain ⟨f1, f2, f3⟩ := hB.flat C hC hh
    have FT := hD.flat C hC hh
    have la := (FT.last B.u f3.le le_rfl).1
    have lb := (f1.last B.u f3.le hB.span.1).1.2
    have e : (itemT x real π B.u B.N C).val = .flat (flatBirthT B.N (keyOf π B.u) (x.kit.last C B.u).val (flatSlab x C (sizeT x.kit.b (C.dom.r₂ - C.dom.r₁).toNat).val) (weightsT x π C) (clipsT x C) (x.kit.kept C (x.kit.last C B.u).val) (x.kit.pts C (x.kit.last C B.u).val) x.kit.ext).val := by
      simp only [itemT, val_bind, FT.high, Bool.false_eq_true, if_false, val_pure]
    rw [e]
    exact ⟨_, flatSlab_in hS hC hL _, (hS.box C hC).1, (sizeT_le _ _).trans hb, flatBirth_in hS.log _ _ _ _ _ (by omega) (by omega)⟩
  | true =>
    obtain ⟨f1, f2, f4, f3, -⟩ := hB.high C hC hh
    have HT := hD.high C hC hh
    have sl : 2 * (B.W.n : ℤ) < (B.tale C).ext ∧ (B.tale C).ext + B.W.n < B.Λ := by rw [f4]; exact hB.slope
    cases real with
    | true =>
      cases e : (itemT x true π B.u B.N C).val with
      | high cs => exact itemHigh_in h₁ le_rfl f1 HT hL ⟨k1, k2⟩ sl ⟨f3, sp.1⟩ (hS.high C hC hh) (by omega) e
      | kin Ks v => simp only [itemT, val_bind, HT.high, if_true, val_pure] at e; cases e
      | flat c => simp only [itemT, val_bind, HT.high, if_true, val_pure] at e; cases e
    | false =>
      cases e : (itemT x false π B.u B.N C).val with
      | high cs => simp only [itemT, val_bind, HT.high, if_true, Bool.false_eq_true, if_false, val_pure] at e; cases e
      | kin Ks v =>
        obtain ⟨q1, q2⟩ := itemKin_in h₁ le_rfl f1 HT hL ⟨k1, k2⟩ sl ⟨f3, sp.1⟩ (hS.high C hC hh) e
        exact ⟨q1, by omega⟩
      | flat c => simp only [itemT, val_bind, HT.high, if_true, Bool.false_eq_true, if_false, val_pure] at e; cases e

/-! ### An event -/

/-- **One term that sees the event.** -/
theorem itemMove_in (hB : B.Ok g P) (hD : B.Desk g x D) (hDE : D ≤ B.E) (hC : C ∈ g.terms) (hL : B.Lends x π) (ht : B.hi C = true → Turns x.kit C (B.tale C) (B.ev C) B.K D) (h : B.ItemIs true π a b C i) (hb : b < 2 * D ∧ B.u ≤ a / 2 ∧ a ≤ b) (calm : B.Calm C (b / 2) D)
    (hw : SameOn C.dom B.φ (wts B.φ B.Λ C.dom.r₁ π) (B.Φ C b)) (hS : Space T H Z G t b₀ U B g) (hi : ItemIn T H Z G t b₀ b i) : ItemIn T H Z G t b₀ (2 * D) (moveItemT x π D C i).val := by
  obtain ⟨⟨k1, k2⟩, k3, k4⟩ := hB.price
  have ky := hS.keys
  unfold Lab.ItemIs at h
  cases hh : B.hi C <;> simp only [hh, if_true, if_false, Bool.false_eq_true] at h
  · obtain ⟨f1, f2, f3⟩ := hB.flat C hC hh
    obtain ⟨c, d, rfl, -, -⟩ := h
    obtain ⟨X, h1, h2, h3, h4⟩ := hi
    have hu : (B.flat C).u ≤ D := by rw [f3]; omega
    have la := ((hD.flat C hC hh).last D hu le_rfl).1
    have lb := (f1.last D hu hDE).1.2
    simp only [moveItemT, val_bind, val_pure]
    exact ⟨X, h1, h2, h3, (flatMove_in h4 (show 2 * D ≤ t by omega) (by rw [la]; omega) _ _ _ _ _).mono le_rfl hb.1⟩
  · obtain ⟨f1, f2, f4, f3, f5⟩ := hB.high C hC hh
    obtain ⟨cs, rfl, h⟩ := h
    have ex : ∃ cs', (moveItemT x π D C (.high cs)).val = .high cs' := by
      cases tt : x.kit.turned C with
      | none => exact ⟨cs, by simp only [moveItemT, tt, val_pure]⟩
      | some L => simp only [moveItemT, tt, val_bind, val_pure]; exact ⟨_, rfl⟩
    obtain ⟨cs', e⟩ := ex
    rw [e]
    exact moveHigh_in f1 (hD.high C hC hh) (ht hh) hL ⟨k1.trans k3, k2.trans k3⟩ hDE h ⟨hb.1, by rw [f3]; exact hb.2.1⟩ (calm.1 hh) (by rw [f2]; exact hw) (hS.high C hC hh) (fun s => hB.few C hC s D) hS.adopt (by omega) hi e

/-! ### A new family -/

/-- **One term that a change cuts**; `F`: the changes that it has got. -/
theorem itemSet_in (hB : B.Ok g P) (hD : B.Desk g x D) (hDE : B.u ≤ D ∧ D ≤ B.E) (hC : C ∈ g.terms) (hL : B.Lends x π) (hL' : B.Lends x D) (hper : B.per (2 * D + 1) = D) (h : B.ItemIs true π a (2 * D) C i) (hw : SameOn C.dom B.φ (wts B.φ B.Λ C.dom.r₁ π) (B.Φ C (2 * D)))
    {o : ℕ} {R : Table (List Shift)} {F : List Shift} (hT : (R.get ((C.name - o : ℕ) : ℤ)).val.getD [] = F) (hF : unitsOf F ≤ U)
    (hG : ∀ i y, (full B.φ.n₀ B.φ.n₁ C.dom.r₁ C.dom.r₂).Feas i y → B.Φ C (2 * D + 1) i y = B.Φ C (2 * D) i y + nameLine (localOf B.φ.lo C.dom.r₁ C.dom.r₂ (named B.φ.n₀ B.φ.n₁ F)) i y)
    (hS : Space T H Z G t b₀ U B g) (hZ : 0 ≤ Z) (hi : ItemIn T H Z G t b₀ (2 * D) i) : ItemIn T H Z G t b₀ (2 * D + 1) (setItemT x π D o R C i).val := by
  obtain ⟨⟨k1, k2⟩, k3, k4⟩ := hB.price
  have ky := hS.keys
  obtain ⟨l1, -, l3, l4⟩ := localT_spec (r₁ := C.dom.r₁) (r₂ := C.dom.r₂) (n₀ := B.φ.n₀) (n₁ := B.φ.n₁) (lo := B.φ.lo) hL.right.low F
  set V := localOf B.φ.lo C.dom.r₁ C.dom.r₂ (named B.φ.n₀ B.φ.n₁ F) with eV
  have nn := hL.right.names
  have ev : (setItemT x π D o R C i).val = i ∨ (setItemT x π D o R C i).val = (feedItemT x π D C V i).val := by
    cases hV : V with
    | nil => left; simp only [setItemT, val_bind, hT, nn.1, nn.2, l1, hV, val_pure]
    | cons v V' => right; simp only [setItemT, val_bind, hT, nn.1, nn.2, l1, hV]
  rcases ev with e | e <;> rw [e]
  · exact hi.wait hS.tags (Nat.le_succ _)
  unfold Lab.ItemIs at h
  cases hh : B.hi C <;> simp only [hh, if_true, if_false, Bool.false_eq_true] at h
  · obtain ⟨c, d, rfl, -, -⟩ := h
    obtain ⟨X, h1, h2, h3, h4⟩ := hi
    simp only [feedItemT, val_bind, val_pure]
    exact ⟨X, h1, h2, h3, flatFeed_in h4 h1 (by omega) _ _⟩
  · obtain ⟨f1, f2, f4, f3, f5⟩ := hB.high C hC hh
    obtain ⟨cs, rfl, h⟩ := h
    have ex : ∃ cs', (feedItemT x π D C V (.high cs)).val = .high cs' := by simp only [feedItemT, val_bind, val_pure]; exact ⟨_, rfl⟩
    obtain ⟨cs', e⟩ := ex
    rw [e]
    have hw' : SameOn C.dom B.φ (B.Φ C (2 * D + 1)) (wts B.φ B.Λ C.dom.r₁ D) := fun i y _ => by unfold Lab.Φ; rw [hper]
    exact feedHigh_in f1 (hD.high C hC hh) hL hL' ⟨k1.trans k3, k2.trans k3⟩ hDE.2 h (by rw [f3]; exact hDE.1) (by rw [f2]; exact hw) (by rw [f2]; exact hw') l4 (by rw [f2]; exact hG) (hS.high C hC hh)
      ((mul_le_mul_of_nonneg_left (by have := l3.trans hF; omega) (by omega)).trans hS.feed) (by omega) hi e

end RangeLIS.Curve.Size
