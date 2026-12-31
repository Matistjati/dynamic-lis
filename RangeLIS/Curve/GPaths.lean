import RangeLIS.Curve.GBatch
import RangeLIS.Curve.GDesk
import RangeLIS.Curve.PRow

/-!
# One group: the least paths of the product (frozen inputs) × (raw group), from `frozenGood`

**Paper:** `lem:group-points`.

`Suits.told`: an answer for the family is an answer for the row.  `path_good`: `Kit.pathT` at one date.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.One

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat Rising)
open RangeLIS.Curve.High (mx First mx_congr zipL_spec exists_first)
open RangeLIS.Curve.Pass (Probe Hit Desk Row)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (Cheap)

variable {σ τ : Type} {N : Nums} {V : View σ τ} {G : Stand σ τ} {Φ : Family} {M : Mat} {R : Row} {n k r q miss κ B j m : ℕ}

theorem Suits.name (h : Suits Φ R j) {i y : ℤ} (f : (R.shape j).Feas i y) : Φ.Name i := by
  obtain ⟨⟨f1, f2⟩, -⟩ := f
  exact ⟨h.names.1 ▸ f1, h.names.2.1 ▸ (by have : i < R.n₁ + 1 := f2; omega)⟩

/-- What is known of a feasible pair of the row. -/
theorem Suits.pair (h : Suits Φ R j) (hR : R.Good m) (hj : j < R.g) {i y : ℤ} (f : (R.shape j).Feas i y) :
    Φ.Name i ∧ Φ.l i = R.l i ∧ R.d ≤ R.l i ∧ R.l i ≤ y ∧ y ≤ R.e ∧ ∀ x, R.l i ≤ x → x ≤ y → (R.shape j).Feas i x ∧ R.pairs.Feas x y := by
  have nm := h.name f
  obtain ⟨⟨f1, f2⟩, f3, f4⟩ := f
  have f1 : R.a j ≤ i := f1
  have f2 : i < R.n₁ + 1 := f2
  have f3 : R.l i ≤ y := f3
  have f4 : y < R.e + 1 := f4
  have c := hR.clip_le hj.le f1 le_rfl (show i ≤ R.n₁ by omega)
  refine ⟨nm, h.clip i nm, c.1, f3, by omega, fun x x1 x2 => ⟨⟨⟨f1, f2⟩, x1, ?_⟩, ⟨⟨?_, ?_⟩, x2, f4⟩⟩⟩
  · show x < R.e + 1; omega
  · show R.d ≤ x; omega
  · show x < R.e + 1; omega

/-- The value of the product at one date: the frozen inputs and the raw scores `M`. -/
def iced (R : Row) (j : ℕ) (M : Mat) : Mat := fun i y => mx (R.l i) y fun x => R.F j false i x + M x y

/-- What is answered to the pair `(i, y)` at the old inputs, in the words of the row. -/
structure Iced (R : Row) (j : ℕ) (M : Mat) (Note : ℤ → ℤ → Notes ℕ → Prop) (i y : ℤ) (a : Hit (Notes ℕ)) : Prop where
  val : a.val = iced R j M i y
  site : First (R.l i) y (fun x => R.F j false i x + M x y) a.site
  note : Note a.site y a.note

theorem Suits.iced (h : Suits Φ R j) (hR : R.Good m) (hj : j < R.g) {b : ℕ} {Note : ℤ → ℤ → Notes ℕ → Prop} (hN : ∀ x y a, R.pairs.Feas x y → Noted G M b x y a → Note x y a)
    {i y : ℤ} (f : (R.shape j).Feas i y) {a : Hit (Notes ℕ)} (t : Told Φ.still G M b i y a) : Iced R j M Note i y a := by
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := h.pair hR hj f
  obtain ⟨t1, t2, t3⟩ := t
  have e : ∀ x, R.l i ≤ x → x ≤ y → Φ.still.goal M i y x = R.F j false i x + M x y := fun x x1 x2 => by
    show Φ.f₀ i x + _ = _
    rw [h.frozen i x (p6 x x1 x2).1]
  have l : Φ.still.l i = R.l i := p2
  rw [l] at t1 t2
  have s := t2.congr e
  exact ⟨t1.trans (mx_congr e), s, hN _ _ _ (p6 _ s.1.1.1 s.1.1.2).2 t3⟩

/-- The points of a list for the family. -/
theorem Suits.points (h : Suits Φ R j) (hR : R.Good m) (hj : j < R.g) {L : List (ℤ × ℤ)} (hL : ∀ x ∈ L, (R.shape j).Feas x.1 x.2) : ∀ x ∈ L, Φ.Name x.1 ∧ Φ.l x.1 ≤ x.2 ∧ x.2 ≤ Φ.e := fun x hx => by
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := h.pair hR hj (hL x hx)
  exact ⟨p1, by rw [p2]; exact p4, by rw [h.names.2.2.2]; exact p5⟩

/-- The list of answers at the old inputs. -/
theorem frozen_row [Inhabited σ] {P : Price} {E : ℕ} (hP : FrozenGood P E) {low : ℤ → Steps ℤ} (hB : Base N V G Φ.still M n 0 r q miss κ B) (h : Suits Φ R j) (hR : R.Good m) (hj : j < R.g)
    (hl : ∀ i, Φ.Name i → (low i).val = Φ.l i ∧ (low i).cost ≤ κ) {Note : ℤ → ℤ → Notes ℕ → Prop} (hN : ∀ x y a, R.pairs.Feas x y → Noted G M ((N.D + 1) * miss) x y a → Note x y a)
    {L : List (ℤ × ℤ)} (hL : ∀ x ∈ L, (R.shape j).Feas x.1 x.2) (o : OrderedPts L) :
    List.Forall₂ (fun x a => Iced R j M Note x.1 x.2 a) L (frozenT N V low L).val ∧ (frozenT N V low L).cost ≤ P.unit n κ * (κ + r + 1) ^ E * (L.length + B + 1) := by
  obtain ⟨a1, a2⟩ := hP σ τ N V G Φ M low n r q miss κ B L hB hl o (h.points hR hj hL)
  exact ⟨(forall₂_mem a1).imp fun x a ⟨hx, t⟩ => h.iced hR hj hN (hL x hx) t, a2⟩

/-- The family with frozen inputs is given when the family is. -/
theorem Base.still (hB : Base N V G Φ M n k r q miss κ B) : Base N V G Φ.still M n 0 r q miss κ B where
  family := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hB.family
    exact ⟨h1, h2, h3, .refl h4.first, fun i x a b c => ⟨(h5 i x a b c).1, (h5 i x a b c).1⟩⟩
  ends := hB.ends
  raw := hB.raw
  unit := hB.unit
  view := hB.view
  nums := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hB.nums
    exact ⟨h1, h2, ⟨h3.1, (Nat.mul_le_mul_left _ (by omega)).trans h3.2⟩, h4, h5⟩

/-! ### The product -/

/-- The least site of `(i, y)`, for the scores `M`. -/
noncomputable def siteOf (R : Row) (j : ℕ) (M : Mat) (i y : ℤ) : ℤ := by
  classical exact if h : ∃ x, First (R.l i) y (fun x => R.F j false i x + M x y) x then h.choose else 0

theorem siteOf_first {i y : ℤ} (h : R.l i ≤ y) : First (R.l i) y (fun x => R.F j false i x + M x y) (siteOf R j M i y) := by
  have e := exists_first h fun x => R.F j false i x + M x y
  unfold siteOf
  rw [dif_pos e]
  exact e.choose_spec

/-- The two factors: the frozen inputs, which do not change, and the raw group. -/
def pairOfFactors (R : Row) (j : ℕ) (f : Factor) : ℕ → Factor
  | 0 => ⟨(R.shape j).Feas, fun _ => R.F j false⟩
  | _ + 1 => f

/-- The cuts of the least path: the name, the least site, the exit. -/
noncomputable def cutsOf (R : Row) (j : ℕ) (f : Factor) (d : Bool) (x : ℤ × ℤ) : ℕ → ℤ
  | 0 => x.1
  | 1 => siteOf R j (f.M d) x.1 x.2
  | _ => x.2

/-- The notes of the two factors. -/
def notesOf (Note : Bool → ℤ → ℤ → Notes ℕ → Prop) : ℕ → Bool → ℤ → ℤ → Notes ℕ → Prop
  | 0 => fun _ _ _ _ => True
  | _ + 1 => Note

theorem walk_two {f : Factor} {i y : ℤ} {P : ℕ → ℤ} : Walk (pairOfFactors R j f) 2 i y P ↔ (P 0 = i ∧ P 2 = y) ∧ (R.shape j).Feas (P 0) (P 1) ∧ f.F (P 1) (P 2) := by
  unfold Walk
  refine and_congr_right fun _ => ⟨fun h => ⟨h 0 (by omega), h 1 (by omega)⟩, fun h k hk => ?_⟩
  rcases k with _ | _ | k
  · exact h.1
  · exact h.2
  · omega

theorem sum_two {f : Factor} {d : Bool} {P : ℕ → ℤ} : walkSum (pairOfFactors R j f) 2 d P = R.F j false (P 0) (P 1) + f.M d (P 1) (P 2) := by
  unfold walkSum
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; rfl

end RangeLIS.Curve.One
