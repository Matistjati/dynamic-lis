module

public import RangeLIS.BelowHalf.PieceNameDefs
public import RangeLIS.BelowHalf.LiveUse

/-!
# Part 7: one cell

The only file of this part that speaks of the roots and readers of parts 4 and 5. A cell is one weighted maximum for one name. `Ctx.Good`: what the selector gives. `Cell.Ok`: the
cell is right for the weights `b`, the matrix `M` and the maxima `G`.

* **`cellGood`** (`CellGood`): from the contracts `ColdGood`, `LiveGood`, `ClipGood`: the first state, reading, a change of the weights, and a change of
  the matrix with a mask that is given for all names. One price for each.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Piece

open Steps Store Sel
open Ord (PMat)
open Meet (Shape Mat Rising Top Wins Edit)
open DynLIS.CubeOuter (Price)
open DynLIS.CubeBlock (Fit)
open DynLIS.CubeBlock.K3

/-! ### What is given -/

/-- `F` are the weights of the names, `M` the matrix at the installation; `κ` bounds one reading, `κ'` one question to the selector. -/
structure Ctx.Good (X : Ctx) (n κ κ' : ℕ) (F M : PMat) (lo ad : ℤ → ℤ) : Prop where
  fam : Family X.B F M lo ad
  fits : Fits X.B ad n
  reads : X.S.Reads κ X.B F M lo ad
  le : κ ≤ κ'
  right : Right X.S X.B X.T F M κ'

/-- The rows and arguments of a cell. -/
def Cell.shape (X : Ctx) (C : Cell) (ad : ℤ → ℤ) : Shape := C.s.shape X.B ad

/-- **The cell is right** for the weights `b`, the matrix `M` and the maxima `G`. `K` bounds one reading of an initial function. -/
def Cell.Ok (X : Ctx) (n K : ℕ) (ad : ℤ → ℤ) (C : Cell) (M : Mat) (b G : ℤ → ℤ) : Prop :=
  ∃ (M₀ : Mat) (b₀ G₀ g₀ u₀ : ℤ → ℤ), (X.base C.s C.x0).Good K (C.shape X ad) M₀ b₀ G₀ g₀ u₀ ∧
    Dual.Is (X.base C.s C.x0) (C.shape X ad) b₀ G₀ g₀ u₀ C.R M b G ∧ C.s.hi - C.s.lo ≤ n ∧ X.B.x1 - C.x0 ≤ n

/-- `g` with one more or one less on `J`. -/
def bent (up : Bool) (J : ℤ × ℤ) (g : ℤ → ℤ) : ℤ → ℤ := fun x => g x + if J.1 ≤ x ∧ x ≤ J.2 then sign up else 0

theorem Cell.Ok.good {X : Ctx} {n K : ℕ} {ad : ℤ → ℤ} {C : Cell} {M : Mat} {b G : ℤ → ℤ} (h : C.Ok X n K ad M b G) :
    (C.shape X ad).Good ∧ C.s.lo ≤ C.s.hi ∧ C.x0 = ad C.s.lo ∧ Rising (C.shape X ad) M ∧ Top (C.shape X ad) b M G := by
  obtain ⟨M₀, b₀, G₀, g₀, u₀, h1, h2, -⟩ := h
  exact ⟨h1.good, h1.some, h1.begins, h2.rising, h2.top⟩

/-- Entries outside of the shape do not matter, and neither do weights and maxima there. -/
theorem Dual.Is.congr {B : Dual.Base} {S : Shape} {b₀ G₀ g₀ u₀ b b' G G' : ℤ → ℤ} {R : Dual.Roots} {M M' : Mat} (h : Dual.Is B S b₀ G₀ g₀ u₀ R M b G)
    (hS : S = B.shape S.adm) (h0 : B.x0 = S.adm B.lo) (up : S.Good) (hM : ∀ z x, S.Feas z x → M' z x = M z x) (hb : ∀ z, S.Row z → b' z = b z)
    (hG : ∀ x, S.Col x → G' x = G x) : Dual.Is B S b₀ G₀ g₀ u₀ R M' b' G' := by
  have lo : S.lo = B.lo := by rw [hS]; rfl
  have hi : S.hi = B.hi + 1 := by rw [hS]; rfl
  have st : S.stop = B.x1 + 1 := by rw [hS]; rfl
  have col : ∀ {z x}, S.Feas z x → S.Col x := fun {z x} f => ⟨(up.mono _ _ ⟨le_rfl, f.1.1.trans_lt f.1.2⟩ f.1 f.1.1).trans f.2.1, f.2.2⟩
  have sit : ∀ z x, Meet.Sits S M' G' z x ↔ Meet.Sits S M G z x := fun z x => by
    unfold Meet.Sits
    refine and_congr_right fun f => forall_congr' fun y => imp_congr_right fun f' => ?_
    rw [hM z x f, hM z y f', hG x (col f), hG y (col f')]
  refine ⟨?_, ⟨?_, ?_⟩, h.rootB.congr fun i h1 h2 => (hb i ⟨by omega, by omega⟩).symm, h.rootG.congr fun i h1 h2 => (hG i ⟨by rw [lo, ← h0]; exact h1, by omega⟩).symm, ?_, ?_⟩
  · intro s t j k hs h1 f h2 hk
    have r := h.rising s t j k hs h1 f h2 hk
    have ts := up.mono s t hs f.1 h1
    have := f.2.1
    rw [hM s k ⟨hs, by omega, hk⟩, hM t j f, hM s j ⟨hs, by omega, by omega⟩, hM t k ⟨f.1, by omega, hk⟩]
    exact r
  · intro z x f; rw [hb z f.1, hM z x f, hG x (col f)]; exact h.top.le z x f
  · intro x hx
    obtain ⟨z, f, e⟩ := h.top.hit x hx
    exact ⟨z, f, by rw [hb z f.1, hM z x f, hG x hx]; exact e⟩
  · obtain ⟨u, u1, u2, u3⟩ := h.rootU
    exact ⟨u, u1, fun z hz => (sit _ _).2 (u2 z hz), u3⟩
  · obtain ⟨g, g1, g2⟩ := h.rootZ
    refine ⟨g, g1, fun z x hx => ?_⟩
    rw [g2 z x ((sit z x).1 hx), hb z hx.1.1, hM z x hx.1, hG x (col hx.1)]

theorem Cell.Ok.congr {X : Ctx} {n K : ℕ} {ad : ℤ → ℤ} {C : Cell} {M M' : Mat} {b b' G G' : ℤ → ℤ} (h : C.Ok X n K ad M b G)
    (hM : ∀ z x, (C.shape X ad).Feas z x → M' z x = M z x) (hb : ∀ z, (C.shape X ad).Row z → b' z = b z)
    (hG : ∀ x, (C.shape X ad).Col x → G' x = G x) : C.Ok X n K ad M' b' G' := by
  obtain ⟨M₀, b₀, G₀, g₀, u₀, h1, h2, h3⟩ := h
  exact ⟨M₀, b₀, G₀, g₀, u₀, h1, Dual.Is.congr h2 h1.shape h1.begins h1.good hM hb hG, h3⟩

/-! ### Longer readings -/

theorem Cold.Reads.mono {C : Cold} {κ κ' : ℕ} {lo hi : ℤ} {f : ℤ → ℤ} (H : C.Reads κ lo hi f) (h : κ ≤ κ') : C.Reads κ' lo hi f :=
  ⟨H.val, fun i a b => (H.cost i a b).trans h, fun i j a b c => (H.least_cost i j a b c).trans h⟩

theorem Seed.Good.mono {s : Seed} {S : Src} {B : Frame} {T : Tree} {M : PMat} {ad b G g u : ℤ → ℤ} {κ κ' : ℕ} (H : s.Good S B T M ad b κ G g u) (h : κ ≤ κ') :
    s.Good S B T M ad b κ' G g u :=
  { H with
    coldB := Cold.Reads.mono H.coldB h
    coldG := Cold.Reads.mono H.coldG h
    ext := fun x a b => ⟨(H.ext x a b).1.trans h, (H.ext x a b).2⟩
    coldGap := ⟨Cold.Reads.mono H.coldGap.1 h, H.coldGap.2⟩
    coldU := Cold.Reads.mono H.coldU h }

theorem ReadsMat.mono {m : ℤ → ℤ → Steps ℤ} {κ κ' : ℕ} {S : Shape} {M : Mat} (H : Dual.ReadsMat m κ S M) (h : κ ≤ κ') : Dual.ReadsMat m κ' S M :=
  fun z x f => ⟨(H z x f).1, (H z x f).2.trans h⟩

theorem Event.Reads.mono {E : Dual.Event} {κ κ' : ℕ} {S : Shape} {A : ℤ → ℤ → Prop} {α β : ℤ → ℤ} (H : E.Reads κ S A α β) (h : κ ≤ κ') : E.Reads κ' S A α β :=
  ⟨H.ends, fun z hz => ⟨(H.rows z hz).1, (H.rows z hz).2.trans h⟩, fun x hx => ⟨(H.cols x hx).1, (H.cols x hx).2.trans h⟩, H.cols_down,
    fun l r => ⟨(H.hull l r).1, (H.hull l r).2.1, (H.hull l r).2.2.trans h⟩⟩

/-! ### The contract -/

/-- The directories of a mask for all names. -/
def MaskReads (n κ : ℕ) (D : Mask) (A : ℤ → ℤ → Prop) : Prop :=
  (∃ L U a b, DirReads n κ L U D.rows A a b) ∧ ∃ L U a b, DirReads n κ L U D.cols (fun x z => A z x) a b

/-- The entries of a mask in the rows and arguments of the cell. -/
def Cell.cut (X : Ctx) (C : Cell) (A : ℤ → ℤ → Prop) : ℤ → ℤ → Prop := fun z x => A z x ∧ (C.s.lo ≤ z ∧ z ≤ C.s.hi) ∧ C.x0 ≤ x ∧ x ≤ X.B.x1

/-- What an event returns: the new version, whose maxima differ by one exactly on `J`, and the interval `J` in the range of the arguments. -/
def Cell.Moves (X : Ctx) (n K : ℕ) (ad : ℤ → ℤ) (C : Cell) (r : Steps (Cell × (ℤ × ℤ))) (M' : Mat) (b' G : ℤ → ℤ) (up : Bool) (u : ℕ) : Prop :=
  (r.val.1.s = C.s ∧ r.val.1.x0 = C.x0) ∧ r.val.1.Ok X n K ad M' b' (bent up r.val.2 G) ∧ (r.val.2.1 ≤ r.val.2.2 → C.x0 ≤ r.val.2.1 ∧ r.val.2.2 ≤ X.B.x1) ∧ r.cost ≤ u

/-- **The contract of a cell.** `Q.unit n κ` bounds one reading of an initial function, `P.unit n κ` one operation. -/
def CellGood (Q P : Price) : Prop := ∀ (n κ₀ κ : ℕ) (X : Ctx) (F M : PMat) (lo ad : ℤ → ℤ), X.Good n κ₀ κ F M lo ad →
  (-n ≤ X.B.s0 ∧ X.B.s1 ≤ n) → (-n ≤ ad X.B.s0 ∧ X.B.x1 ≤ n) → let K := Q.unit n κ; let u := P.unit n κ
  (∀ i c, X.B.n0 ≤ i → i ≤ X.B.n1 → let r := Cell.make X i c
    r.cost ≤ u ∧ match r.val with
      | none => ∀ z x, ¬ (F.ok i z ∧ M.ok z x)
      | some C => (∀ z, F.ok i z ∧ (∃ x, M.ok z x) ↔ C.s.lo ≤ z ∧ z ≤ C.s.hi) ∧ ∃ G, C.Ok X n K ad M.val (fun z => F.val i z - c) G) ∧
  ∀ (C : Cell) (m : ℤ → ℤ → Steps ℤ) (N : Mat) (b G : ℤ → ℤ), C.Ok X n K ad N b G → (X.B.s0 ≤ C.s.lo ∧ C.s.hi ≤ X.B.s1) → Dual.ReadsMat m κ (C.shape X ad) N →
    (∀ x, (C.shape X ad).Col x → let r := C.ask X m x
      (r.val.1 = G x ∧ IsLeast {z | Wins (C.shape X ad) b N G z x} r.val.2.1 ∧ IsGreatest {z | Wins (C.shape X ad) b N G z x} r.val.2.2) ∧ r.cost ≤ u) ∧
    (∀ up v w, C.Moves X n K ad (C.weight X m up v w) N (shifted up v w b) G up u) ∧
    ∀ (up : Bool) (D : Mask) (N' : Mat) (m' : ℤ → ℤ → Steps ℤ) (A : ℤ → ℤ → Prop), Dual.ReadsMat m' κ (C.shape X ad) N' → Rising (C.shape X ad) N' → MaskReads n κ D A →
      (if up then Edit (C.shape X ad) N N' (C.cut X A) else Edit (C.shape X ad) N' N (C.cut X A)) → C.Moves X n K ad (C.matrix X m m' up D) N' b G up u

theorem sign_eq (up : Bool) : Dual.sign up = sign up := rfl

theorem bent_eq (up : Bool) (J : ℤ × ℤ) (G : ℤ → ℤ) : (fun x => if J.1 ≤ x ∧ x ≤ J.2 then G x + Dual.sign up else G x) = bent up J G :=
  funext fun x => by unfold bent; rw [sign_eq]; split_ifs <;> ring

theorem shifted_eq (up : Bool) (v w : ℤ) (b : ℤ → ℤ) : (fun z => if v ≤ z ∧ z ≤ w then b z + Dual.sign up else b z) = shifted up v w b :=
  funext fun x => by unfold shifted; rw [sign_eq]; split_ifs <;> ring

/-- **One cell, from the contracts of parts 3, 4 and 5.** -/
def cellGood {PC PL PK : Price} (hC : ColdGood PC) (hL : Dual.LiveGood PL) (hK : ClipGood PK) : Σ' Q : Price, {P : Price // CellGood Q P} := by
  obtain ⟨Q, hQ⟩ : Cheap fun n κ => PC.unit n κ + κ + PK.unit n κ := by cheap
  obtain ⟨P, hP⟩ : Cheap fun n κ => PC.unit n κ + κ + PL.unit n 0 + 2 * PK.unit n κ + PL.unit n (Q.unit n κ) := by cheap
  refine ⟨Q, P, ?_⟩
  intro n κ₀ κ X F M lo ad H hs hx K u
  have q := hQ n κ
  have p := hP n κ
  beta_reduce at q p
  have eK : PL.unit n K = PL.unit n (Q.unit n κ) := rfl
  have eQ : K = Q.unit n κ := rfl
  have eu : u = P.unit n κ := rfl
  refine ⟨fun i c i1 i2 => ?_, fun C m N b G ok hin hm => ?_⟩
  · obtain ⟨c1, c2⟩ := hC n κ₀ κ X.B X.S X.T F M lo ad i c H.fam H.fits H.reads H.le H.right i1 i2
    have hc := unit_mono_right PC n H.le
    have some' := @Dual.make_some X.S X.B i c
    simp only [Cell.make, val_bind, cost_bind]
    generalize Seed.make X.S X.B i c = r at c1 c2 some' ⊢
    obtain ⟨o, k⟩ := r
    cases o with
    | none => exact ⟨by simp only [cost_pure] at c1 ⊢; omega, c2⟩
    | some s =>
      obtain ⟨d1, G, g, w, d2⟩ := c2
      have hs' := some' rfl
      have at' : ∀ z, s.lo ≤ z → z ≤ s.hi → X.B.s0 ≤ z ∧ z ≤ X.B.s1 := fun z h1 h2 => ((H.fam.okF i z).1 ((d1 z).2 ⟨h1, h2⟩).1).2.1
      have adm : ∀ z, s.lo ≤ z → z ≤ s.hi → (X.S.adm z).val = ad z ∧ (X.S.adm z).cost ≤ K := fun z h1 h2 => by
        obtain ⟨a1, a2⟩ := H.reads.adm z (at' z h1 h2).1 (at' z h1 h2).2
        have := H.le
        exact ⟨a1, by omega⟩
      have good := Dual.base_good (Seed.Good.mono d2 (κ' := K) (by omega)) hs' adm
      obtain ⟨a1, a2⟩ := H.reads.adm s.lo (at' _ le_rfl hs').1 (at' _ le_rfl hs').2
      have r1 : s.hi - s.lo ≤ n := by have := H.fits.sites; have := (at' _ le_rfl hs').1; have := (at' _ hs' le_rfl).2; omega
      have r2 : X.B.x1 - ad s.lo ≤ n := by
        have := H.fits.args; have := H.fam.ad_mono X.B.s0 s.lo le_rfl (at' _ le_rfl hs').1 (at' _ le_rfl hs').2; omega
      obtain ⟨⟨l1, l2⟩, -⟩ := hL n K _ _ _ _ _ _ _ good r1 r2
      simp only [val_bind, cost_bind, val_pure, cost_pure, a1] at c1 ⊢
      refine ⟨?_, d1, G, M.val, _, G, g, w, good, l1, r1, r2⟩
      have := H.le
      have l2' : (Dual.start (X.base s (ad s.lo))).cost ≤ PL.unit n 0 := l2
      omega
  · obtain ⟨M₀, b₀, G₀, g₀, u₀, g1, g2, g3, g4⟩ := ok
    obtain ⟨-, l⟩ := hL n K _ _ _ _ _ _ _ g1 g3 g4
    obtain ⟨l1, l2, l3⟩ := l C.R N b G m g2 (ReadsMat.mono hm (by omega))
    refine ⟨fun x hx => ?_, fun up v w => ?_, fun up D N' m' A hm' rise hD hE => ?_⟩
    · obtain ⟨a1, a2, a3, a4⟩ := l1 x hx
      exact ⟨⟨a1, a2, a3⟩, a4.trans (by omega)⟩
    · obtain ⟨a1, a2, a3⟩ := l2 up v w
      refine ⟨⟨rfl, rfl⟩, ⟨M₀, b₀, G₀, g₀, u₀, g1, ?_, g3, g4⟩, a2, ?_⟩
      · rw [bent_eq, shifted_eq] at a1; exact a1
      · simp only [Cell.weight, cost_bind, cost_pure]; omega
    · obtain ⟨⟨L, U, a, b', r⟩, L', U', a', b'', r'⟩ := hD
      have fr := g1.fr g3 g4
      have h0 : -n ≤ C.x0 := by
        have h := g1.begins
        have : C.x0 = ad C.s.lo := h
        have := H.fam.ad_mono X.B.s0 C.s.lo le_rfl hin.1 (le_trans g1.some hin.2)
        omega
      obtain ⟨e1, e2⟩ := Dual.matrix_reads hK fr up r r' (by have := hin.1; exact le_trans hs.1 this) (by have := hin.2; exact le_trans this hs.2) h0 hx.2
      obtain ⟨a1, a2, a3⟩ := l3 _ N' m' _ _ _ rfl (ReadsMat.mono hm' (by omega)) rise (Event.Reads.mono e2 (by omega)) hE
      refine ⟨⟨rfl, rfl⟩, ⟨M₀, b₀, G₀, g₀, u₀, g1, ?_, g3, g4⟩, a2, ?_⟩
      · rw [bent_eq] at a1; exact a1
      · simp only [Cell.matrix, cost_bind, cost_pure]
        omega

end RangeLIS.BelowHalf.Piece
