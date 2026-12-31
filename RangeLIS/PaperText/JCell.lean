import RangeLIS.PaperText.JMain
import RangeLIS.PaperText.JCellSpec
import RangeLIS.BelowHalf.SelColdMain

/-!
# One live maximum of one input is correct and cheap: `cellGoodT`

The proof is that of `Piece.cellGood` with the new programs.  `CellT.Ok.good`, `CellT.Ok.congr`: what the piece uses about a version.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below

open RangeLIS.Steps RangeLIS.BelowHalf RangeLIS.BelowHalf.Store RangeLIS.BelowHalf.Sel
open RangeLIS.BelowHalf.Meet (Shape Mat Rising Top Wins Edit)
open RangeLIS.BelowHalf.Ord (PMat)
open RangeLIS.BelowHalf.Piece (Ctx MaskReads bent shifted bent_eq shifted_eq)
open DynLIS.CubeOuter (Price)
open DynLIS.CubeBlock.K3 (Cheap unit_mono_right)

theorem CellT.Ok.good {X : Ctx} {n K : ℕ} {ad : ℤ → ℤ} {C : CellT} {M : Mat} {b G : ℤ → ℤ} (h : C.Ok X n K ad M b G) :
    (C.shape X ad).Good ∧ C.s.lo ≤ C.s.hi ∧ C.x0 = ad C.s.lo ∧ Rising (C.shape X ad) M ∧ Top (C.shape X ad) b M G := by
  obtain ⟨M₀, b₀, G₀, g₀, u₀, h1, h2, -⟩ := h
  exact ⟨h1.good, h1.some, h1.begins, h2.rising, h2.top⟩

/-- Pairs outside of the shape do not matter, and neither do weights and maxima there. -/
theorem IsT.congr {B : Dual.Base} {S : Shape} {G₀ g₀ u₀ b b' G G' : ℤ → ℤ} {R : LiveT} {M M' : Mat} (h : IsT B S G₀ g₀ u₀ R M b G)
    (hS : S = B.shape S.adm) (h0 : B.x0 = S.adm B.lo) (up : S.Good) (hM : ∀ z x, S.Feas z x → M' z x = M z x) (hb : ∀ z, S.Row z → b' z = b z)
    (hG : ∀ x, S.Col x → G' x = G x) : IsT B S G₀ g₀ u₀ R M' b' G' := by
  have lo : S.lo = B.lo := by rw [hS]; rfl
  have st : S.stop = B.x1 + 1 := by rw [hS]; rfl
  have col : ∀ {z x}, S.Feas z x → S.Col x := fun {z x} f => ⟨(up.mono _ _ ⟨le_rfl, f.1.1.trans_lt f.1.2⟩ f.1 f.1.1).trans f.2.1, f.2.2⟩
  have sit : ∀ z x, Meet.Sits S M' G' z x ↔ Meet.Sits S M G z x := fun z x => by
    unfold Meet.Sits
    refine and_congr_right fun f => forall_congr' fun y => imp_congr_right fun f' => ?_
    rw [hM z x f, hM z y f', hG x (col f), hG y (col f')]
  refine ⟨?_, ⟨?_, ?_⟩, h.max.congr fun i h1 h2 => (hG i ⟨by rw [lo, ← h0]; exact h1, by omega⟩).symm, ?_, ?_⟩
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
  · obtain ⟨u, u1, u2, u3⟩ := h.wit
    exact ⟨u, u1, fun z hz => (sit _ _).2 (u2 z hz), u3⟩
  · obtain ⟨g, g1, g2⟩ := h.slack
    refine ⟨g, g1, fun z x hx => ?_⟩
    rw [g2 z x ((sit z x).1 hx), hb z hx.1.1, hM z x hx.1, hG x (col hx.1)]

theorem CellT.Ok.congr {X : Ctx} {n K : ℕ} {ad : ℤ → ℤ} {C : CellT} {M M' : Mat} {b b' G G' : ℤ → ℤ} (h : C.Ok X n K ad M b G)
    (hM : ∀ z x, (C.shape X ad).Feas z x → M' z x = M z x) (hb : ∀ z, (C.shape X ad).Row z → b' z = b z)
    (hG : ∀ x, (C.shape X ad).Col x → G' x = G x) : C.Ok X n K ad M' b' G' := by
  obtain ⟨M₀, b₀, G₀, g₀, u₀, h1, h2, h3⟩ := h
  exact ⟨M₀, b₀, G₀, g₀, u₀, h1, h2.congr h1.shape h1.begins h1.good hM hb hG, h3⟩

/-- **One live maximum of one input**, from the contracts of the selector, of the live maximum and of the restriction of a patch. -/
def cellGoodT {PC PL PK : Price} (hC : ColdGood PC) (hL : LiveGoodT PL) (hK : ClipGood PK) : Σ' Q : Price, {P : Price // CellGoodT Q P} := by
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
    simp only [cellStartT, val_bind, cost_bind]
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
      have good := Dual.base_good (Piece.Seed.Good.mono d2 (κ' := K) (by omega)) hs' adm
      obtain ⟨a1, a2⟩ := H.reads.adm s.lo (at' _ le_rfl hs').1 (at' _ le_rfl hs').2
      have r1 : s.hi - s.lo ≤ n := by have := H.fits.sites; have := (at' _ le_rfl hs').1; have := (at' _ hs' le_rfl).2; omega
      have r2 : X.B.x1 - ad s.lo ≤ n := by
        have := H.fits.args; have := H.fam.ad_mono X.B.s0 s.lo le_rfl (at' _ le_rfl hs').1 (at' _ le_rfl hs').2; omega
      obtain ⟨⟨l1, l2⟩, -⟩ := hL n K _ _ _ _ _ _ _ good r1 r2
      simp only [val_bind, cost_bind, val_pure, cost_pure, a1] at c1 ⊢
      refine ⟨?_, d1, G, M.val, _, G, g, w, good, l1, r1, r2⟩
      have := H.le
      have l2' : (liveStartT (X.base s (ad s.lo))).cost ≤ PL.unit n 0 := l2
      omega
  · obtain ⟨M₀, b₀, G₀, g₀, u₀, g1, g2, g3, g4⟩ := ok
    obtain ⟨-, l⟩ := hL n K _ _ _ _ _ _ _ g1 g3 g4
    obtain ⟨l1, l2, l3⟩ := l C.R N b G m g2 (Piece.ReadsMat.mono hm (by omega))
    refine ⟨fun x hx => ?_, fun up v w => ?_, fun up D N' m' A hm' rise hD hE => ?_⟩
    · obtain ⟨a1, a2, a3, a4⟩ := l1 x hx
      exact ⟨⟨a1, a2, a3⟩, a4.trans (by omega)⟩
    · obtain ⟨a1, a2, a3⟩ := l2 up v w
      refine ⟨⟨rfl, rfl⟩, ⟨M₀, b₀, G₀, g₀, u₀, g1, ?_, g3, g4⟩, a2, ?_⟩
      · rw [bent_eq, shifted_eq] at a1; exact a1
      · simp only [CellT.weightT, cost_bind, cost_pure]; omega
    · obtain ⟨⟨L, U, a, b', r⟩, L', U', a', b'', r'⟩ := hD
      have fr := g1.fr g3 g4
      have h0 : -n ≤ C.x0 := by
        have h := g1.begins
        have : C.x0 = ad C.s.lo := h
        have := H.fam.ad_mono X.B.s0 C.s.lo le_rfl hin.1 (le_trans g1.some hin.2)
        omega
      obtain ⟨e1, e2⟩ := Dual.matrix_reads hK fr up r r' (by have := hin.1; exact le_trans hs.1 this) (by have := hin.2; exact le_trans this hs.2) h0 hx.2
      obtain ⟨a1, a2, a3⟩ := l3 _ N' m' _ _ _ rfl (Piece.ReadsMat.mono hm' (by omega)) rise (Piece.Event.Reads.mono e2 (by omega)) hE
      refine ⟨⟨rfl, rfl⟩, ⟨M₀, b₀, G₀, g₀, u₀, g1, ?_, g3, g4⟩, a2, ?_⟩
      · rw [bent_eq] at a1; exact a1
      · simp only [CellT.matrixT, cost_bind, cost_pure]
        omega

/-- The same with the parts of the library put in: the selector of `lem:shared`, the live maximum of the text, the restriction of a patch. -/
def cellAllT : Σ' Q : Price, {P : Price // CellGoodT Q P} := cellGoodT coldGood.2 liveGoodT.2 clipGood.2

end RangeLIS.PaperText.Below
