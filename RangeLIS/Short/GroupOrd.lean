import RangeLIS.Short.GroupHighEdge

/-!
# Short proof: one ordinary term, the program for a list of pairs

**Paper:** `lem:group-points`: "For an ordinary term we use lem:along (a) with the rows `Ξ ∩ [x_-,x_+]`."
-/

set_option autoImplicit false

namespace RangeLIS.Short.Grp

open RangeLIS.Steps
open RangeLIS.Curve (Screen Piece Runs full tot)
open RangeLIS.BelowHalf.Meet (Mat Rising)
open RangeLIS.BelowHalf.Store (Splits)
open RangeLIS.Short.Pass
open OldRow (Old Req)

def vreq (v : Visit) : Req := ⟨v.i, v.z, v.xl, v.xh, v.runs⟩

/-- **An ordinary term**: for each pair value and site. -/
def ordT {τ : Type} (E : Old τ) (Q : Screen) (t : Term) (w : ℕ) (V : List Visit) : Steps (List TAns) := do
  let A ← mapL vreq V
  let B ← pointsT E ⟨0, 0, t.X₀, t.X₁, t.C₀, t.C₁⟩ Q w w A
  mapL (fun p => (some (p.2, p.1), [])) B

/-- **An ordinary term between the save and now**, on the names `a … b`. -/
structure OrdSit {τ : Type} (E : Old τ) (Q : Screen) (t : Term) (Go G : Group) (a b : ℤ) (nF nT κ φ ρ w M : ℕ) : Prop where
  ok : G.Ok
  inn : t.In G.h₀ G.h₁
  ends : t.C₀ ≤ t.C₁
  names : G.i₀ ≤ a ∧ a ≤ b ∧ b ≤ G.i₁
  fam : ∃ (N : Mat) (ξ : ℤ), Curve.Path (full a b t.X₀ t.X₁) nF Go.F N ∧ ∀ i x, (a ≤ i ∧ i ≤ b) → (t.X₀ ≤ x ∧ x ≤ t.X₁) → G.F i x = N i x + ξ
  scores : Curve.Path (full t.X₀ t.X₁ t.C₀ t.C₁) nT Go.T G.T
  desk : ∃ I, E.Good t.X₀ t.X₁ t.C₀ t.C₁ a b Go.F Go.T I κ
  help : Q.Good (full t.X₀ t.X₁ t.C₀ t.C₁) (fun x z => G.T x z - Go.T x z) κ φ ρ
  one : 1 ≤ κ
  dp : Deep w M (nF + nT)
  size : t.X₁ - t.X₀ ≤ M

/-- **What an ordinary term says of a pair is right.** -/
structure AnsOrd (G : Group) (t : Term) (i z : ℤ) (r : TAns) : Prop where
  none_ : r.2 = []
  le : ∀ s, r.1 = some s → t.Site s.2 ∧ ∀ x, G.SiteOf i z x → s.1 ≤ G.val i z ∧ (s.1 = G.val i z → x ≤ s.2)
  hit : ∀ x, G.SiteOf i z x → t.Site x → r.1 = some (G.val i z, x)

section
variable {τ : Type} {E : Old τ} {Q : Screen} {t : Term} {Go G : Group} {a b : ℤ} {nF nT κ φ ρ w M : ℕ} {First : ℕ → ℤ → ℤ → ℤ → Prop}

/-- The interval of sites is not empty and contains the least best site. -/
theorem visit_rows (hG : G.Ok) (ht : t.In G.h₀ G.h₁) (hn : G.i₀ ≤ a ∧ b ≤ G.i₁) {v : Visit} (g : v.Ok t Go G a b First) :
    (t.X₀ ≤ v.xl ∧ v.xl ≤ v.xh ∧ v.xh ≤ t.X₁) ∧ ∀ y, LBest t.X₀ t.X₁ (fun x => G.F v.i x + G.T x v.z) y → v.xl ≤ y ∧ y ≤ v.xh := by
  obtain ⟨s, hs⟩ := g.meets
  have cs := cut_iff.2 hs
  rw [g.cut.1, g.cut.2]
  exact ⟨⟨(cut_iff.1 ⟨le_rfl, cs.1.trans cs.2⟩).1.1, cs.1.trans cs.2, (cut_iff.1 ⟨cs.1.trans cs.2, le_rfl⟩).1.2⟩,
    fun y hy => cut_iff.2 ⟨hy.1, contacts_ordinary hG ht (hn.1.trans g.name.1) (g.name.2.trans hn.2) g.fin g.lo g.up g.meets hy⟩⟩

theorem order_rows {v v' : Visit} (hG : G.Ok) (g : v.Ok t Go G a b First) (g' : v'.Ok t Go G a b First) (h : v.Before v') : v.xh ≤ v'.xl := by
  obtain ⟨-, -, r, hr, r', hr', e1, e2⟩ := h
  have hr : v.up = some r := hr
  have hr' : v'.lo = some r' := hr'
  have u := g.up; have lo := g'.lo; have m := g.meets; have m' := g'.meets
  rw [g.cut.2, g'.cut.1]
  rw [hr] at u m ⊢; rw [hr'] at lo m' ⊢
  simp only [Option.map_some] at u m lo m' ⊢
  obtain ⟨x, x1, x2⟩ := m
  obtain ⟨y, y1, y2⟩ := m'
  exact ((rows_ordered hG ⟨(u _ rfl).1, (lo _ rfl).1, e1, e2⟩).2 ⟨x, x1, x2.2 _ rfl⟩ ⟨y, y1, y2.1 _ rfl⟩).1

/-- **lem:group-points, one ordinary term.** -/
theorem ordT_spec (H : OrdSit E Q t Go G a b nF nT κ φ ρ w M) {V : List Visit} (g : ∀ v ∈ V, v.Ok t Go G a b First) (o : V.Pairwise Visit.Before) (len : V.length ≤ M) :
    List.Forall₂ (fun v r => AnsOrd G t v.i v.z r) V (ordT E Q t w V).val ∧ (ordT E Q t w V).cost ≤ 6 * (big w * pay κ (1 + V.length + (V.map fun v => v.runs.length).sum + nF + nT + φ) ρ) := by
  obtain ⟨N, ξ, hN, e⟩ := H.fam
  obtain ⟨I, hI⟩ := H.desk
  obtain ⟨o1, o2⟩ := fam_ord (ξ := ξ) hN
  have ot : Ord t.X₀ t.X₁ t.C₀ t.C₁ G.T := ord_iff.2 H.scores.rising.2
  have ot' : Ord t.X₀ t.X₁ t.C₀ t.C₁ Go.T := ord_iff.2 H.scores.rising.1
  have sz : (2 * (M : ℤ) + 2) ≤ 2 ^ w := by exact_mod_cast H.dp.size
  have szn := H.dp.size
  have hs := H.size
  have P' := product_of (i₀ := a) (i₁ := b) H.inn.x o2 ot
  have Mo : Moment E (axis a b t.X₀ t.X₁ t.C₀ t.C₁) Go.F Go.T _ (fun i x => N i x + ξ) G.T _ I Q nF nT κ φ ρ w w :=
    ⟨⟨H.names.2.1, H.inn.x, H.ends⟩, product_of H.inn.x o1 ot', P', ⟨ξ, N, hN, fun _ _ => rfl, H.scores⟩, hI, H.help, by simp only [axis]; omega, by simp only [axis]; omega, H.dp.few⟩
  have key : ∀ v ∈ V, ∀ y, RangeLIS.Short.First (axis a b t.X₀ t.X₁ t.C₀ t.C₁) (fun i x => N i x + ξ) G.T (fun i z => mx t.X₀ t.X₁ fun s => N i s + ξ + G.T s z) v.i v.z y ↔ LBest t.X₀ t.X₁ (fun x => G.F v.i x + G.T x v.z) y := fun v hv y => by
    rw [lbest_first P' ⟨(g v hv).name, (g v hv).fin⟩]
    exact lbest_congr fun x x1 x2 => by rw [e v.i x (g v hv).name ⟨x1, x2⟩]
  have L : Listed (axis a b t.X₀ t.X₁ t.C₀ t.C₁) Go.F (fun i x => N i x + ξ) G.T (fun i z => mx t.X₀ t.X₁ fun s => N i s + ξ + G.T s z) (V.map vreq) := by
    refine ⟨List.pairwise_map.2 (o.imp_of_mem fun {v v'} hv hv' h => ⟨h.1, h.2.1, order_rows H.ok (g v hv) (g v' hv') h⟩), fun R hR => ?_, fun R hR => ?_, fun R hR => ?_, fun R hR s hs => ?_⟩ <;> obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hR <;>
      obtain ⟨r1, r2⟩ := visit_rows H.ok H.inn ⟨H.names.1, H.names.2.2⟩ (g v hv)
    · exact ⟨(g v hv).name, (g v hv).fin⟩
    · exact ⟨r1.1, r1.2.2⟩
    · exact (splits_iff fun x x1 x2 => by simp only [vreq] at x1 x2 ⊢; rw [e v.i x (g v hv).name ⟨r1.1.trans x1, x2.trans r1.2.2⟩]).1 (g v hv).runs
    · exact r2 s ((key v hv s).1 hs)
  obtain ⟨p1, p2⟩ := Mo.points L (by rw [List.length_map]; omega)
  have e0 : pointsT E ⟨0, 0, t.X₀, t.X₁, t.C₀, t.C₁⟩ Q w w (V.map vreq) = pointsT E (axis a b t.X₀ t.X₁ t.C₀ t.C₁) Q w w (V.map vreq) := rfl
  have p1 := forall_mem (List.forall₂_map_left_iff.1 p1)
  have er : runsOf (V.map vreq) = (V.map fun v => v.runs.length).sum := by simp [runsOf, vreq, Function.comp_def]
  rw [List.length_map, er] at p2
  unfold ordT
  simp only [val_bind, cost_bind, val_mapL, cost_mapL, e0]
  refine ⟨List.forall₂_map_right_iff.2 (p1.imp ?_), ?_⟩
  · rintro v p ⟨hv, h1, h2⟩
    have b1 := (key v hv p.1).1 h1
    have ev : p.2 = G.F v.i p.1 + G.T p.1 v.z := by
      rw [h2]
      have := ((lbest_first P' ⟨(g v hv).name, (g v hv).fin⟩).1 h1).mx
      exact this.trans (by rw [e v.i p.1 (g v hv).name b1.1])
    have hx : ∀ x, G.SiteOf v.i v.z x → (p.2 ≤ G.val v.i v.z ∧ (p.2 = G.val v.i v.z → x ≤ p.1) ∧ (t.Site x → p.2 = G.val v.i v.z ∧ p.1 = x)) := fun x hx => (lem_group_points H.ok H.inn ⟨H.names.1.trans (g v hv).name.1, (g v hv).name.2.trans H.names.2.2⟩ (g v hv).fin (g v hv).lo (g v hv).up hx).2.1 (g v hv).meets p.2 p.1
      ⟨(lbest_cut H.inn.x fun y hy => by
        have := contacts_ordinary H.ok H.inn (H.names.1.trans (g v hv).name.1) ((g v hv).name.2.trans H.names.2.2) (g v hv).fin (g v hv).lo (g v hv).up (g v hv).meets hy
        exact this).2 b1, ev⟩
    refine ⟨rfl, fun s hs => ?_, fun x h3 h4 => ?_⟩
    · obtain rfl := Option.some.inj hs
      exact ⟨b1.1, fun x h3 => ⟨(hx x h3).1, (hx x h3).2.1⟩⟩
    · obtain ⟨h5, h6⟩ := (hx x h3).2.2 h4
      rw [h5, h6]
  · have l := p1.length_eq
    set x := 1 + V.length + (V.map fun v => v.runs.length).sum + nF + nT + φ with hx
    have q := p2.trans (pointsN_pay H.one (nF + nT) φ ρ w V.length _)
    have q1 : big w * pay κ (2 + V.length + (V.map fun v => v.runs.length).sum + (nF + nT) + φ) ρ ≤ 2 * (big w * pay κ x ρ) := by
      calc _ ≤ big w * pay κ (2 * x) (2 * ρ) := Nat.mul_le_mul_left _ (pay_mono (by omega) (by omega))
        _ = _ := by unfold pay; ring
    have q3 : x ≤ big w * pay κ x ρ := (up H.one x).trans ((Nat.le_add_right _ ρ).trans (Nat.le_mul_of_pos_left _ (by unfold big; positivity)))
    omega

end

end RangeLIS.Short.Grp
