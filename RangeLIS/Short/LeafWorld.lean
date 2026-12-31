import RangeLIS.Short.LeafNear
import RangeLIS.Short.LeafCuts

/-!
# Leaf units, part 7: the numbers of a leaf unit in the true history; an event on an ordinary term

**Paper (short proof):** `lem:small`, `lem:prices`.

* `Sit`: the small triangle of paper 2 is the place `I` of the history `W`.
* `flAt`, `slAt`: the legs of a layer with the pivots `ps` at a date, as the contract has them (`LayerView.at_`); **`fl_lay`**, **`sl_lay`**: they are those of the library, whose pivots begin with `0`.
* `seen_one`, `seen_two`: how `seen` grows.
* **`ord_push`**: an event on an ordinary term.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Leaf

open RangeLIS.Steps WaveLIS
open RangeLIS.Curve hiding Place Term
open RangeLIS.Curve.Little
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.PaperText.Below (Ev)
open RangeLIS.BelowHalf.Meet (Mat Shape)
open RangeLIS.BelowHalf.Sel (Marks)
open DynLIS.CubeOuter (Price lg)
open RangeLIS.BelowHalf (Term band)
open RangeLIS.BelowHalf.Piece (Turns Keep score_band mark_mem)
open RangeLIS.BelowHalf.Store (MaskGood)

variable {σs σl : Type} {K : Kit σs σl} {V : Keep σs σl} {PL PS PM PR : Price} {b : ℕ} {W : Truth} {I : Place} {q : Site} {s₀ now : ℕ}

/-- **The small triangle is the place `I`.** -/
structure Sit (b : ℕ) (W : Truth) (I : Place) (q : Site) (s₀ now : ℕ) : Prop where
  hW : W.Ok b
  site : SiteOf q W I
  slab : I.a ≤ I.b
  slope : q.L = Om W.n
  given : Little.Given q (listOf W I) (actOn W I) s₀ now

/-! ### Events -/

theorem seen_two {u m D : ℕ} (h : u ≤ m) (h' : m ≤ D) (l w : ℤ) : seen W I u D l w = seen W I u m l w + seen W I m D l w := by
  unfold seen; rw [Place.own_split h h', List.filter_append, List.length_append]

theorem seen_nil {u D : ℕ} (h : I.own W u D = []) (l w : ℤ) : seen W I u D l w = 0 := by unfold seen; rw [h]; rfl

theorem seen_one {u D : ℕ} {v : Ev} (h : I.own W u D = [v]) (l w : ℤ) : seen W I u D l w = if l < v.c.2 ∧ v.c.2 ≤ w then 1 else 0 := by
  unfold seen; rw [h, List.filter_singleton]
  by_cases c : l < v.c.2 ∧ v.c.2 ≤ w
  · rw [if_pos c, decide_eq_true c]; rfl
  · rw [if_neg c, decide_eq_false c]; rfl

theorem act_one {t : ℕ} {v : Ev} (h : I.own W t (t + 1) = [v]) : actOn W I t = some (v.ins, v.c) := by unfold actOn; rw [h]; rfl

/-! ### Legs with the numbers of the contract -/

def mkOf (ps : Array PaperText.Below.Pt) (p : ℤ) : PaperText.Below.Pt := ps.getD (p - 1).toNat (0, 0)

noncomputable def flAt (W : Truth) (I : Place) (ps : Array PaperText.Below.Pt) (D : ℕ) : Mat := legFirst (ptsOf W I D) I.a (mkOf ps) (Om W.n)
noncomputable def slAt (W : Truth) (I : Place) (ps : Array PaperText.Below.Pt) (D : ℕ) : Mat := legSecond (ptsOf W I D) I.b (mkOf ps) (Om W.n)

theorem at_fl (l : LayerView) (D : ℕ) : (l.at_ W I D).fl = flAt W I l.ps D := rfl
theorem at_sl (l : LayerView) (D : ℕ) : (l.at_ W I D).sl = slAt W I l.ps D := rfl

theorem mk_pt (l : Lay) (p : ℤ) : mkOf l.ps p = l.pt (p - 1) := rfl

/-- What the pivots of a layer satisfy. -/
structure Pivots (I : Place) (t : Term) (ps : Array PaperText.Below.Pt) : Prop where
  marks : Marks I.a I.b 1 ps.size (mkOf ps)
  up : ∀ p r : ℤ, 1 ≤ p → p < r → r ≤ ps.size → (mkOf ps p).2 < (mkOf ps r).2
  inside : ∀ p : ℤ, 1 ≤ p → p ≤ ps.size → t.l < (mkOf ps p).2 ∧ (mkOf ps p).2 ≤ t.w

theorem pivots_of (hq : SiteOf q W I) {t : Term} {Z₀ : List Point} {k κ : ℕ} {l : Lay} (h : LayIs q t Z₀ k l κ) : Pivots I t l.ps := by
  have mem : ∀ p : ℤ, 1 ≤ p → p ≤ l.ps.size → l.ps.toList[(p - 1).toNat]? = some (mkOf l.ps p) := fun p h1 h2 => (mark_mem (ps := l.ps) (p := p - 1) (by omega) (by omega)).2
  have ord : ∀ p r : ℤ, 1 ≤ p → p < r → r ≤ l.ps.size → (mkOf l.ps r).1 < (mkOf l.ps p).1 ∧ (mkOf l.ps p).2 < (mkOf l.ps r).2 := fun p r h1 h2 h3 => by
    obtain ⟨a1, a2⟩ := List.getElem?_eq_some_iff.1 (mem p h1 (by omega))
    obtain ⟨b1, b2⟩ := List.getElem?_eq_some_iff.1 (mem r (by omega) h3)
    have := List.pairwise_iff_getElem.1 h.strict _ _ a1 b1 (by omega)
    rwa [a2, b2] at this
  have ins := fun (p : ℤ) (h1 : 1 ≤ p) (h2 : p ≤ l.ps.size) => h.rim.inside (p - 1) (by omega) (by omega)
  refine ⟨⟨fun p h1 h2 => ?_, fun p r hp hr hpr => ?_⟩, fun p r h1 h2 h3 => (ord p r h1 h2 h3).2, fun p h1 h2 => (ins p h1 h2).2⟩
  · have := (ins p h1 h2).1
    change q.a < (mkOf l.ps p).1 ∧ (mkOf l.ps p).1 ≤ q.b at this
    rw [hq.slab.1, hq.slab.2] at this
    exact ⟨this.1.le, this.2⟩
  · rcases (show p ≤ r from hpr).lt_or_eq with c | rfl
    · have := ord p r hp.1 c hr.2; exact ⟨this.1.le, this.2.le⟩
    · exact ⟨le_rfl, le_rfl⟩

theorem fl_lay (S : Sit b W I q s₀ now) {t : Term} {l : Lay} (h : Pivots I t l.ps) (D : ℕ) {x p : ℤ} (hx : t.l ≤ x) (h1 : 1 ≤ p) (h2 : p ≤ l.ps.size) : flAt W I l.ps D x p = l.one q t (listOf W I D) x (p - 1) := by
  unfold flAt Lay.one legFirst
  rw [mk_pt, pts_list S.hW, S.slope, S.site.slab.1, score_band (p := (I.a, x)) (r := l.pt (p - 1)) hx (h.inside p h1 h2).2]

theorem sl_lay (S : Sit b W I q s₀ now) {t : Term} {l : Lay} (h : Pivots I t l.ps) (D : ℕ) {p z : ℤ} (hz : z ≤ t.w) (h1 : 1 ≤ p) (h2 : p ≤ l.ps.size) : slAt W I l.ps D p z = l.two q t (listOf W I D) (p - 1) z := by
  unfold slAt Lay.two legSecond
  rw [mk_pt, pts_list S.hW, S.slope, S.site.slab.2, score_band (p := l.pt (p - 1)) (r := (I.b, z)) (h.inside p h1 h2).1.le hz]

/-! ### An ordinary term -/

theorem trans_lay (S : Sit b W I q s₀ now) (u D : ℕ) (x j : ℤ) :
    onF (fun x j => x ≤ j) (fun x j => trans (listOf W I D) q.a q.b x j - trans (listOf W I u) q.a q.b x j) x j = transAt W I D x j - transAt W I u x j := by
  unfold onF transAt transfer Curve.trans
  rw [pts_list S.hW, pts_list S.hW, S.site.slab.1, S.site.slab.2]
  by_cases c : x ≤ j
  · simp only [if_pos c]
  · simp only [if_neg c, sub_self]

theorem box_of {t : Term} (h : q.spot.Takes t) : Box4 q.n t.l t.h t.v t.w := by
  have t1 := h.low; have t2 : t.w ≤ q.n := h.top; have t3 := h.right; have t4 := h.left; have t5 := h.mark; have t6 := h.site
  exact ⟨⟨t6, by omega⟩, t5, by omega⟩

/-- **An event on an ordinary term.** -/
theorem ord_push (S : Sit b W I q s₀ now) (hK : Quick K V PL PS) (hM : MaskGood PM) (hR : RectGood PR) {o : Ordi σs} (ht : q.spot.Takes o.t) (hl : q.d ≤ o.t.l ∧ o.t.w ≤ q.e) {cur κ : ℕ} (hc : cur < now) {date : ℕ → ℕ}
    {ver : ℕ → OrdVer σs} (h : OrdIs V q o (listOf W I) (actOn W I) s₀ cur κ date ver) {v : Ev} (ho : I.own W cur (cur + 1) = [v]) (hs : o.t.Sees v.c.2) {g : Acc} {u k κ' N : ℕ}
    (hg : g.Is o.t.l o.t.h o.t.v o.t.w (transAt W I u) (transAt W I cur) k κ' N) (hN : cutUnit PS PM q.n * q.S ≤ N) (hκ : PR.unit (q.n + N) 0 ≤ κ') : let r := do
      let rs ← cutsT K q o v.ins v.c
      g.push o.t.l o.t.h o.t.v o.t.w rs
    r.val.Is o.t.l o.t.h o.t.v o.t.w (transAt W I u) (transAt W I (cur + 1)) (k + 1) κ' N ∧ r.cost ≤ N + (κ' + 1) * (N + 1) := by
  obtain ⟨c1, c2, c3, c4⟩ := cuts_spec hK hM S.given ht hl hc h (act_one ho) hs
  have e : ∀ x z, (full o.t.l o.t.h o.t.v o.t.w).Feas x z → rectSum (cutsT K q o v.ins v.c).val x z = transAt W I (cur + 1) x z - transAt W I cur x z := fun x z f => by
    have f' := feas_full.1 f
    rw [← trans_lay S]
    exact c4 x z ⟨⟨f'.1.1, f'.1.2⟩, f'.2.1, f'.2.2⟩
  have m := (trans_near (l := o.t.l) (w := o.t.w) (x₀ := o.t.l) (x₁ := o.t.h) (z₀ := o.t.v) (z₁ := o.t.w) S.hW S.slab (Nat.le_succ cur) (by rw [← S.site.labels.1]; exact hl.1) (by rw [← S.site.labels.2]; exact hl.2) le_rfl le_rfl).masks
  rw [seen_one ho, if_pos (show o.t.l < v.c.2 ∧ v.c.2 ≤ o.t.w from hs)] at m
  obtain ⟨p1, p2⟩ := push_is hR (box_of ht) hg c1 (c2.trans hN) hκ e m
  simp only [val_bind, cost_bind]
  exact ⟨p1, Nat.add_le_add (c3.trans hN) p2⟩

end RangeLIS.Short.Leaf
