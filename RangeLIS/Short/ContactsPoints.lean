import RangeLIS.Short.ContactsLost

/-!
# Short proof, §12.4: **lem:group-points** without programs, `lem_group_points`

**Paper:** `lem:group-points`.

For a pair `(i,z)` with solved neighbours `lo`, `up` the algorithm looks only at the sites `cutLow … cutHigh` = `Ξ ∩ [x_-,x_+]` of a term, and in a layer only at the pivots `p_- … p_+`.  What it finds is a value and a site for each ordinary term (`TermAns`), and a value, a site and a pivot for each layer that is used (`LayerAns`).
* `lem_group_points`: no value is larger than `F^f_i(z)`; a site with this value is at least `x`; the term that contains `(x,z)` gives the value and `x`, if it is ordinary, and so does every used layer that hits, if it is high; and a layer with this value and this site has found the first contact.
* `column_contact`: how a missing contact is recognised at a column.
* `rows_ordered`, `pivots_ordered`: the intervals of different pairs form ordered lists.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Pass

open RangeLIS.BelowHalf.Meet (Mat)

/-- The first and the last site of `Ξ ∩ [x_-,x_+]`. -/
def cutLow (t : Term) (lo : Option (ℤ × ℤ × ℤ)) : ℤ := lo.elim t.X₀ fun q => max t.X₀ q.2.2
def cutHigh (t : Term) (up : Option (ℤ × ℤ × ℤ)) : ℤ := up.elim t.X₁ fun q => min t.X₁ q.2.2

theorem cut_iff {t : Term} {lo up : Option (ℤ × ℤ × ℤ)} {y : ℤ} : (cutLow t lo ≤ y ∧ y ≤ cutHigh t up) ↔ t.Site y ∧ Within lo up y := by
  unfold cutLow cutHigh Within Term.Site
  rcases lo with _ | q <;> rcases up with _ | r <;> simp <;> omega

/-- A least best row of all sites that lies in `[x_-,x_+]` is the least best row of the cut interval, and conversely. -/
theorem lbest_cut {t : Term} {lo up : Option (ℤ × ℤ × ℤ)} {f : ℤ → ℤ} (hX : t.X₀ ≤ t.X₁) (h : ∀ y, LBest t.X₀ t.X₁ f y → Within lo up y) {y : ℤ} : LBest (cutLow t lo) (cutHigh t up) f y ↔ LBest t.X₀ t.X₁ f y := by
  obtain ⟨s, hs⟩ := exists_lbest hX f
  have c := cut_iff.2 ⟨hs.1, h s hs⟩
  have b1 : t.X₀ ≤ cutLow t lo := (cut_iff.1 ⟨le_rfl, c.1.trans c.2⟩).1.1
  have b2 : cutHigh t up ≤ t.X₁ := (cut_iff.1 ⟨c.1.trans c.2, le_rfl⟩).1.2
  have hs' : LBest (cutLow t lo) (cutHigh t up) f s := hs.sub b1 b2 c.1 c.2
  exact ⟨fun k => k.unique hs' ▸ hs, fun k => k.unique hs ▸ hs'⟩

/-- An ordinary term gives the value `v` and the site `y`. -/
def TermAns (G : Group) (t : Term) (lo up : Option (ℤ × ℤ × ℤ)) (i z v y : ℤ) : Prop := LBest (cutLow t lo) (cutHigh t up) (fun x => G.F i x + G.T x z) y ∧ v = G.F i y + G.T y z

/-- A layer gives the value `v`, the site `y` and the pivot `p`: `w_i` is computed for the pivots `p_- … p_+` from the sites of the cut interval; then the least best pivot, and "once more with the first product it gives the least best site for this pivot". -/
def LayerAns (G : Group) (t : Term) (l : Layer) (lo up : Option (ℤ × ℤ × ℤ)) (pm pp i z v y p : ℤ) : Prop :=
  LBest pm pp (fun p => l.w (cutLow t lo) (cutHigh t up) G.F i p + l.sl p z) p ∧ LBest (cutLow t lo) (cutHigh t up) (fun x => G.F i x + l.fl x p) y ∧ v = G.F i y + l.fl y p + l.sl p z

variable {G : Group} {t : Term} {l : Layer} {lo up : Option (ℤ × ℤ × ℤ)} {i z x pm pp v y p : ℤ}

/-- What a used layer finds is `g_i(z)`, its least best pivot, and the least best site for it. -/
theorem layerAns_full (hG : G.Ok) (ht : t.In G.h₀ G.h₁) (ok : l.Ok t G.T) (hW : 1 ≤ l.W) (hi : G.i₀ ≤ i ∧ i ≤ G.i₁) (hz : t.End z) (hlo : G.Below lo i z) (hup : G.Above up i z) (meets : ∃ a, t.Site a ∧ Within lo up a)
    (hm : EdgeLow l t G.T lo pm) (hp : EdgeHigh l t G.T up pp) (h : LayerAns G t l lo up pm pp i z v y p) :
    LBest 1 l.W (fun p => l.w t.X₀ t.X₁ G.F i p + l.sl p z) p ∧ LBest t.X₀ t.X₁ (fun x => G.F i x + l.fl x p) y ∧ v = l.g t.X₀ t.X₁ G.F i z := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨le, a2, a3, -, -⟩ := contacts_le hG ok hz hlo hup hW hm hp
  have sites : ∀ q, pm ≤ q → q ≤ pp → ∀ y, LBest t.X₀ t.X₁ (fun x => G.F i x + l.fl x q) y → Within lo up y := fun q q1 q2 y => contacts_site hG ht ok hi.1 hi.2 hz hlo hup meets hm hp (a2.trans q1) (q2.trans a3) q1 q2
  -- the weights are right on `p_- … p_+`
  have wq : ∀ q, pm ≤ q → q ≤ pp → l.w (cutLow t lo) (cutHigh t up) G.F i q = l.w t.X₀ t.X₁ G.F i q := fun q q1 q2 => by
    obtain ⟨s, hs⟩ := exists_lbest ht.x fun x => G.F i x + l.fl x q
    exact ((lbest_cut ht.x (sites q q1 q2)).2 hs).mx.trans hs.mx.symm
  obtain ⟨r, hr⟩ := exists_lbest hW fun p => l.w t.X₀ t.X₁ G.F i p + l.sl p z
  have br := contacts_pivot hG ht ok hi.1 hi.2 hz hlo hup meets hm hp hr
  have hr' : LBest pm pp (fun p => l.w (cutLow t lo) (cutHigh t up) G.F i p + l.sl p z) r := by
    have k := hr.sub a2 a3 br.1 br.2
    refine ⟨k.1, fun q q1 q2 => ?_, fun q q1 q2 => ?_⟩ <;> beta_reduce
    · rw [wq q q1 (q2.le.trans br.2), wq r br.1 br.2]; exact k.2.1 q q1 q2
    · rw [wq q (br.1.trans q1) q2, wq r br.1 br.2]; exact k.2.2 q q1 q2
  obtain rfl := h1.unique hr'
  have hy := (lbest_cut ht.x (sites p br.1 br.2)).1 h2
  refine ⟨hr, hy, ?_⟩
  have e1 : l.w t.X₀ t.X₁ G.F i p = G.F i y + l.fl y p := hy.mx
  have e2 : l.g t.X₀ t.X₁ G.F i z = l.w t.X₀ t.X₁ G.F i p + l.sl p z := hr.mx
  omega

/-- **lem:group-points (Points in one group), the result**: "Then the present values `F^f_i(z)`, the sites and the reports of all pairs are found".
"No value is larger than `F^f_i(z)`. The site `x` of the pair is in `[x_-,x_+]`, and `(x,z)` is in exactly one term, which is used. If it is ordinary, it gives the value and `x`. If it is high, then most layers are used and hit `(x,z)`, and they give the value, `x` and the first contact. So the largest value is right, and the least site with this value is `x`. The layers whose value and site are these report their pivot. It is a contact of `(x,z)`, and the first one." -/
theorem lem_group_points (hG : G.Ok) (ht : t.In G.h₀ G.h₁) (hi : G.i₀ ≤ i ∧ i ≤ G.i₁) (hz : t.End z) (hlo : G.Below lo i z) (hup : G.Above up i z) (hx : G.SiteOf i z x) :
    Within lo up x ∧
    -- the term as an ordinary one
    ((∃ a, t.Site a ∧ Within lo up a) → ∀ v y, TermAns G t lo up i z v y → v ≤ G.val i z ∧ (v = G.val i z → x ≤ y) ∧ (t.Site x → v = G.val i z ∧ y = x)) ∧
    -- a layer that is used
    ((∃ a, t.Site a ∧ Within lo up a) → ∀ l : Layer, l.Ok t G.T → 1 ≤ l.W → ∀ pm pp, EdgeLow l t G.T lo pm → EdgeHigh l t G.T up pp →
      (∃ v y p, LayerAns G t l lo up pm pp i z v y p) ∧
      ∀ v y p, LayerAns G t l lo up pm pp i z v y p → v ≤ G.val i z ∧ (v = G.val i z → x ≤ y) ∧ (v = G.val i z ∧ y = x ↔ t.Site x ∧ l.Hits G.T x z) ∧ (v = G.val i z ∧ y = x → l.First G.T x z p)) := by
  have hzr : G.h₀ ≤ z ∧ z ≤ G.h₁ := ⟨ht.c₀.trans hz.1, hz.2.trans ht.c₁⟩
  have inn := site_within hG hi.1 hi.2 hzr hlo hup hx
  have hv : G.val i z = G.F i x + G.T x z := hx.mx
  -- a site with the value is a best site
  have least : ∀ y, t.Site y → G.F i y + G.T y z = G.val i z → x ≤ y := fun y hy e => by
    by_contra k
    have := hx.2.1 y (ht.x₀.trans hy.1) (not_le.1 k)
    beta_reduce at this; omega
  refine ⟨inn, fun meets v y h => ?_, fun meets l ok hW pm pp hm hp => ⟨?_, fun v y p h => ?_⟩⟩
  · have hy := (lbest_cut ht.x fun y => contacts_ordinary hG ht hi.1 hi.2 hz hlo hup meets).1 h.1
    have up' := hx.le (ht.x₀.trans hy.1.1) (hy.1.2.trans ht.x₁)
    beta_reduce at up'
    refine ⟨by rw [h.2, hv]; exact up', fun e => least y hy.1 (h.2.symm.trans e), fun sx => ?_⟩
    obtain rfl := hy.unique (hx.sub ht.x₀ ht.x₁ sx.1 sx.2)
    exact ⟨h.2.trans hv.symm, rfl⟩
  · obtain ⟨le, -⟩ := contacts_le hG ok hz hlo hup hW hm hp
    obtain ⟨p, h1⟩ := exists_lbest le fun p => l.w (cutLow t lo) (cutHigh t up) G.F i p + l.sl p z
    obtain ⟨a, ha⟩ := meets
    have c := cut_iff.2 ha
    obtain ⟨y, h2⟩ := exists_lbest (c.1.trans c.2) fun x => G.F i x + l.fl x p
    exact ⟨_, y, p, h1, h2, rfl⟩
  · obtain ⟨h1, h2, h3⟩ := layerAns_full hG ht ok hW hi hz hlo hup meets hm hp h
    have of := ok.offer y p z h2.1 h1.1.1 h1.1.2 hz
    have up' := hx.le (ht.x₀.trans h2.1.1) (h2.1.2.trans ht.x₁)
    have e3 := h.2.2
    beta_reduce at up'
    have found : v = G.val i z ∧ y = x → t.Site x ∧ l.Contact G.T x z p := fun ⟨e, e'⟩ => by
      subst e'
      exact ⟨h2.1, h1.1, by omega⟩
    have hit : t.Site x → ∀ q, l.First G.T x z q → v = G.val i z ∧ y = x ∧ p = q := fun sx q hq => by
      obtain ⟨b1, b2, b3⟩ := hit_term ht ok hG.famF hi hz (hx.sub ht.x₀ ht.x₁ sx.1 sx.2) hq
      obtain rfl := h1.unique b2
      refine ⟨h3.trans (b1.trans ?_), h2.unique b3, rfl⟩
      exact ((hx.sub ht.x₀ ht.x₁ sx.1 sx.2).mx).trans hv.symm
    refine ⟨by omega, fun e => least y h2.1 (by omega), ⟨fun h => ⟨(found h).1, p, (found h).2⟩, fun ⟨sx, hh⟩ => ?_⟩, fun h => ?_⟩
    · obtain ⟨q, hq⟩ := hh.first
      exact ⟨(hit sx q hq).1, (hit sx q hq).2.1⟩
    · obtain ⟨sx, c⟩ := found h
      obtain ⟨q, hq⟩ := Layer.Hits.first ⟨p, c⟩
      rw [(hit sx q hq).2.2]; exact hq

/-- "A pivot is a contact if its offer is the largest one over all layers, because some layer hits the pair." -/
theorem column_contact {Γ : Type} {ls : Γ → Layer} {T : Mat} {x z : ℤ} (hx : t.Site x) (hz : t.End z) (ok : ∀ γ, (ls γ).Ok t T) {γ₀ : Γ} (h : (ls γ₀).Hits T x z) (γ : Γ) (p : ℤ) (hp : 1 ≤ p ∧ p ≤ (ls γ).W) :
    (ls γ).Contact T x z p ↔ ∀ γ' q, 1 ≤ q → q ≤ (ls γ').W → (ls γ').fl x q + (ls γ').sl q z ≤ (ls γ).fl x p + (ls γ).sl p z := by
  constructor
  · intro c γ' q q1 q2
    rw [c.2]; exact (ok γ').offer x q z hx q1 q2 hz
  · intro a
    obtain ⟨q, hq⟩ := h
    have := a γ₀ q hq.1.1 hq.1.2
    have := (ok γ).offer x p z hx hp.1 hp.2 hz
    exact ⟨hp, by have := hq.2; omega⟩

/-! ### Ordered lists -/

/-- "Between two pairs of the list there is a solved one that is the upper neighbour of the first and the lower neighbour of the second, or two such in order." -/
def Between (G : Group) (q r : ℤ × ℤ × ℤ) : Prop := G.Solved q ∧ G.Solved r ∧ q.1 ≤ r.1 ∧ q.2.1 ≤ r.2.1

/-- "The intervals `[x_-,x_+]` of different pairs form an ordered list", also cut with `Ξ`. -/
theorem rows_ordered (hG : G.Ok) {q r : ℤ × ℤ × ℤ} (h : Between G q r) : q.2.2 ≤ r.2.2 ∧ ((∃ a, t.Site a ∧ a ≤ q.2.2) → (∃ a, t.Site a ∧ r.2.2 ≤ a) → cutHigh t (some q) ≤ cutLow t (some r) ∧ t.Site q.2.2 ∧ t.Site r.2.2) := by
  have le := lbest_mono hG.famF hG.ordT h.1.1.1 h.2.2.1 h.2.1.1.2 h.1.2.1.1 h.2.2.2 h.2.1.2.1.2 h.1.2.2 h.2.1.2.2
  refine ⟨le, fun ⟨a, a1, a2⟩ ⟨b, b1, b2⟩ => ?_⟩
  have := a1.1; have := b1.2
  unfold cutHigh cutLow Term.Site
  simp only [Option.elim_some]
  omega

/-- "By eq:contact-order the intervals `[p_-,p_+]` of different pairs form an ordered list": `z ≤ z'` the ends of two pairs that use the term, `q` the upper neighbour of the first and `r` the lower neighbour of the second. -/
theorem pivots_ordered (hG : G.Ok) (ok : l.Ok t G.T) {q r : ℤ × ℤ × ℤ} (h : Between G q r) {z z' : ℤ} (hz : t.End z) (hz' : t.End z') (h1 : z ≤ q.2.1) (h2 : r.2.1 ≤ z') (m1 : ∃ a, t.Site a ∧ a ≤ q.2.2) (m2 : ∃ a, t.Site a ∧ r.2.2 ≤ a) {pp pm : ℤ}
    (hp : EdgeHigh l t G.T (some q) pp) (hm : EdgeLow l t G.T (some r) pm) : pp ≤ pm := by
  obtain ⟨le, s⟩ := rows_ordered (t := t) hG h
  obtain ⟨-, s1, s2⟩ := s m1 m2
  have := hz.1; have := hz.2; have := hz'.1; have := hz'.2; have := h.2.2.2
  exact contact_order ok s1 s2 le (z := min q.2.1 t.C₁) (z' := max r.2.1 t.C₀) ⟨by omega, min_le_right _ _⟩ ⟨le_max_right _ _, by omega⟩ (by omega) (hp.1 q rfl s1) (hm.1 r rfl s2)

end RangeLIS.Short.Pass
