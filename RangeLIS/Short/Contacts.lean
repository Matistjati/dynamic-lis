import RangeLIS.Short.ContactsDefs

/-!
# Short proof, §12.2: edge contacts, **`lem_contacts`** (lem:contacts) and the contact order (eq:contact-order)

**Paper:** `sec:contacts`.

A group: names `i₀ … i₁`, range `h₀ … h₁`, the family `F = F^{f-1}` and the scores `T = T_f`, both ordered with all pairs feasible.  A solved pair is `(j, y, s)`: name, end, site.  A neighbour may be missing: `none`.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Pass

open RangeLIS.BelowHalf.Meet (Mat)

/-- The names, the range and the two functions of one group at one date. -/
structure Group where
  (i₀ i₁ h₀ h₁ : ℤ)
  F : Mat
  T : Mat

namespace Group

/-- Both functions are ordered. -/
structure Ok (G : Group) : Prop where
  famF : Ord G.i₀ G.i₁ G.h₀ G.h₁ G.F
  ordT : Ord G.h₀ G.h₁ G.h₀ G.h₁ G.T

variable (G : Group)

/-- `x` is the site of `(i, z)`: "the least best `x`", where `x` runs through the whole range. -/
def SiteOf (i z x : ℤ) : Prop := LBest G.h₀ G.h₁ (fun x => G.F i x + G.T x z) x

/-- `F^f_i(z)` (eq:pass). -/
def val (i z : ℤ) : ℤ := mx G.h₀ G.h₁ fun x => G.F i x + G.T x z

/-- A solved pair of the group: name, end, site. -/
def Solved (q : ℤ × ℤ × ℤ) : Prop := (G.i₀ ≤ q.1 ∧ q.1 ≤ G.i₁) ∧ (G.h₀ ≤ q.2.1 ∧ q.2.1 ≤ G.h₁) ∧ G.SiteOf q.1 q.2.1 q.2.2

/-- `(i_-, z_-)` with its site is a solved pair below `(i, z)`, or it is missing. -/
def Below (lo : Option (ℤ × ℤ × ℤ)) (i z : ℤ) : Prop := ∀ q ∈ lo, G.Solved q ∧ q.1 ≤ i ∧ q.2.1 ≤ z
/-- `(i_+, z_+)` with its site is a solved pair above `(i, z)`, or it is missing. -/
def Above (hi : Option (ℤ × ℤ × ℤ)) (i z : ℤ) : Prop := ∀ q ∈ hi, G.Solved q ∧ i ≤ q.1 ∧ z ≤ q.2.1

end Group

/-- "`x ∈ [x_-, x_+]`"; "one or both of the solved pairs may be missing; then there is no condition on this side". -/
def Within (lo hi : Option (ℤ × ℤ × ℤ)) (x : ℤ) : Prop := (∀ q ∈ lo, q.2.2 ≤ x) ∧ ∀ q ∈ hi, x ≤ q.2.2

/-- eq:edge-contacts, lower side: "if `x_- ∈ Ξ`, let `p_-` be the first contact of `(x_-, max(z_-, c₀))`"; otherwise "the first pivot". -/
def EdgeLow (l : Layer) (t : Term) (T : Mat) (lo : Option (ℤ × ℤ × ℤ)) (p : ℤ) : Prop :=
  (∀ q ∈ lo, t.Site q.2.2 → l.First T q.2.2 (max q.2.1 t.C₀) p) ∧ ((∀ q ∈ lo, ¬t.Site q.2.2) → p = 1)

/-- eq:edge-contacts, upper side: "if `x_+ ∈ Ξ`, let `p_+` be the first contact of `(x_+, min(z_+, c₁))`"; otherwise "the last pivot". -/
def EdgeHigh (l : Layer) (t : Term) (T : Mat) (hi : Option (ℤ × ℤ × ℤ)) (p : ℤ) : Prop :=
  (∀ q ∈ hi, t.Site q.2.2 → l.First T q.2.2 (min q.2.1 t.C₁) p) ∧ ((∀ q ∈ hi, ¬t.Site q.2.2) → p = l.W)

/-- **eq:contact-order**: "first contacts do not decrease along an ordered list of pairs." -/
theorem contact_order {l : Layer} {t : Term} {T : Mat} (ok : l.Ok t T) {x x' z z' p p' : ℤ} (hx : t.Site x) (hx' : t.Site x') (xx : x ≤ x') (hz : t.End z) (hz' : t.End z') (zz : z ≤ z')
    (h : l.First T x z p) (h' : l.First T x' z' p') : p ≤ p' := by
  by_contra k
  have k := not_le.1 k
  have a := h.1.1; have a' := h'.1.1
  have e1 := ok.fst x x' p' p hx.1 xx hx'.2 a'.1 k.le a.2
  have e2 := ok.snd p' p z z' a'.1 k.le a.2 hz.1 zz hz'.2
  have e3 := h.lt ok hx hz a'.1 k
  have e4 := ok.offer x' p z' hx' a.1 a.2 hz'
  have e5 := h.1.2; have e6 := h'.1.2
  omega

section
variable {G : Group} {t : Term} {lo hi : Option (ℤ × ℤ × ℤ)} {i z : ℤ}

/-- "So `x ∈ [x_-, x_+]`." -/
theorem site_within (hG : G.Ok) (hi₀ : G.i₀ ≤ i) (hi₁ : i ≤ G.i₁) (hz : G.h₀ ≤ z ∧ z ≤ G.h₁) (hlo : G.Below lo i z) (hhi : G.Above hi i z) {x : ℤ} (hx : G.SiteOf i z x) : Within lo hi x :=
  ⟨fun q hq => by obtain ⟨⟨a, b, c⟩, d, e⟩ := hlo q hq; exact lbest_mono hG.famF hG.ordT a.1 d hi₁ b.1 e hz.2 c hx,
   fun q hq => by obtain ⟨⟨a, b, c⟩, d, e⟩ := hhi q hq; exact lbest_mono hG.famF hG.ordT hi₀ d a.2 hz.1 e b.2 hx c⟩

/-- Sites below `x_-` are worse than `x_-`, for all ends that are not smaller. -/
theorem worse_low (hG : G.Ok) (hi₁ : i ≤ G.i₁) (hlo : G.Below lo i z) {q : ℤ × ℤ × ℤ} (hq : q ∈ lo) {y v : ℤ} (hy : G.h₀ ≤ y) (hy' : y < q.2.2) (hv : q.2.1 ≤ v) (hv' : v ≤ G.h₁) :
    G.F i y + G.T y v < G.F i q.2.2 + G.T q.2.2 v := by
  obtain ⟨⟨a, b, c⟩, d, e⟩ := hlo q hq
  have e1 := c.2.1 y hy hy'
  have e2 := hG.famF q.1 i y q.2.2 a.1 d hi₁ hy hy'.le c.1.2
  have e3 := hG.ordT y q.2.2 q.2.1 v hy hy'.le c.1.2 b.1 hv hv'
  try simp only at e1
  omega

/-- Sites above `x_+` are not better than `x_+`, for all ends that are not larger. -/
theorem worse_high (hG : G.Ok) (hi₀ : G.i₀ ≤ i) (hhi : G.Above hi i z) {q : ℤ × ℤ × ℤ} (hq : q ∈ hi) {y v : ℤ} (hy : y ≤ G.h₁) (hy' : q.2.2 ≤ y) (hv : v ≤ q.2.1) (hv' : G.h₀ ≤ v) :
    G.F i y + G.T y v ≤ G.F i q.2.2 + G.T q.2.2 v := by
  obtain ⟨⟨a, b, c⟩, d, e⟩ := hhi q hq
  have e1 := c.2.2 y hy' hy
  have e2 := hG.famF i q.1 q.2.2 y hi₀ d a.2 c.1.1 hy' hy
  have e3 := hG.ordT q.2.2 y v q.2.1 c.1.1 hy' hy hv' hv b.2
  try simp only at e1
  omega

/-- **lem:contacts (a)**: "For every term, the least best `x ∈ Ξ` of `F^{f-1}_i(x) + T_f(x,z)` lies in `[x_-, x_+]`."  `meets`: "`Ξ ∩ [x_-, x_+] ≠ ∅`". -/
theorem contacts_ordinary (hG : G.Ok) (ht : t.In G.h₀ G.h₁) (hi₀ : G.i₀ ≤ i) (hi₁ : i ≤ G.i₁) (hz : t.End z) (hlo : G.Below lo i z) (hhi : G.Above hi i z)
    (meets : ∃ a, t.Site a ∧ Within lo hi a) {y : ℤ} (hy : LBest t.X₀ t.X₁ (fun x => G.F i x + G.T x z) y) : Within lo hi y := by
  obtain ⟨a, ha, a1, a2⟩ := meets
  have := ht.x₀; have := ht.x₁; have := ht.c₀; have := ht.c₁
  have := hz.1; have := hz.2; have := hy.1.1; have := hy.1.2; have := ha.1; have := ha.2
  refine ⟨fun q hq => ?_, fun q hq => ?_⟩
  · by_contra k
    have := a1 q hq
    have e1 := worse_low hG hi₁ hlo hq (y := y) (v := z) (by omega) (by omega) (hlo q hq).2.2 (by omega)
    have e2 := hy.le (y := q.2.2) (by omega) (by omega)
    (try simp only at e2); omega
  · by_contra k
    have := a2 q hq
    have e1 := worse_high hG hi₀ hhi hq (y := y) (v := z) (by omega) (by omega) (hhi q hq).2.2 (by omega)
    have e2 := hy.2.1 q.2.2 (by omega) (by omega)
    (try simp only at e2); omega

end

section
variable {G : Group} {t : Term} {l : Layer} {lo hi : Option (ℤ × ℤ × ℤ)} {i z pm pp : ℤ}

/-- **lem:contacts (c)**: "For each pivot `p ∈ [p_-, p_+]` the least best site for `w_i(p)` lies in `[x_-, x_+]`." -/
theorem contacts_site (hG : G.Ok) (ht : t.In G.h₀ G.h₁) (ok : l.Ok t G.T) (hi₀ : G.i₀ ≤ i) (hi₁ : i ≤ G.i₁) (hz : t.End z) (hlo : G.Below lo i z) (hhi : G.Above hi i z)
    (meets : ∃ a, t.Site a ∧ Within lo hi a) (hm : EdgeLow l t G.T lo pm) (hp : EdgeHigh l t G.T hi pp) {p : ℤ} (h1 : 1 ≤ p) (h2 : p ≤ l.W) (h3 : pm ≤ p) (h4 : p ≤ pp)
    {y : ℤ} (hy : LBest t.X₀ t.X₁ (fun x => G.F i x + l.fl x p) y) : Within lo hi y := by
  obtain ⟨a, ha, a1, a2⟩ := meets
  have := ht.x₀; have := ht.x₁; have := ht.c₀; have := ht.c₁
  have := hz.1; have := hz.2; have := hy.1.1; have := hy.1.2; have := ha.1; have := ha.2
  refine ⟨fun q hq => ?_, fun q hq => ?_⟩
  · by_contra k
    have := a1 q hq
    have := (hlo q hq).2.2
    have sx : t.Site q.2.2 := ⟨by omega, by omega⟩
    have fc := hm.1 q hq sx
    have b := fc.1.1
    have e1 := worse_low hG hi₁ hlo hq (y := y) (v := max q.2.1 t.C₀) (by omega) (by omega) (le_max_left _ _) (by omega)
    have e2 := ok.offer y pm (max q.2.1 t.C₀) hy.1 b.1 b.2 ⟨le_max_right _ _, by omega⟩
    have e3 := fc.1.2
    have e4 := ok.fst y q.2.2 pm p hy.1.1 (by omega) sx.2 b.1 h3 h2
    have e5 := hy.le sx.1 sx.2
    (try simp only at e5); omega
  · by_contra k
    have := a2 q hq
    have := (hhi q hq).2.2
    have sx : t.Site q.2.2 := ⟨by omega, by omega⟩
    have fc := hp.1 q hq sx
    have b := fc.1.1
    have e1 := worse_high hG hi₀ hhi hq (y := y) (v := min q.2.1 t.C₁) (by omega) (by omega) (min_le_left _ _) (by omega)
    have e2 := ok.offer y pp (min q.2.1 t.C₁) hy.1 b.1 b.2 ⟨by omega, min_le_right _ _⟩
    have e3 := fc.1.2
    have e4 := ok.fst q.2.2 y p pp sx.1 (by omega) hy.1.2 h1 h4 b.2
    have e5 := hy.2.1 q.2.2 sx.1 (by omega)
    (try simp only at e5); omega

/-- **lem:contacts (b), the order**: "In a layer that is used, `p_- ≤ p_+`". -/
theorem contacts_le (hG : G.Ok) (ok : l.Ok t G.T) (hz : t.End z) (hlo : G.Below lo i z) (hhi : G.Above hi i z) (hW : 1 ≤ l.W)
    (hm : EdgeLow l t G.T lo pm) (hp : EdgeHigh l t G.T hi pp) : pm ≤ pp ∧ 1 ≤ pm ∧ pp ≤ l.W ∧ 1 ≤ pp ∧ pm ≤ l.W := by
  have := hz.1; have := hz.2
  have A : (pm = 1) ∨ ∃ q ∈ lo, t.Site q.2.2 ∧ l.First G.T q.2.2 (max q.2.1 t.C₀) pm := by
    by_cases h : ∃ q ∈ lo, t.Site q.2.2
    · obtain ⟨q, h1, h2⟩ := h; exact Or.inr ⟨q, h1, h2, hm.1 q h1 h2⟩
    · push Not at h; exact Or.inl (hm.2 h)
  have B : (pp = l.W) ∨ ∃ q ∈ hi, t.Site q.2.2 ∧ l.First G.T q.2.2 (min q.2.1 t.C₁) pp := by
    by_cases h : ∃ q ∈ hi, t.Site q.2.2
    · obtain ⟨q, h1, h2⟩ := h; exact Or.inr ⟨q, h1, h2, hp.1 q h1 h2⟩
    · push Not at h; exact Or.inl (hp.2 h)
  rcases A with rfl | ⟨q, h1, h2, h3⟩ <;> rcases B with rfl | ⟨r, k1, k2, k3⟩
  · omega
  · have := k3.1.1; omega
  · have := h3.1.1; omega
  · have a := h3.1.1; have b := k3.1.1
    obtain ⟨⟨u1, u2, u3⟩, u4, u5⟩ := hlo q h1
    obtain ⟨⟨v1, v2, v3⟩, v4, v5⟩ := hhi r k1
    have xx := lbest_mono hG.famF hG.ordT u1.1 (u4.trans v4) v1.2 u2.1 (u5.trans v5) v2.2 u3 v3
    have := contact_order ok h2 k2 xx (z := max q.2.1 t.C₀) (z' := min r.2.1 t.C₁) ⟨le_max_right _ _, by omega⟩ ⟨by omega, min_le_right _ _⟩ (by omega) h3 k3
    omega

/-- **lem:contacts (b)**: "the least best pivot for `g_i(z)` lies in `[p_-, p_+]`." -/
theorem contacts_pivot (hG : G.Ok) (ht : t.In G.h₀ G.h₁) (ok : l.Ok t G.T) (hi₀ : G.i₀ ≤ i) (hi₁ : i ≤ G.i₁) (hz : t.End z) (hlo : G.Below lo i z) (hhi : G.Above hi i z)
    (meets : ∃ a, t.Site a ∧ Within lo hi a) (hm : EdgeLow l t G.T lo pm) (hp : EdgeHigh l t G.T hi pp)
    {p : ℤ} (b : LBest 1 l.W (fun p => l.w t.X₀ t.X₁ G.F i p + l.sl p z) p) : pm ≤ p ∧ p ≤ pp := by
  obtain ⟨a, ha, a1, a2⟩ := meets
  have := ht.x₀; have := ht.x₁; have := ht.c₀; have := ht.c₁
  have := hz.1; have := hz.2; have := ha.1; have := ha.2
  obtain ⟨y, hy⟩ := exists_lbest ht.x fun x => G.F i x + l.fl x p
  have wy : l.w t.X₀ t.X₁ G.F i p = G.F i y + l.fl y p := hy.mx
  have p1 := b.1.1; have p2 := b.1.2; have := hy.1.1; have := hy.1.2
  constructor
  · by_contra k
    by_cases h : ∃ q ∈ lo, t.Site q.2.2
    · obtain ⟨q, hq, sx⟩ := h
      have := (hlo q hq).2.2
      have fc := hm.1 q hq sx
      have c := fc.1.1
      have ev : t.End (max q.2.1 t.C₀) := ⟨le_max_right _ _, by omega⟩
      have e0 := ok.snd p pm (max q.2.1 t.C₀) z p1 (by omega) c.2 ev.1 (by omega) hz.2
      have e3 := fc.1.2
      have best := b.le (y := pm) c.1 c.2
      try simp only at best
      rcases le_or_gt q.2.2 y with j | j
      · have e1 := fc.lt ok sx ev p1 (by omega)
        have e2 := ok.fst q.2.2 y p pm sx.1 j hy.1.2 p1 (by omega) c.2
        have e4 := le_mx (fun x => G.F i x + l.fl x pm) hy.1.1 hy.1.2
        have e5 : l.w t.X₀ t.X₁ G.F i pm = mx t.X₀ t.X₁ fun x => G.F i x + l.fl x pm := rfl
        (try simp only at e4); omega
      · have e1 := worse_low hG hi₁ hlo hq (y := y) (v := max q.2.1 t.C₀) (by omega) j (le_max_left _ _) (by omega)
        have e2 := ok.offer y p (max q.2.1 t.C₀) hy.1 p1 p2 ev
        have e4 := le_mx (fun x => G.F i x + l.fl x pm) sx.1 sx.2
        have e5 : l.w t.X₀ t.X₁ G.F i pm = mx t.X₀ t.X₁ fun x => G.F i x + l.fl x pm := rfl
        (try simp only at e4); omega
    · push Not at h
      have := hm.2 h
      omega
  · by_contra k
    by_cases h : ∃ q ∈ hi, t.Site q.2.2
    · obtain ⟨q, hq, sx⟩ := h
      have := (hhi q hq).2.2
      have fc := hp.1 q hq sx
      have c := fc.1.1
      have ev : t.End (min q.2.1 t.C₁) := ⟨by omega, min_le_right _ _⟩
      have e0 := ok.snd pp p z (min q.2.1 t.C₁) c.1 (by omega) p2 hz.1 (by omega) ev.2
      have e3 := fc.1.2
      have best := b.2.1 pp c.1 (by omega)
      try simp only at best
      rcases le_or_gt y q.2.2 with j | j
      · have e1 := ok.offer q.2.2 p (min q.2.1 t.C₁) sx p1 p2 ev
        have e2 := ok.fst y q.2.2 pp p hy.1.1 j sx.2 c.1 (by omega) p2
        have e4 := le_mx (fun x => G.F i x + l.fl x pp) hy.1.1 hy.1.2
        have e5 : l.w t.X₀ t.X₁ G.F i pp = mx t.X₀ t.X₁ fun x => G.F i x + l.fl x pp := rfl
        (try simp only at e4); omega
      · have e1 := worse_high hG hi₀ hhi hq (y := y) (v := min q.2.1 t.C₁) (by omega) j.le (min_le_left _ _) (by omega)
        have e2 := ok.offer y p (min q.2.1 t.C₁) hy.1 p1 p2 ev
        have e4 := le_mx (fun x => G.F i x + l.fl x pp) sx.1 sx.2
        have e5 : l.w t.X₀ t.X₁ G.F i pp = mx t.X₀ t.X₁ fun x => G.F i x + l.fl x pp := rfl
        (try simp only at e4); omega
    · push Not at h
      have := hp.2 h
      omega

end

end RangeLIS.Short.Pass
