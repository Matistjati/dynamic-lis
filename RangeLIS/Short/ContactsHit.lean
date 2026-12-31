import RangeLIS.Short.Contacts

/-!
# Short proof, §12.2: **lem:contacts (d)** and the whole lemma, `lem_contacts`

**Paper:** `lem:contacts`.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Pass

open RangeLIS.BelowHalf.Meet (Mat)

variable {G : Group} {t : Term} {l : Layer} {i z : ℤ}

/-- No offer of a layer is more than the value over the sites of the term. -/
theorem offer_le (ht : t.In G.h₀ G.h₁) (ok : l.Ok t G.T) (hz : t.End z) {x p : ℤ} (hx : t.Site x) (h1 : 1 ≤ p) (h2 : p ≤ l.W) :
    G.F i x + l.fl x p + l.sl p z ≤ mx t.X₀ t.X₁ fun x => G.F i x + G.T x z := by
  have := ok.offer x p z hx h1 h2 hz
  have := le_mx (fun x => G.F i x + G.T x z) hx.1 hx.2
  (try simp only at this); omega

theorem g_le_bar (ht : t.In G.h₀ G.h₁) (ok : l.Ok t G.T) (hz : t.End z) (hW : 1 ≤ l.W) : l.g t.X₀ t.X₁ G.F i z ≤ mx t.X₀ t.X₁ fun x => G.F i x + G.T x z := by
  refine mx_le hW fun p p1 p2 => ?_
  obtain ⟨y, hy⟩ := exists_lbest ht.x fun x => G.F i x + l.fl x p
  have e : l.w t.X₀ t.X₁ G.F i p = G.F i y + l.fl y p := hy.mx
  rw [e]; exact offer_le ht ok hz hy.1 p1 p2

/-- "By lem:steep (b) `g_i(z) ≤ F^f_i(z)`." -/
theorem g_le_val (ht : t.In G.h₀ G.h₁) (ok : l.Ok t G.T) (hz : t.End z) (hW : 1 ≤ l.W) : l.g t.X₀ t.X₁ G.F i z ≤ G.val i z :=
  (g_le_bar ht ok hz hW).trans (mx_mono _ ht.x₀ ht.x ht.x₁)

/-- lem:contacts (d) for the best site `x` of the term alone (this is the form that the vote uses). -/
theorem hit_term (ht : t.In G.h₀ G.h₁) (ok : l.Ok t G.T) (famF : Ord G.i₀ G.i₁ G.h₀ G.h₁ G.F) (hi : G.i₀ ≤ i ∧ i ≤ G.i₁) (hz : t.End z) {x : ℤ} (hx : LBest t.X₀ t.X₁ (fun x => G.F i x + G.T x z) x)
    {p : ℤ} (hp : l.First G.T x z p) :
    l.g t.X₀ t.X₁ G.F i z = mx t.X₀ t.X₁ (fun x => G.F i x + G.T x z) ∧ LBest 1 l.W (fun p => l.w t.X₀ t.X₁ G.F i p + l.sl p z) p ∧ LBest t.X₀ t.X₁ (fun x => G.F i x + l.fl x p) x := by
  have sx : t.Site x := hx.1
  have b := hp.1.1
  have W : 1 ≤ l.W := b.1.trans b.2
  have co := hp.1.2
  have ub := g_le_bar (i := i) ht ok hz W
  have hx' := hx.mx
  -- the first contact gives the value
  have w1 := le_mx (fun x => G.F i x + l.fl x p) sx.1 sx.2
  have g1 := le_mx (fun p => l.w t.X₀ t.X₁ G.F i p + l.sl p z) b.1 b.2
  have w0 : l.w t.X₀ t.X₁ G.F i p = mx t.X₀ t.X₁ fun x => G.F i x + l.fl x p := rfl
  have g0 : l.g t.X₀ t.X₁ G.F i z = mx 1 l.W fun p => l.w t.X₀ t.X₁ G.F i p + l.sl p z := rfl
  try simp only at w1 g1
  have key : l.g t.X₀ t.X₁ G.F i z = mx t.X₀ t.X₁ fun x => G.F i x + G.T x z := by omega
  obtain ⟨q, hq⟩ := exists_lbest W fun p => l.w t.X₀ t.X₁ G.F i p + l.sl p z
  have hq' := hq.mx
  have qp : q ≤ p := by
    by_contra k
    have := hq.2.1 p b.1 (by omega)
    (try simp only at this); omega
  obtain ⟨y, hy⟩ := exists_lbest ht.x fun x => G.F i x + l.fl x q
  obtain ⟨v, hv⟩ := exists_lbest ht.x fun x => G.F i x + l.fl x p
  have wy : l.w t.X₀ t.X₁ G.F i q = G.F i y + l.fl y q := hy.mx
  have wv : l.w t.X₀ t.X₁ G.F i p = G.F i v + l.fl v p := hv.mx
  have oy := ok.offer y q z hy.1 hq.1.1 hq.1.2 hz
  have ov := ok.offer v p z hv.1 b.1 b.2 hz
  have ly := hx.le hy.1.1 hy.1.2
  have lv := hx.le hv.1.1 hv.1.2
  try simp only at hq' hx' ly lv
  -- both least best sites are best sites of the term, so they are at least `x`
  have xy : x ≤ y := by
    by_contra k
    have := hx.2.1 y hy.1.1 (by omega)
    (try simp only at this); omega
  have yv : y ≤ v := lbest_mono (F := G.F) (σ := l.fl) (famF.mono le_rfl le_rfl ht.x₀ ht.x₁) ok.fst hi.1 le_rfl hi.2 hq.1.1 qp b.2 hy hv
  have vx : v ≤ x := by
    by_contra k
    have := hv.2.1 x sx.1 (by omega)
    (try simp only at this); omega
  have ex : y = x := by omega
  have ev : v = x := by omega
  subst ex
  have c : l.Contact G.T y z q := ⟨hq.1, by omega⟩
  have eq : q = p := le_antisymm qp (hp.2 q c)
  subst eq
  exact ⟨key, hq, hy⟩

/-- **lem:contacts (Edge contacts).**  "At the present date the following holds.
(a) For every term, the least best `x ∈ Ξ` of `F^{f-1}_i(x) + T_f(x,z)` lies in `[x_-, x_+]`.
(b) In a layer that is used, `p_- ≤ p_+`, and the least best pivot for `g_i(z)` lies in `[p_-, p_+]`.
(c) For each pivot `p ∈ [p_-, p_+]` the least best site for `w_i(p)` lies in `[x_-, x_+]`.
(d) If the site `x` of `(i,z)` is in `Ξ` and the layer hits `(x,z)`, then `g_i(z) = F^f_i(z)`, the least best pivot is the first contact of `(x,z)`, and the least best site for this pivot is `x`."

`lo`, `hi`: the solved neighbours, or none; `meets`: `Ξ ∩ [x_-,x_+] ≠ ∅`; "used": there are `p_-` and `p_+` with eq:edge-contacts. -/
theorem lem_contacts (hG : G.Ok) (ht : t.In G.h₀ G.h₁) (hi : G.i₀ ≤ i ∧ i ≤ G.i₁) (hz : t.End z) {lo up : Option (ℤ × ℤ × ℤ)} (hlo : G.Below lo i z) (hup : G.Above up i z)
    (meets : ∃ a, t.Site a ∧ Within lo up a) :
    (∀ y, LBest t.X₀ t.X₁ (fun x => G.F i x + G.T x z) y → Within lo up y) ∧
    ∀ l : Layer, l.Ok t G.T → 1 ≤ l.W →
      (∀ pm pp, EdgeLow l t G.T lo pm → EdgeHigh l t G.T up pp →
        pm ≤ pp ∧ (∀ p, LBest 1 l.W (fun p => l.w t.X₀ t.X₁ G.F i p + l.sl p z) p → pm ≤ p ∧ p ≤ pp) ∧
        ∀ p, pm ≤ p → p ≤ pp → ∀ y, LBest t.X₀ t.X₁ (fun x => G.F i x + l.fl x p) y → Within lo up y) ∧
      ∀ x, G.SiteOf i z x → t.Site x → l.Hits G.T x z →
        l.g t.X₀ t.X₁ G.F i z = G.val i z ∧ ∃ p, l.First G.T x z p ∧ LBest 1 l.W (fun p => l.w t.X₀ t.X₁ G.F i p + l.sl p z) p ∧ LBest t.X₀ t.X₁ (fun x => G.F i x + l.fl x p) x := by
  refine ⟨fun y => contacts_ordinary hG ht hi.1 hi.2 hz hlo hup meets, fun l ok W => ⟨fun pm pp hm hp => ?_, fun x hx sx h => ?_⟩⟩
  · obtain ⟨a1, a2, a3, a4, a5⟩ := contacts_le hG ok hz hlo hup W hm hp
    exact ⟨a1, fun p => contacts_pivot hG ht ok hi.1 hi.2 hz hlo hup meets hm hp,
      fun p p1 p2 y => contacts_site hG ht ok hi.1 hi.2 hz hlo hup meets hm hp (a2.trans p1) (p2.trans a3) p1 p2⟩
  · obtain ⟨p, hp⟩ := h.first
    have sub : LBest t.X₀ t.X₁ (fun x => G.F i x + G.T x z) x := LBest.sub hx ht.x₀ ht.x₁ sx.1 sx.2
    obtain ⟨b1, b2, b3⟩ := hit_term ht ok hG.famF hi hz sub hp
    refine ⟨b1.trans ?_, p, hp, b2, b3⟩
    unfold Group.val
    rw [sub.mx, LBest.mx hx]

end RangeLIS.Short.Pass
