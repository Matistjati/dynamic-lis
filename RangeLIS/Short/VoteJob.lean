import RangeLIS.Short.HullCount
import RangeLIS.Short.VoteBox

/-!
# Short proof, §12.5: the work of one layer for one box, and one box in a marked high term

**Paper:** `lem:group-boxes`, "A marked high term".

`Job`: what a layer that has reported a contact at both corners has in its hands: the contacts `p₁, p₂`, the old hulls `u₁ … u₂` and `v₁ … v₂` of its two products, and the answers of the two helpers (`none`: flagged).  Its two tests are two `Item`s of HullCount.lean; `Job.ret` is what it returns.
* `job_right`: the returned number is the change of `g` on the whole box.
* `high_right`: a number that more than `m = ηQ` layers returned, with (a) or (b) of lem:hull for all sites of the term, gives the right constant.
* `high_passes`: if no layer was refused, and more than `3m` layers reported at both corners, then such a number exists, and (a) or (b) holds unless the old hull meets `Ξ` and is not contained in it.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Pass

open RangeLIS.Curve
open RangeLIS.BelowHalf.Meet (Mat Rising)

/-- One layer and one box. -/
structure Job where
  (p₁ p₂ u₁ u₂ v₁ v₂ : ℤ)
  (ansA ansC : Option ℤ)

/-- "We ask the helper for `Δfl` on `W × [p₁,p₂]` and apply lem:hull with the rows of `W`." -/
def Job.fstItem (j : Job) (t : Term) (Fo F : Mat) (lo l : Layer) (B : Box) (x₁ x₂ ξ₁ : ℤ) : Item :=
  ⟨⟨B.r₁, B.r₂, j.p₁, j.p₂⟩, x₁, x₂, j.u₁, j.u₂, some ξ₁, j.ansA, l.w t.X₀ t.X₁ F B.r₁ j.p₁ - lo.w t.X₀ t.X₁ Fo B.r₁ j.p₁, l.w t.X₀ t.X₁ F B.r₂ j.p₂ - lo.w t.X₀ t.X₁ Fo B.r₂ j.p₂⟩

/-- "So we ask the helper for `Δsl` on `[p₁,p₂] × [z₁,z₂]` and apply lem:hull once more." -/
def Job.sndItem (j : Job) (t : Term) (Fo F : Mat) (lo l : Layer) (B : Box) (x₁ x₂ ξ₁ : ℤ) : Item :=
  ⟨B, j.p₁, j.p₂, j.v₁, j.v₂, (j.fstItem t Fo F lo l B x₁ x₂ ξ₁).accept, j.ansC, l.g t.X₀ t.X₁ F B.r₁ B.c₁ - lo.g t.X₀ t.X₁ Fo B.r₁ B.c₁, l.g t.X₀ t.X₁ F B.r₂ B.c₂ - lo.g t.X₀ t.X₁ Fo B.r₂ B.c₂⟩

/-- What the layer returns. -/
def Job.ret (j : Job) (t : Term) (Fo F : Mat) (lo l : Layer) (B : Box) (x₁ x₂ ξ₁ : ℤ) : Option ℤ := (j.sndItem t Fo F lo l B x₁ x₂ ξ₁).accept

/-- The numbers of the job are right: reported contacts, old hulls, answers of the helpers. -/
structure Job.Good (j : Job) (t : Term) (Fo T : Mat) (lo l : Layer) (B : Box) (x₁ x₂ : ℤ) : Prop where
  rep₁ : l.First T x₁ B.c₁ j.p₁
  rep₂ : l.First T x₂ B.c₂ j.p₂
  old₁ : LBest t.X₀ t.X₁ (fun x => Fo B.r₁ x + lo.fl x j.p₁) j.u₁
  old₂ : LBest t.X₀ t.X₁ (fun x => Fo B.r₂ x + lo.fl x j.p₂) j.u₂
  old₃ : LBest 1 lo.W (fun p => lo.w t.X₀ t.X₁ Fo B.r₁ p + lo.sl p B.c₁) j.v₁
  old₄ : LBest 1 lo.W (fun p => lo.w t.X₀ t.X₁ Fo B.r₂ p + lo.sl p B.c₂) j.v₂
  helpA : ∀ c ∈ j.ansA, ∀ x p, (x₁ ≤ x ∧ x ≤ x₂) → (j.p₁ ≤ p ∧ p ≤ j.p₂) → l.fl x p - lo.fl x p = c
  helpC : ∀ c ∈ j.ansC, ∀ p z, (j.p₁ ≤ p ∧ p ≤ j.p₂) → (B.c₁ ≤ z ∧ z ≤ B.c₂) → l.sl p z - lo.sl p z = c

section
variable {Go G : Group} {t : Term} {B : Box} {lo l : Layer} {x₁ x₂ ξ₁ : ℤ} {j : Job} {a b : ℤ}

/-- The corners: "By (co:hit) `x₁` and `x₂` are the least best sites for `w_{i₁}(p₁)` and `w_{i₂}(p₂)`. … This interval of pivots is the hull of the given box for the second product." -/
theorem Job.Good.corners (S : Setup Go G t B x₁ x₂ ξ₁) (ok : l.Ok t G.T) (J : j.Good t Go.F G.T lo l B x₁ x₂) :
    j.p₁ ≤ j.p₂ ∧ (1 ≤ j.p₁ ∧ j.p₂ ≤ l.W) ∧ LBest t.X₀ t.X₁ (fun x => G.F B.r₁ x + l.fl x j.p₁) x₁ ∧ LBest t.X₀ t.X₁ (fun x => G.F B.r₂ x + l.fl x j.p₂) x₂ ∧
      LBest 1 l.W (fun p => l.w t.X₀ t.X₁ G.F B.r₁ p + l.sl p B.c₁) j.p₁ ∧ LBest 1 l.W (fun p => l.w t.X₀ t.X₁ G.F B.r₂ p + l.sl p B.c₂) j.p₂ := by
  have xx : x₁ ≤ x₂ := lbest_mono S.ok'.famF S.ok'.ordT S.names.1 S.ne.1 S.names.2 (S.term.c₀.trans S.ends.1) S.ne.2 (S.ends.2.trans S.term.c₁) S.site₁ S.site₂
  have e1 : t.End B.c₁ := ⟨S.ends.1, S.ne.2.trans S.ends.2⟩
  have e2 : t.End B.c₂ := ⟨S.ends.1.trans S.ne.2, S.ends.2⟩
  obtain ⟨-, a1, a2⟩ := hit_term (i := B.r₁) S.term ok S.ok'.famF ⟨S.names.1, S.ne.1.trans S.names.2⟩ e1 (S.site₁.sub S.term.x₀ S.term.x₁ S.inX.1.1 S.inX.1.2) J.rep₁
  obtain ⟨-, b1, b2⟩ := hit_term (i := B.r₂) S.term ok S.ok'.famF ⟨S.names.1.trans S.ne.1, S.names.2⟩ e2 (S.site₂.sub S.term.x₀ S.term.x₁ S.inX.2.1 S.inX.2.2) J.rep₂
  exact ⟨contact_order ok S.inX.1 S.inX.2 xx e1 e2 S.ne.2 J.rep₁ J.rep₂, ⟨J.rep₁.1.1.1, J.rep₂.1.1.2⟩, a2, b2, a1, b1⟩

/-- The first item is good, on the axes `a … b` of names that contain those of the box. -/
theorem Job.Good.fst (S : Setup Go G t B x₁ x₂ ξ₁) (ok : l.Ok t G.T) (J : j.Good t Go.F G.T lo l B x₁ x₂) (hab : a ≤ B.r₁ ∧ B.r₂ ≤ b) :
    (j.fstItem t Go.F G.F lo l B x₁ x₂ ξ₁).Good (axis a b t.X₀ t.X₁ 1 l.W) Go.F lo.fl (lo.w t.X₀ t.X₁ Go.F) G.F l.fl (l.w t.X₀ t.X₁ G.F) := by
  obtain ⟨pp, q, c1, c2, -, -⟩ := J.corners S ok
  have q1 : 1 ≤ j.p₁ ∧ j.p₁ ≤ l.W := ⟨q.1, pp.trans q.2⟩
  have q2 : 1 ≤ j.p₂ ∧ j.p₂ ≤ l.W := ⟨q.1.trans pp, q.2⟩
  refine ⟨box_in ⟨S.ne.1, pp⟩ hab q, hull_of (b' := ⟨B.r₁, B.r₂, j.p₁, j.p₂⟩) q1 q2 J.old₁ J.old₂, hull_of (b' := ⟨B.r₁, B.r₂, j.p₁, j.p₂⟩) q1 q2 c1 c2, fun c hc i s h => ?_, fun c hc s p h => J.helpA c hc s p h.1 h.2, rfl, rfl⟩
  obtain rfl : ξ₁ = c := Option.some.inj hc
  exact S.const i s h.1 h.2

/-- The products of a layer, as products of Hull.lean. -/
theorem layer_products (hx : t.X₀ ≤ t.X₁) {F T : Mat} (ok : l.Ok t T) (hW : 1 ≤ l.W) (hF : Ord a b t.X₀ t.X₁ F) :
    Product (axis a b t.X₀ t.X₁ 1 l.W) F l.fl (l.w t.X₀ t.X₁ F) ∧ Product (axis a b 1 l.W t.C₀ t.C₁) (l.w t.X₀ t.X₁ F) l.sl (l.g t.X₀ t.X₁ F) :=
  ⟨product_of hx hF ok.fst, product_of hW (mx_ord hx hF ok.fst) ok.snd⟩

/-- The legs at the save, with the same number of pivots. -/
theorem layer_products_old (hx : t.X₀ ≤ t.X₁) {F T : Mat} (ok : lo.Ok t T) (e : lo.W = l.W) (hW : 1 ≤ l.W) (hF : Ord a b t.X₀ t.X₁ F) :
    Product (axis a b t.X₀ t.X₁ 1 l.W) F lo.fl (lo.w t.X₀ t.X₁ F) ∧ Product (axis a b 1 l.W t.C₀ t.C₁) (lo.w t.X₀ t.X₁ F) lo.sl (lo.g t.X₀ t.X₁ F) := by
  have := layer_products hx ok (by omega) hF
  rwa [e] at this

/-- The second item is good. -/
theorem Job.Good.snd (S : Setup Go G t B x₁ x₂ ξ₁) (oko : lo.Ok t Go.T) (ok : l.Ok t G.T) (hW : lo.W = l.W) (J : j.Good t Go.F G.T lo l B x₁ x₂) (hab : a ≤ B.r₁ ∧ B.r₂ ≤ b)
    (hF : Ord a b t.X₀ t.X₁ Go.F) (hF' : Ord a b t.X₀ t.X₁ G.F) :
    (j.sndItem t Go.F G.F lo l B x₁ x₂ ξ₁).Good (axis a b 1 l.W t.C₀ t.C₁) (lo.w t.X₀ t.X₁ Go.F) lo.sl (lo.g t.X₀ t.X₁ Go.F) (l.w t.X₀ t.X₁ G.F) l.sl (l.g t.X₀ t.X₁ G.F) := by
  obtain ⟨pp, q, -, -, c1, c2⟩ := J.corners S ok
  have W1 : 1 ≤ l.W := q.1.trans (pp.trans q.2)
  have e1 : t.C₀ ≤ B.c₁ ∧ B.c₁ ≤ t.C₁ := ⟨S.ends.1, S.ne.2.trans S.ends.2⟩
  have e2 : t.C₀ ≤ B.c₂ ∧ B.c₂ ≤ t.C₁ := ⟨S.ends.1.trans S.ne.2, S.ends.2⟩
  have o3 := J.old₃; have o4 := J.old₄
  rw [hW] at o3 o4
  have old : Hull (axis a b 1 l.W t.C₀ t.C₁) (lo.w t.X₀ t.X₁ Go.F) lo.sl (lo.g t.X₀ t.X₁ Go.F) B j.v₁ j.v₂ := by
    have := hull_of (i₀ := a) (i₁ := b) (b' := B) e1 e2 o3 o4
    unfold Layer.g
    rwa [hW]
  exact ⟨box_in S.ne hab S.ends, old, hull_of (b' := B) e1 e2 c1 c2,
    fun c hc i p h => accept_right (layer_products_old S.term.x oko hW W1 hF).1 (layer_products S.term.x ok W1 hF').1 (J.fst S ok hab) hc i p h, fun c hc p z h => J.helpC c hc p z h.1 h.2, rfl, rfl⟩

/-- **What the layer returns is the change of `g` on the whole box.** -/
theorem job_right (S : Setup Go G t B x₁ x₂ ξ₁) (oko : lo.Ok t Go.T) (ok : l.Ok t G.T) (hW : lo.W = l.W) (J : j.Good t Go.F G.T lo l B x₁ x₂) {c : ℤ} (h : j.ret t Go.F G.F lo l B x₁ x₂ ξ₁ = some c) :
    ∀ i z, B.Has i z → l.g t.X₀ t.X₁ G.F i z - lo.g t.X₀ t.X₁ Go.F i z = c := by
  obtain ⟨pp, q, -⟩ := J.corners S ok
  have W1 : 1 ≤ l.W := q.1.trans (pp.trans q.2)
  exact accept_right (layer_products_old S.term.x oko hW W1 S.famOld).2 (layer_products S.term.x ok W1 S.famNew).2 (J.snd S oko ok hW S.names S.famOld S.famNew) h

end

end RangeLIS.Short.Pass
