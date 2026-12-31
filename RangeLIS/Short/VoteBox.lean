import RangeLIS.Short.Hull
import RangeLIS.Short.VoteRule

/-!
# Short proof, §12.5: what a layer says about a box is right

**Paper:** `lem:group-boxes`, "A marked high term".

Two dates: `o` the save, `n` now.  A layer that has reported a contact at both corners, `p₁` and `p₂`, *returns* `ξ'` if both of its tests succeed (`Returns`).
* `returns_right`: then `Δg = ξ'` on the whole box.
* `layer_wrong`: a layer whose `g_i(z)` is not the maximum over the term does not hit the pair of the least best site and `z`.
* `vote_right`: if more than `m = ηQ` layers return the same number (the text: more than `2ηQ`), the maximum over the term has changed by this number on the whole box.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Pass

open RangeLIS.Curve
open RangeLIS.BelowHalf.Meet (Mat Rising)

/-- The axes of a product: names, rows, columns. -/
def axis (i₀ i₁ a b c d : ℤ) : Axis := ⟨i₀, i₁, a, b, c, d⟩

section Bridge
variable {i₀ i₁ a b c d : ℤ} {F σ : Mat}

/-- Ordered factors, and the maximum `mx`, as a `Product` of Hull.lean. -/
theorem product_of (hab : a ≤ b) (hF : Ord i₀ i₁ a b F) (hσ : Ord a b c d σ) : Product (axis i₀ i₁ a b c d) F σ fun i z => mx a b fun s => F i s + σ s z :=
  ⟨ord_iff.1 hF, ord_iff.1 hσ, fun i _ _ => ⟨fun s z f => le_mx (fun s => F i s + σ s z) (feas_full.1 f).1.1 (feas_full.1 f).1.2, fun z hz => by
    obtain ⟨s, h⟩ := exists_lbest hab fun s => F i s + σ s z
    exact ⟨s, feas_full.2 ⟨h.1, col_full.1 hz⟩, h.mx.symm⟩⟩⟩

/-- `LBest` is `First` of SteepProduct.lean. -/
theorem first_of {i z s : ℤ} (hz : c ≤ z ∧ z ≤ d) (h : LBest a b (fun s => F i s + σ s z) s) : First (axis i₀ i₁ a b c d) F σ (fun i z => mx a b fun s => F i s + σ s z) i z s := by
  have hs : Best (axis i₀ i₁ a b c d) F σ (fun i z => mx a b fun s => F i s + σ s z) i z s := best_iff.2 ⟨⟨h.1, hz⟩, h.mx.symm⟩
  refine ⟨hs, fun t ht => ?_⟩
  have ht : Best (axis i₀ i₁ a b c d) F σ (fun i z => mx a b fun s => F i s + σ s z) i z t := ht
  obtain ⟨⟨t1, -⟩, t2⟩ := best_iff.1 ht
  have t1 : a ≤ t := t1.1
  by_contra k
  have := h.2.1 t t1 (not_le.1 k)
  have := h.mx
  beta_reduce at *; omega

theorem hull_of {b' : Box} {w₁ w₂ : ℤ} (h1 : c ≤ b'.c₁ ∧ b'.c₁ ≤ d) (h2 : c ≤ b'.c₂ ∧ b'.c₂ ≤ d) (e₁ : LBest a b (fun s => F b'.r₁ s + σ s b'.c₁) w₁) (e₂ : LBest a b (fun s => F b'.r₂ s + σ s b'.c₂) w₂) :
    Hull (axis i₀ i₁ a b c d) F σ (fun i z => mx a b fun s => F i s + σ s z) b' w₁ w₂ := ⟨first_of h1 e₁, first_of h2 e₂⟩

/-- A box is in the product. -/
theorem box_in {b' : Box} (ne : b'.r₁ ≤ b'.r₂ ∧ b'.c₁ ≤ b'.c₂) (h1 : i₀ ≤ b'.r₁ ∧ b'.r₂ ≤ i₁) (h2 : c ≤ b'.c₁ ∧ b'.c₂ ≤ d) : b'.In (axis i₀ i₁ a b c d).both :=
  ⟨ne, fun p j h => feas_full.2 ⟨⟨h1.1.trans h.1.1, h.1.2.trans h1.2⟩, h2.1.trans h.2.1, h.2.2.trans h2.2⟩⟩

/-- **The hull test with `𝒳 = W`** in the words of this folder.  `Fo, σo` the save, `F, σ` now; `w₁ … w₂` the hull, `o₁ … o₂` the old hull; the helpers returned `ξ₁` and `ξ₂`. -/
theorem test_right {Fo σo : Mat} (hab : a ≤ b) (hFo : Ord i₀ i₁ a b Fo) (hσo : Ord a b c d σo) (hF : Ord i₀ i₁ a b F) (hσ : Ord a b c d σ) {B : Box} (ne : B.r₁ ≤ B.r₂ ∧ B.c₁ ≤ B.c₂) (h1 : i₀ ≤ B.r₁ ∧ B.r₂ ≤ i₁) (h2 : c ≤ B.c₁ ∧ B.c₂ ≤ d)
    {w₁ w₂ o₁ o₂ ξ₁ ξ₂ ξ : ℤ} (e₁ : LBest a b (fun s => F B.r₁ s + σ s B.c₁) w₁) (e₂ : LBest a b (fun s => F B.r₂ s + σ s B.c₂) w₂) (e₃ : LBest a b (fun s => Fo B.r₁ s + σo s B.c₁) o₁) (e₄ : LBest a b (fun s => Fo B.r₂ s + σo s B.c₂) o₂)
    (cF : ∀ i s, (onRows B w₁ w₂).Has i s → F i s - Fo i s = ξ₁) (cσ : ∀ s z, (rowsOn B w₁ w₂).Has s z → σ s z - σo s z = ξ₂)
    (c₁ : (mx a b fun s => F B.r₁ s + σ s B.c₁) - (mx a b fun s => Fo B.r₁ s + σo s B.c₁) = ξ) (c₂ : (mx a b fun s => F B.r₂ s + σ s B.c₂) - (mx a b fun s => Fo B.r₂ s + σo s B.c₂) = ξ)
    (or : ξ = ξ₁ + ξ₂ ∨ w₂ < o₁ ∨ o₂ < w₁) : ∀ i z, B.Has i z → (mx a b fun s => F i s + σ s z) - (mx a b fun s => Fo i s + σo s z) = ξ := by
  have q1 : c ≤ B.c₁ ∧ B.c₁ ≤ d := ⟨h2.1, ne.2.trans h2.2⟩
  have q2 : c ≤ B.c₂ ∧ B.c₂ ≤ d := ⟨h2.1.trans ne.2, h2.2⟩
  exact hull_test (product_of hab hFo hσo) (product_of hab hF hσ) (box_in ne h1 h2) (hull_of q1 q2 e₃ e₄) (hull_of q1 q2 e₁ e₂) cF cσ c₁ c₂ or

end Bridge

/-- **The layer returns `ξ'` for the box `B`** (names × ends).  `Fo`, `lo`: the family and the layer at the save; `F`, `l`, `T`: now.  `x₁`, `x₂` are the present sites of the corners.
"We look at the layers that have reported a contact at both corners, `p₁` and `p₂`. … We ask the helper for `Δfl` on `W × [p₁,p₂]` and apply lem:hull with the rows of `W`. … If this succeeds, `Δw` is a constant `ξ₃` on `[i₁,i₂] × [p₁,p₂]`. … So we ask the helper for `Δsl` on `[p₁,p₂] × [z₁,z₂]` and apply lem:hull once more. If this succeeds, too, the layer returns the constant value of `Δg` on the box."
`u₁ … u₂` is the old hull of the first product, `v₁ … v₂` that of the second. -/
structure Returns (t : Term) (Fo F T : Mat) (lo l : Layer) (B : Box) (x₁ x₂ ξ₁ ξ' p₁ p₂ u₁ u₂ v₁ v₂ α β ξ₃ : ℤ) : Prop where
  rep₁ : l.First T x₁ B.c₁ p₁
  rep₂ : l.First T x₂ B.c₂ p₂
  old₁ : LBest t.X₀ t.X₁ (fun x => Fo B.r₁ x + lo.fl x p₁) u₁
  old₂ : LBest t.X₀ t.X₁ (fun x => Fo B.r₂ x + lo.fl x p₂) u₂
  helpA : ∀ x p, (x₁ ≤ x ∧ x ≤ x₂) → (p₁ ≤ p ∧ p ≤ p₂) → l.fl x p - lo.fl x p = α
  w₁ : l.w t.X₀ t.X₁ F B.r₁ p₁ - lo.w t.X₀ t.X₁ Fo B.r₁ p₁ = ξ₃
  w₂ : l.w t.X₀ t.X₁ F B.r₂ p₂ - lo.w t.X₀ t.X₁ Fo B.r₂ p₂ = ξ₃
  hull₁ : ξ₃ = ξ₁ + α ∨ x₂ < u₁ ∨ u₂ < x₁
  old₃ : LBest 1 lo.W (fun p => lo.w t.X₀ t.X₁ Fo B.r₁ p + lo.sl p B.c₁) v₁
  old₄ : LBest 1 lo.W (fun p => lo.w t.X₀ t.X₁ Fo B.r₂ p + lo.sl p B.c₂) v₂
  helpC : ∀ p z, (p₁ ≤ p ∧ p ≤ p₂) → (B.c₁ ≤ z ∧ z ≤ B.c₂) → l.sl p z - lo.sl p z = β
  g₁ : l.g t.X₀ t.X₁ F B.r₁ B.c₁ - lo.g t.X₀ t.X₁ Fo B.r₁ B.c₁ = ξ'
  g₂ : l.g t.X₀ t.X₁ F B.r₂ B.c₂ - lo.g t.X₀ t.X₁ Fo B.r₂ B.c₂ = ξ'
  hull₂ : ξ' = ξ₃ + β ∨ p₂ < v₁ ∨ v₂ < p₁

/-- The group at the two dates, with a box whose corners are solved; `Asks`: the box is in the term (test "Place"). -/
structure Setup (Go G : Group) (t : Term) (B : Box) (x₁ x₂ ξ₁ : ℤ) : Prop where
  ok : Go.Ok
  ok' : G.Ok
  same : Go.i₀ = G.i₀ ∧ Go.i₁ = G.i₁ ∧ Go.h₀ = G.h₀ ∧ Go.h₁ = G.h₁
  term : t.In G.h₀ G.h₁
  ne : B.r₁ ≤ B.r₂ ∧ B.c₁ ≤ B.c₂
  names : G.i₀ ≤ B.r₁ ∧ B.r₂ ≤ G.i₁
  ends : t.C₀ ≤ B.c₁ ∧ B.c₂ ≤ t.C₁
  site₁ : G.SiteOf B.r₁ B.c₁ x₁
  site₂ : G.SiteOf B.r₂ B.c₂ x₂
  inX : t.Site x₁ ∧ t.Site x₂
  const : ∀ i x, (B.r₁ ≤ i ∧ i ≤ B.r₂) → (x₁ ≤ x ∧ x ≤ x₂) → G.F i x - Go.F i x = ξ₁

variable {Go G : Group} {t : Term} {B : Box} {lo l : Layer} {x₁ x₂ ξ₁ ξ' p₁ p₂ u₁ u₂ v₁ v₂ α β ξ₃ : ℤ}

theorem Setup.famOld (S : Setup Go G t B x₁ x₂ ξ₁) : Ord G.i₀ G.i₁ t.X₀ t.X₁ Go.F := by
  have h := S.ok.famF
  obtain ⟨a, b, c, d⟩ := S.same
  rw [a, b, c, d] at h
  exact h.mono le_rfl le_rfl S.term.x₀ S.term.x₁

theorem Setup.famNew (S : Setup Go G t B x₁ x₂ ξ₁) : Ord G.i₀ G.i₁ t.X₀ t.X₁ G.F := S.ok'.famF.mono le_rfl le_rfl S.term.x₀ S.term.x₁

/-- "If this succeeds, too, the layer returns the constant value of `Δg` on the box": it is right. -/
theorem returns_right (S : Setup Go G t B x₁ x₂ ξ₁) (oko : lo.Ok t Go.T) (ok : l.Ok t G.T) (hW : lo.W = l.W) (R : Returns t Go.F G.F G.T lo l B x₁ x₂ ξ₁ ξ' p₁ p₂ u₁ u₂ v₁ v₂ α β ξ₃) :
    ∀ i z, B.Has i z → l.g t.X₀ t.X₁ G.F i z - lo.g t.X₀ t.X₁ Go.F i z = ξ' := by
  have hx := S.term.x
  have xx : x₁ ≤ x₂ := lbest_mono S.ok'.famF S.ok'.ordT S.names.1 S.ne.1 S.names.2 (S.term.c₀.trans S.ends.1) S.ne.2 (S.ends.2.trans S.term.c₁) S.site₁ S.site₂
  have e1 : t.End B.c₁ := ⟨S.ends.1, S.ne.2.trans S.ends.2⟩
  have e2 : t.End B.c₂ := ⟨S.ends.1.trans S.ne.2, S.ends.2⟩
  have pp : p₁ ≤ p₂ := contact_order ok S.inX.1 S.inX.2 xx e1 e2 S.ne.2 R.rep₁ R.rep₂
  have q1 := R.rep₁.1.1; have q2 := R.rep₂.1.1
  have hWl : 1 ≤ l.W := q1.1.trans q1.2
  -- lem:contacts (d) at both corners: `W` is the hull for the first product, `p₁ … p₂` that for the second
  obtain ⟨-, a1, a2⟩ := hit_term (i := B.r₁) S.term ok S.ok'.famF ⟨S.names.1, S.ne.1.trans S.names.2⟩ e1 (S.site₁.sub S.term.x₀ S.term.x₁ S.inX.1.1 S.inX.1.2) R.rep₁
  obtain ⟨-, b1, b2⟩ := hit_term (i := B.r₂) S.term ok S.ok'.famF ⟨S.names.1.trans S.ne.1, S.names.2⟩ e2 (S.site₂.sub S.term.x₀ S.term.x₁ S.inX.2.1 S.inX.2.2) R.rep₂
  have fo := oko.fst; have so := oko.snd
  rw [hW] at fo so
  have first := test_right (B := ⟨B.r₁, B.r₂, p₁, p₂⟩) hx S.famOld fo S.famNew ok.fst ⟨S.ne.1, pp⟩ S.names ⟨q1.1, q2.2⟩ a2 b2 R.old₁ R.old₂ (fun i s h => S.const i s h.1 h.2) (fun s p h => R.helpA s p h.1 h.2) R.w₁ R.w₂ R.hull₁
  have o3 := R.old₃; have o4 := R.old₄
  rw [hW] at o3 o4
  have g1 := R.g₁; have g2 := R.g₂
  unfold Layer.g at g1 g2 ⊢
  rw [hW] at g1 g2 ⊢
  exact test_right (B := B) hWl (mx_ord hx S.famOld fo) so (mx_ord hx S.famNew ok.fst) ok.snd S.ne S.names S.ends a1 b1 o3 o4 (fun i p h => first i p h) (fun p z h => R.helpC p z h.1 h.2) g1 g2 R.hull₂

/-- "At least `(1-η)Q` layers hit the pair of the least best site of `F̄_i(z)` and `z`. Such a layer has `g_i(z) = F̄_i(z)`": a layer that is wrong at `(i,z)` misses this pair. -/
theorem layer_wrong {i z : ℤ} (ht : t.In G.h₀ G.h₁) (hG : G.Ok) (ok : l.Ok t G.T) (hi : G.i₀ ≤ i ∧ i ≤ G.i₁) (hz : t.End z) {x : ℤ} (hx : LBest t.X₀ t.X₁ (fun x => G.F i x + G.T x z) x)
    (ne : l.g t.X₀ t.X₁ G.F i z ≠ mx t.X₀ t.X₁ fun x => G.F i x + G.T x z) : ¬l.Hits G.T x z := fun h => by
  obtain ⟨p, hp⟩ := h.first
  exact ne (hit_term ht ok hG.famF hi hz hx hp).1

open Classical in
/-- "The term is dense": every pair is missed by at most `m = ηQ` of its layers. -/
def Dense {Γ : Type} [Fintype Γ] (t : Term) (T : Mat) (l : Γ → Layer) (m : ℕ) : Prop := ∀ x z, t.Site x → t.End z → (Finset.univ.filter fun γ => ¬(l γ).Hits T x z).card ≤ m

open Classical in
/-- **The vote is right**, for layers that are known to be right: more than `m = ηQ` layers with `Δg = ξ'` on the box. -/
theorem vote_box {Γ : Type} [Fintype Γ] {lo l : Γ → Layer} {m : ℕ} (S : Setup Go G t B x₁ x₂ ξ₁) (oko : ∀ γ, (lo γ).Ok t Go.T) (ok : ∀ γ, (l γ).Ok t G.T) (hW : ∀ γ, (lo γ).W = (l γ).W)
    (dense : Dense t Go.T lo m) (dense' : Dense t G.T l m) {A : Finset Γ} (more : m < A.card) (pos : ∀ γ ∈ A, 1 ≤ (l γ).W) (ret : ∀ γ ∈ A, ∀ i z, B.Has i z → (l γ).g t.X₀ t.X₁ G.F i z - (lo γ).g t.X₀ t.X₁ Go.F i z = ξ') :
    ∀ i z, B.Has i z → (mx t.X₀ t.X₁ fun x => G.F i x + G.T x z) - (mx t.X₀ t.X₁ fun x => Go.F i x + Go.T x z) = ξ' := by
  intro i z h
  have hi : G.i₀ ≤ i ∧ i ≤ G.i₁ := ⟨S.names.1.trans h.1.1, h.1.2.trans S.names.2⟩
  have hz : t.End z := ⟨S.ends.1.trans h.2.1, h.2.2.trans S.ends.2⟩
  obtain ⟨a, b, c, d⟩ := S.same
  have hio : Go.i₀ ≤ i ∧ i ≤ Go.i₁ := by rw [a, b]; exact hi
  have hto : t.In Go.h₀ Go.h₁ := by rw [c, d]; exact S.term
  obtain ⟨x, hx⟩ := exists_lbest S.term.x fun x => G.F i x + G.T x z
  obtain ⟨y, hy⟩ := exists_lbest S.term.x fun x => Go.F i x + Go.T x z
  -- a layer without pivots gives nothing
  refine vote_one (g := fun γ => if 1 ≤ (l γ).W then (lo γ).g t.X₀ t.X₁ Go.F i z else (mx t.X₀ t.X₁ fun x => Go.F i x + Go.T x z) - 1) (g' := fun γ => if 1 ≤ (l γ).W then (l γ).g t.X₀ t.X₁ G.F i z else (mx t.X₀ t.X₁ fun x => G.F i x + G.T x z) - 1)
    (fun γ => by beta_reduce; split_ifs with c; exacts [g_le_bar hto (oko γ) hz (by have := hW γ; omega), by omega]) (fun γ => by beta_reduce; split_ifs with c; exacts [g_le_bar S.term (ok γ) hz c, by omega])
    ((Finset.card_le_card fun γ hγ => ?_).trans (dense y z hy.1 hz)) ((Finset.card_le_card fun γ hγ => ?_).trans (dense' x z hx.1 hz)) (fun γ hγ => ?_) more
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ ⊢
    split_ifs at hγ with c
    · exact layer_wrong hto S.ok (oko γ) hio hz hy hγ
    · rintro ⟨p, hp⟩; have := hp.1; have := hW γ; omega
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ ⊢
    split_ifs at hγ with c
    · exact layer_wrong S.term S.ok' (ok γ) hi hz hx hγ
    · rintro ⟨p, hp⟩; have := hp.1; omega
  · beta_reduce; rw [if_pos (pos γ hγ), if_pos (pos γ hγ)]; exact ret γ hγ i z h

open Classical in
/-- **The vote is right.**  "If more than `2ηQ` layers return the same number `ξ'`, we accept it. We claim that then, on the whole box, the maximum `F̄_i(z) = max_{x ∈ Ξ} (F^{f-1}_i(x) + T_f(x,z))` has changed by `ξ'`."  Here more than `m = ηQ` layers are enough. -/
theorem vote_right {Γ : Type} [Fintype Γ] {lo l : Γ → Layer} {m : ℕ} (S : Setup Go G t B x₁ x₂ ξ₁) (oko : ∀ γ, (lo γ).Ok t Go.T) (ok : ∀ γ, (l γ).Ok t G.T) (hW : ∀ γ, (lo γ).W = (l γ).W)
    (dense : Dense t Go.T lo m) (dense' : Dense t G.T l m) {A : Finset Γ} (more : m < A.card)
    (ret : ∀ γ ∈ A, ∃ p₁ p₂ u₁ u₂ v₁ v₂ α β ξ₃, Returns t Go.F G.F G.T (lo γ) (l γ) B x₁ x₂ ξ₁ ξ' p₁ p₂ u₁ u₂ v₁ v₂ α β ξ₃) :
    ∀ i z, B.Has i z → (mx t.X₀ t.X₁ fun x => G.F i x + G.T x z) - (mx t.X₀ t.X₁ fun x => Go.F i x + Go.T x z) = ξ' :=
  vote_box S oko ok hW dense dense' more (fun γ hγ => by
    obtain ⟨_, _, _, _, _, _, _, _, _, R⟩ := ret γ hγ
    have := R.rep₁.1.1; omega) fun γ hγ => by
    obtain ⟨_, _, _, _, _, _, _, _, _, R⟩ := ret γ hγ
    exact returns_right S (oko γ) (ok γ) (hW γ) R

end RangeLIS.Short.Pass
