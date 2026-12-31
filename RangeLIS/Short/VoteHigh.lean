import RangeLIS.Short.VoteJob

/-!
# Short proof, §12.5: one box in a marked high term

**Paper:** `lem:group-boxes`, "A marked high term" and "Counting".
-/

set_option autoImplicit false

namespace RangeLIS.Short.Pass

open RangeLIS.Curve
open RangeLIS.BelowHalf.Meet (Mat Rising)

variable {Go G : Group} {t : Term} {B : Box} {x₁ x₂ o₁ o₂ ξ₁ ξ ξ' : ℤ}

/-- `Go` with the names and the range of `G`. -/
theorem old_ok (h : Go.Ok) (e : Go.i₀ = G.i₀ ∧ Go.i₁ = G.i₁ ∧ Go.h₀ = G.h₀ ∧ Go.h₁ = G.h₁) : Ord G.i₀ G.i₁ G.h₀ G.h₁ Go.F ∧ Ord G.h₀ G.h₁ G.h₀ G.h₁ Go.T ∧ Go.val = fun i z => mx G.h₀ G.h₁ fun x => Go.F i x + Go.T x z := by
  obtain ⟨a, b, c, d⟩ := e
  have h1 := h.famF; have h2 := h.ordT
  rw [a, b, c, d] at h1; rw [c, d] at h2
  refine ⟨h1, h2, ?_⟩
  funext i z
  unfold Group.val
  rw [c, d]

/-- The two products `F^f = F^{f-1} T_f`. -/
theorem group_products (ho : Go.Ok) (h : G.Ok) (e : Go.i₀ = G.i₀ ∧ Go.i₁ = G.i₁ ∧ Go.h₀ = G.h₀ ∧ Go.h₁ = G.h₁) (hh : G.h₀ ≤ G.h₁) :
    Product (axis G.i₀ G.i₁ G.h₀ G.h₁ G.h₀ G.h₁) Go.F Go.T Go.val ∧ Product (axis G.i₀ G.i₁ G.h₀ G.h₁ G.h₀ G.h₁) G.F G.T G.val := by
  obtain ⟨h1, h2, h3⟩ := old_ok ho e
  exact ⟨h3 ▸ product_of hh h1 h2, product_of hh h.famF h.ordT⟩

/-- A site of the save, on the range of `G`. -/
theorem old_site (e : Go.i₀ = G.i₀ ∧ Go.i₁ = G.i₁ ∧ Go.h₀ = G.h₀ ∧ Go.h₁ = G.h₁) {i z o : ℤ} (h : Go.SiteOf i z o) : LBest G.h₀ G.h₁ (fun x => Go.F i x + Go.T x z) o := by
  unfold Group.SiteOf at h
  rwa [e.2.2.1, e.2.2.2] at h

/-- The hulls of the box in the group. -/
theorem group_hulls (e : Go.i₀ = G.i₀ ∧ Go.i₁ = G.i₁ ∧ Go.h₀ = G.h₀ ∧ Go.h₁ = G.h₁) (ho : Go.Ok) (hne : B.c₁ ≤ B.c₂) (hz : G.h₀ ≤ B.c₁ ∧ B.c₂ ≤ G.h₁) (s₁ : G.SiteOf B.r₁ B.c₁ x₁) (s₂ : G.SiteOf B.r₂ B.c₂ x₂)
    (q₁ : Go.SiteOf B.r₁ B.c₁ o₁) (q₂ : Go.SiteOf B.r₂ B.c₂ o₂) :
    Hull (axis G.i₀ G.i₁ G.h₀ G.h₁ G.h₀ G.h₁) Go.F Go.T Go.val B o₁ o₂ ∧ Hull (axis G.i₀ G.i₁ G.h₀ G.h₁ G.h₀ G.h₁) G.F G.T G.val B x₁ x₂ := by
  have e1 : G.h₀ ≤ B.c₁ ∧ B.c₁ ≤ G.h₁ := ⟨hz.1, hne.trans hz.2⟩
  have e2 : G.h₀ ≤ B.c₂ ∧ B.c₂ ≤ G.h₁ := ⟨hz.1.trans hne, hz.2⟩
  exact ⟨(old_ok ho e).2.2 ▸ hull_of e1 e2 (old_site e q₁) (old_site e q₂), hull_of e1 e2 s₁ s₂⟩

theorem mx_within (F σ : Mat) (B : Box) {l h : ℤ} (lh : l ≤ h) : Short.Within F σ B l h fun i z => mx l h fun s => F i s + σ s z := fun i z _ => by
  obtain ⟨s, hs⟩ := exists_lbest lh fun s => F i s + σ s z
  exact ⟨⟨s, hs.1, hs.mx.symm⟩, by rintro v ⟨y, hy, rfl⟩; exact le_mx (fun s => F i s + σ s z) hy.1 hy.2⟩

/-- **The last test.**  "Now `W ⊆ Ξ`, so lem:hull applies with this larger interval `Ξ` of rows and with `ξ'`. If (a) or (b) holds, `ΔF^f = ξ` on the box." -/
theorem high_right (S : Setup Go G t B x₁ x₂ ξ₁) (q₁ : Go.SiteOf B.r₁ B.c₁ o₁) (q₂ : Go.SiteOf B.r₂ B.c₂ o₂)
    (bar : ∀ i z, B.Has i z → (mx t.X₀ t.X₁ fun x => G.F i x + G.T x z) - (mx t.X₀ t.X₁ fun x => Go.F i x + Go.T x z) = ξ')
    (c₁ : G.val B.r₁ B.c₁ - Go.val B.r₁ B.c₁ = ξ) (c₂ : G.val B.r₂ B.c₂ - Go.val B.r₂ B.c₂ = ξ) (or : ξ = ξ' ∨ t.X₁ < o₁ ∨ o₂ < t.X₀) : ∀ i z, B.Has i z → G.val i z - Go.val i z = ξ := by
  have hz : G.h₀ ≤ B.c₁ ∧ B.c₂ ≤ G.h₁ := ⟨S.term.c₀.trans S.ends.1, S.ends.2.trans S.term.c₁⟩
  obtain ⟨P, P'⟩ := group_products S.ok S.ok' S.same (S.term.x₀.trans (S.term.x.trans S.term.x₁))
  obtain ⟨O, W⟩ := group_hulls S.same S.ok S.ne.2 hz S.site₁ S.site₂ q₁ q₂
  exact lem_hull P P' (box_in S.ne S.names hz) O W ⟨S.term.x₀, S.term.x₁⟩ ⟨S.inX.1.1, S.inX.2.2⟩ (mx_within Go.F Go.T B S.term.x) (mx_within G.F G.T B S.term.x) bar c₁ c₂ (or.imp_right fun q s s1 s2 => by omega)

/-- The best site of the whole range lies in the term: the maximum over the term is the value. -/
theorem bar_val {i z x : ℤ} (ht : t.In G.h₀ G.h₁) (h : LBest G.h₀ G.h₁ (fun x => G.F i x + G.T x z) x) (hx : t.Site x) : (mx t.X₀ t.X₁ fun x => G.F i x + G.T x z) = G.val i z :=
  (h.sub ht.x₀ ht.x₁ hx.1 hx.2).mx.trans h.mx.symm

/-- `o ∈ Ξ` at the first corner and `ΔF̄ = ξ'`: then `ΔF^f = ξ'` there. -/
theorem corner_bar (S : Setup Go G t B x₁ x₂ ξ₁) (q₁ : Go.SiteOf B.r₁ B.c₁ o₁) (ho : t.Site o₁)
    (bar : (mx t.X₀ t.X₁ fun x => G.F B.r₁ x + G.T x B.c₁) - (mx t.X₀ t.X₁ fun x => Go.F B.r₁ x + Go.T x B.c₁) = ξ') : G.val B.r₁ B.c₁ - Go.val B.r₁ B.c₁ = ξ' := by
  have hto : t.In Go.h₀ Go.h₁ := by obtain ⟨a, b, c, d⟩ := S.same; rw [c, d]; exact S.term
  rw [← bar, bar_val S.term S.site₁ S.inX.1, bar_val hto q₁ ho]

open Classical in
/-- **"Suppose that no layer that reported at both corners was refused in its own two tests. … So they have returned the same number, and it was accepted."**  `R`: the layers that reported at both corners, more than `3m` (`m = ηQ`; the text: at least `¾Q`).  All of them return something.  Then more than `m` return one number; and if the old hull lies in `Ξ`, (a) holds. -/
theorem high_passes {Γ : Type} [Fintype Γ] {lo l : Γ → Layer} {m : ℕ} (S : Setup Go G t B x₁ x₂ ξ₁) (oko : ∀ γ, (lo γ).Ok t Go.T) (ok : ∀ γ, (l γ).Ok t G.T)
    (dense : Dense t Go.T lo m) (dense' : Dense t G.T l m) (q₁ : Go.SiteOf B.r₁ B.c₁ o₁) (ret : Γ → Option ℤ) (right : ∀ γ c, ret γ = some c → ∀ i z, B.Has i z → (l γ).g t.X₀ t.X₁ G.F i z - (lo γ).g t.X₀ t.X₁ Go.F i z = c)
    {R : Finset Γ} (all : ∀ γ ∈ R, (ret γ).isSome) (more : 3 * m < R.card) :
    ∃ ξ' : ℤ, m < (Finset.univ.filter fun γ => ret γ = some ξ').card ∧ (t.Site o₁ → G.val B.r₁ B.c₁ - Go.val B.r₁ B.c₁ = ξ') := by
  set v := mx t.X₀ t.X₁ fun x => Go.F B.r₁ x + Go.T x B.c₁ with hv
  set v' := mx t.X₀ t.X₁ fun x => G.F B.r₁ x + G.T x B.c₁ with hv'
  have hB : B.Has B.r₁ B.c₁ := ⟨⟨le_rfl, S.ne.1⟩, le_rfl, S.ne.2⟩
  have hi : G.i₀ ≤ B.r₁ ∧ B.r₁ ≤ G.i₁ := ⟨S.names.1, S.ne.1.trans S.names.2⟩
  have hz : t.End B.c₁ := ⟨S.ends.1, S.ne.2.trans S.ends.2⟩
  obtain ⟨a, b, c, d⟩ := S.same
  have hio : Go.i₀ ≤ B.r₁ ∧ B.r₁ ≤ Go.i₁ := by rw [a, b]; exact hi
  have hto : t.In Go.h₀ Go.h₁ := by rw [c, d]; exact S.term
  obtain ⟨x, hx⟩ := exists_lbest S.term.x fun x => G.F B.r₁ x + G.T x B.c₁
  obtain ⟨y, hy⟩ := exists_lbest S.term.x fun x => Go.F B.r₁ x + Go.T x B.c₁
  have few : (Finset.univ.filter fun γ => (lo γ).g t.X₀ t.X₁ Go.F B.r₁ B.c₁ ≠ v).card ≤ m := (Finset.card_le_card fun γ hγ => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ ⊢
    exact layer_wrong hto S.ok (oko γ) hio hz hy hγ).trans (dense y _ hy.1 hz)
  have few' : (Finset.univ.filter fun γ => (l γ).g t.X₀ t.X₁ G.F B.r₁ B.c₁ ≠ v').card ≤ m := (Finset.card_le_card fun γ hγ => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ ⊢
    exact layer_wrong S.term S.ok' (ok γ) hi hz hx hγ).trans (dense' x _ hx.1 hz)
  have := vote_agree (ret := fun γ => (ret γ).getD 0) few few' (A := R) fun γ hγ => by
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (all γ hγ)
    simp only [hc, Option.getD_some]
    exact right γ c hc _ _ hB
  refine ⟨v' - v, lt_of_lt_of_le (b := (R.filter fun γ => (ret γ).getD 0 = v' - v).card) (by omega) (Finset.card_le_card fun γ hγ => ?_), fun ho => corner_bar S q₁ ho rfl⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ ⊢
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (all γ hγ.1)
  rw [hc] at hγ ⊢
  simpa using hγ.2

end RangeLIS.Short.Pass
