import RangeLIS.Short.VoteCount

/-!
# Short proof, §12.5: **lem:group-boxes**, the tests of a box, and that an accepted constant is right

**Paper:** `lem:group-boxes`.

`GroupStep`: the group at the save (`Go`) and now (`G`), its *marked* terms `τ`, and for each marked high term its layers `Γ` at both dates.
`Work`: a box with everything the algorithm has in its hands.  `Work.kind` is the outcome of the test "Place":
* `cut`: some marked term contains some but not all pairs of `W × [z₁,z₂]`; the box is refused;
* `low`: no marked term, or a marked ordinary one: `ansT` is the answer for `ΔT_f` on `W × [z₁,z₂]` (`0` if there is no marked term: `unmarked_zero`);
* `high t`: `W × [z₁,z₂]` lies in the marked high term `t`; `job γ` is the work of the layer `γ` if it has reported a contact at both corners.
`Work.out` is the result: a constant, or `none` = refused.  The vote accepts a number that **more than `m = ηQ`** layers return.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Pass

open RangeLIS.Curve
open RangeLIS.BelowHalf.Meet (Mat Rising)

/-- What the test "Place" says. -/
inductive Kind (τ : Type)
  | cut
  | low
  | high (t : τ)

/-- The group at two dates, its marked terms, and the layers of the high ones. -/
structure GroupStep (τ : Type) (Γ : τ → Type) where
  Go : Group
  G : Group
  P : τ → Placed
  lo : ∀ t, Γ t → Layer
  l : ∀ t, Γ t → Layer
  /-- the number of layers that may miss a pair, `ηQ` for the `Q` layers of the term -/
  m : τ → ℕ

/-- The assumptions on the group; `High t`: the term `t` is high. -/
structure GroupStep.Ok {τ : Type} {Γ : τ → Type} [∀ t, Fintype (Γ t)] (H : GroupStep τ Γ) (High : τ → Prop) : Prop where
  old : H.Go.Ok
  new : H.G.Ok
  same : H.Go.i₀ = H.G.i₀ ∧ H.Go.i₁ = H.G.i₁ ∧ H.Go.h₀ = H.G.h₀ ∧ H.Go.h₁ = H.G.h₁
  range : H.G.h₀ ≤ H.G.h₁
  term : ∀ t, High t → (H.P t).toTerm.In H.G.h₀ H.G.h₁
  layO : ∀ t γ, High t → (H.lo t γ).Ok (H.P t).toTerm H.Go.T
  layN : ∀ t γ, High t → (H.l t γ).Ok (H.P t).toTerm H.G.T
  piv : ∀ t γ, High t → (H.lo t γ).W = (H.l t γ).W
  denseO : ∀ t, High t → Dense (H.P t).toTerm H.Go.T (H.lo t) (H.m t)
  denseN : ∀ t, High t → Dense (H.P t).toTerm H.G.T (H.l t) (H.m t)

/-- One box: `x₁, x₂` the sites of its corners now, `o₁, o₂` at the save; `ξ₁` the constant of `ΔF^{f-1}` on `[i₁,i₂] × [x₁,x₂]`; `d₁, d₂` the change of `F^f` at the corners. -/
structure Work (τ : Type) (Γ : τ → Type) where
  B : Box
  (x₁ x₂ o₁ o₂ ξ₁ d₁ d₂ : ℤ)
  kind : Kind τ
  ansT : Option ℤ
  job : ∀ t, Γ t → Option Job

variable {τ : Type} {Γ : τ → Type}

/-- The rectangle `Ξ × Z`. -/
def Rect (t : Term) (x z : ℤ) : Prop := t.Site x ∧ t.End z

namespace Work

/-- The test for a box without a marked high term: lem:hull with `𝒳 = W`. -/
def item (w : Work τ Γ) : Item := ⟨w.B, w.x₁, w.x₂, w.o₁, w.o₂, some w.ξ₁, w.ansT, w.d₁, w.d₂⟩

/-- What the layer `γ` of the term `t` returns; `none` also if it has not reported at both corners. -/
def vote (w : Work τ Γ) (H : GroupStep τ Γ) (t : τ) (γ : Γ t) : Option ℤ := (w.job t γ).bind fun j => j.ret (H.P t).toTerm H.Go.F H.G.F (H.lo t γ) (H.l t γ) w.B w.x₁ w.x₂ w.ξ₁

open Classical in
/-- **The tests of lem:group-boxes.** -/
noncomputable def out [∀ t, Fintype (Γ t)] (w : Work τ Γ) (H : GroupStep τ Γ) : Option ℤ :=
  match w.kind with
  | .cut => none
  | .low => w.item.accept
  | .high t => if w.d₁ = w.d₂ ∧ ∃ ξ' : ℤ, H.m t < (Finset.univ.filter fun γ => w.vote H t γ = some ξ').card ∧ (w.d₁ = ξ' ∨ (H.P t).X₁ < w.o₁ ∨ w.o₂ < (H.P t).X₀) then some w.d₁ else none

/-- What the algorithm has in its hands is right. -/
structure Good (w : Work τ Γ) (H : GroupStep τ Γ) (High : τ → Prop) : Prop where
  ne : w.B.r₁ ≤ w.B.r₂ ∧ w.B.c₁ ≤ w.B.c₂
  names : H.G.i₀ ≤ w.B.r₁ ∧ w.B.r₂ ≤ H.G.i₁
  ends : H.G.h₀ ≤ w.B.c₁ ∧ w.B.c₂ ≤ H.G.h₁
  site₁ : H.G.SiteOf w.B.r₁ w.B.c₁ w.x₁
  site₂ : H.G.SiteOf w.B.r₂ w.B.c₂ w.x₂
  old₁ : H.Go.SiteOf w.B.r₁ w.B.c₁ w.o₁
  old₂ : H.Go.SiteOf w.B.r₂ w.B.c₂ w.o₂
  const : ∀ i x, (w.B.r₁ ≤ i ∧ i ≤ w.B.r₂) → (w.x₁ ≤ x ∧ x ≤ w.x₂) → H.G.F i x - H.Go.F i x = w.ξ₁
  fst : w.d₁ = H.G.val w.B.r₁ w.B.c₁ - H.Go.val w.B.r₁ w.B.c₁
  lst : w.d₂ = H.G.val w.B.r₂ w.B.c₂ - H.Go.val w.B.r₂ w.B.c₂
  cut : w.kind = .cut → ∃ t, Part (Rect (H.P t).toTerm) ⟨w.x₁, w.x₂, w.B.c₁, w.B.c₂⟩
  low : w.kind = .low → ∀ c ∈ w.ansT, ∀ x z, (w.x₁ ≤ x ∧ x ≤ w.x₂) → (w.B.c₁ ≤ z ∧ z ≤ w.B.c₂) → H.G.T x z - H.Go.T x z = c
  high : ∀ t, w.kind = .high t → High t ∧ (∀ x z, (⟨w.x₁, w.x₂, w.B.c₁, w.B.c₂⟩ : Box).Has x z → Rect (H.P t).toTerm x z) ∧ ∀ γ, ∀ j ∈ w.job t γ, j.Good (H.P t).toTerm H.Go.F H.G.T (H.lo t γ) (H.l t γ) w.B w.x₁ w.x₂

end Work

/-- "*No marked term.* Then `ΔT_f = 0` on `W × [z₁,z₂]`": where `T_f` has changed, the pair is in a marked term. -/
theorem unmarked_zero {H : GroupStep τ Γ} (marked : ∀ x z, H.G.T x z ≠ H.Go.T x z → ∃ t, Rect (H.P t).toTerm x z) {b : Box} (disj : ∀ t x z, b.Has x z → ¬Rect (H.P t).toTerm x z) : ∀ x z, b.Has x z → H.G.T x z - H.Go.T x z = 0 := fun x z h => by
  by_contra c
  obtain ⟨t, k⟩ := marked x z fun e => c (by rw [e]; exact sub_self _)
  exact disj t x z h k

variable {H : GroupStep τ Γ} {High : τ → Prop} {w : Work τ Γ}

/-- The box and the marked high term as a `Setup`. -/
theorem Work.Good.setup [∀ t, Fintype (Γ t)] (K : H.Ok High) (g : w.Good H High) {t : τ} (k : w.kind = .high t) : Setup H.Go H.G (H.P t).toTerm w.B w.x₁ w.x₂ w.ξ₁ := by
  obtain ⟨h1, h2, -⟩ := g.high t k
  have xx : w.x₁ ≤ w.x₂ := lbest_mono K.new.famF K.new.ordT g.names.1 g.ne.1 g.names.2 g.ends.1 g.ne.2 g.ends.2 g.site₁ g.site₂
  have c1 := h2 w.x₁ w.B.c₁ ⟨⟨le_rfl, xx⟩, le_rfl, g.ne.2⟩
  have c2 := h2 w.x₂ w.B.c₂ ⟨⟨xx, le_rfl⟩, g.ne.2, le_rfl⟩
  exact ⟨K.old, K.new, K.same, K.term t h1, g.ne, g.names, ⟨c1.2.1, c2.2.2⟩, g.site₁, g.site₂, ⟨c1.1, c2.1⟩, g.const⟩

/-- The item of a box is good. -/
theorem Work.Good.item [∀ t, Fintype (Γ t)] (K : H.Ok High) (g : w.Good H High) (k : w.kind = .low) :
    w.item.Good (axis H.G.i₀ H.G.i₁ H.G.h₀ H.G.h₁ H.G.h₀ H.G.h₁) H.Go.F H.Go.T H.Go.val H.G.F H.G.T H.G.val := by
  obtain ⟨O, W⟩ := group_hulls K.same K.old g.ne.2 g.ends g.site₁ g.site₂ g.old₁ g.old₂
  refine ⟨box_in g.ne g.names g.ends, O, W, fun c hc i s h => ?_, fun c hc s z h => g.low k c hc s z h.1 h.2, g.fst, g.lst⟩
  obtain rfl : w.ξ₁ = c := Option.some.inj hc
  exact g.const i s h.1 h.2

/-- What a layer returns is right. -/
theorem Work.Good.vote [∀ t, Fintype (Γ t)] (K : H.Ok High) (g : w.Good H High) {t : τ} (k : w.kind = .high t) (γ : Γ t) (c : ℤ) (h : w.vote H t γ = some c) :
    ∀ i z, w.B.Has i z → (H.l t γ).g (H.P t).X₀ (H.P t).X₁ H.G.F i z - (H.lo t γ).g (H.P t).X₀ (H.P t).X₁ H.Go.F i z = c := by
  obtain ⟨j, h1, h2⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨hi, -, J⟩ := g.high t k
  exact job_right (g.setup K k) (K.layO t γ hi) (K.layN t γ hi) (K.piv t γ hi) (J γ j h1) h2

/-- **lem:group-boxes (Boxes in one group), the constant is right**: "a constant that is the value of `ΔF^f` on the whole box." -/
theorem group_boxes_right [∀ t, Fintype (Γ t)] (K : H.Ok High) (g : w.Good H High) {c : ℤ} (h : w.out H = some c) : ∀ i z, w.B.Has i z → H.G.val i z - H.Go.val i z = c := by
  unfold Work.out at h
  cases k : w.kind with
  | cut => rw [k] at h; cases h
  | low =>
    rw [k] at h
    obtain ⟨P, P'⟩ := group_products K.old K.new K.same K.range
    exact accept_right P P' (g.item K k) h
  | high t =>
    rw [k] at h
    simp only at h
    split_ifs at h with q
    obtain ⟨e, ξ', more, or⟩ := q
    obtain rfl := Option.some.inj h
    have S := g.setup K k
    obtain ⟨hi, -, -⟩ := g.high t k
    refine high_right S g.old₁ g.old₂ (vote_box S (fun γ => K.layO t γ hi) (fun γ => K.layN t γ hi) (fun γ => K.piv t γ hi) (K.denseO t hi) (K.denseN t hi) more (fun γ hγ => ?_) fun γ hγ => ?_) g.fst.symm (e ▸ g.lst.symm) or
    · obtain ⟨j, h1, -⟩ := Option.bind_eq_some_iff.1 (show w.vote H t γ = some ξ' by simpa using hγ)
      have := ((g.high t k).2.2 γ j h1).rep₁.1.1; omega
    · exact g.vote K k γ ξ' (by simpa using hγ)

end RangeLIS.Short.Pass
