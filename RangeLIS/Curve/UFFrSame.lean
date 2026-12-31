import RangeLIS.Curve.UFFrCell

/-!
# What one state says stays true: the fields `slopes`, `same` and `note`

**Paper:** `lem:regions`.

All three from `Two`.  `note`: the meaning reads the kit of the last state, and each earlier state gives the same sense to a note, since kinds, layers, pivots, points and so both legs are the same.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Ind.Comp

open RangeLIS.PaperText.Below (Ev bits)

variable {T : Tools} {B : ℕ} {N : Num} {A A' : Maker} {W : Truth} {r : Script (composeMake T B N A A')} {S κ₀ K w k k' D D' s : ℕ} {g : Gen} {C : Term}

/-- `Two` for all terms in use, at any two dates. -/
def AllTwo (K : ℕ) (W : Truth) (r : Script (composeMake T B N A A')) : Prop := ∀ k k' D D', r.Upto k D → r.Upto k' D' → D ≤ D' → ∀ s ≤ r.I.loc W D, ∀ g ∈ (meaning W r).G.V s, ∀ C ∈ g.terms,
  Two N K W r.I (meaning W r) (GroupSt.terms (r.play W.seed k)) (GroupSt.terms (r.play W.seed k')) D D' g C

theorem slopes_of (h : Fixed' W r) (hk : r.Upto k D) : let T := GroupSt.terms (r.play W.seed k); T.b = bits W.n ∧ T.steep = (depthAt W r k).steep ∧ T.ext = 4 * W.n + 4 ∧ T.steep = 8 * W.n + 8 := by
  have e := h k D hk
  refine ⟨?_, rfl, ?_, ?_⟩
  · show (r.play W.seed k).fx.b = _; rw [e]
  · show (4 * ((r.play W.seed k).fx.sd.n : ℤ) + 4) = _; rw [e]; rfl
  · show (8 * ((r.play W.seed k).fx.sd.n : ℤ) + 8) = _; rw [e]; rfl

/-- The dates of two states are in the order of the commands. -/
theorem upto_lt (h : r.Upto k D) (h' : r.Upto k' D') (hk : k < k') : D ≤ D' := by
  have l : k < r.cs.length := hk.trans_le h'.le.1
  have a := (h.future r.cs[k] (List.mem_drop_iff_getElem.2 ⟨0, by omega, rfl⟩)).1
  exact a.trans (h'.past _ (List.mem_take_iff_getElem.2 ⟨k, by omega, rfl⟩))

/-- **The field `same`.** -/
theorem same_of (h : AllTwo K W r) (hkk : k ≤ k') (hk : r.Upto k D) (hk' : r.Upto k' D') (hs : s ≤ r.I.loc W D) (hg : g ∈ (meaning W r).G.V s) (hC : C ∈ g.terms) :
    let T₁ := GroupSt.terms (r.play W.seed k); let T₂ := GroupSt.terms (r.play W.seed k'); let Y := depthAt W r k; let Y' := depthAt W r k'
    (T₂.high C = T₁.high C ∧ ∀ γ, T₂.tag C γ = T₁.tag C γ) ∧ (T₂.stand C).map (fun l => (l.p₀, l.p₁, l.id)) = ((T₁.stand C).map fun l => (l.p₀, l.p₁, l.id)) ∧
      (∀ (γ : ℕ) (l l' : StandLayer), (T₁.stand C)[γ]? = some l → (T₂.stand C)[γ]? = some l' → (∀ q, l.p₀ ≤ q → q ≤ l.p₁ → (T₂.mark C γ q).val = (T₁.mark C γ q).val) ∧ ∀ i, Y.at_ C l i ≤ D ∨ Y'.at_ C l' i ≤ D → Y'.at_ C l' i = Y.at_ C l i) ∧
      (T₁.high C = false → ∀ t, r.I.Serving W (meaning W r).G g D t → (T₂.last C t).val = (T₁.last C t).val) := by
  rcases Nat.eq_or_lt_of_le hkk with rfl | lt
  · refine ⟨⟨rfl, fun _ => rfl⟩, rfl, fun γ l l' h1 h2 => ?_, fun _ _ _ => rfl⟩
    obtain rfl := Option.some.inj (h1.symm.trans h2)
    exact ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩
  · rcases h k k' D D' hk hk' (upto_lt hk hk' lt) s hs g hg C hC with ⟨a, a', -, -, b, c⟩ | ⟨a, a', b⟩
    · exact ⟨⟨a'.trans a.symm, fun _ => rfl⟩, b, c, fun x => absurd (a.symm.trans x) (by decide)⟩
    · refine ⟨⟨a'.trans a.symm, fun _ => rfl⟩, ?_, fun γ l l' h1 => ?_, fun _ => b⟩
      · rw [terms_flat _ a, terms_flat _ a']
      · rw [terms_flat _ a] at h1; cases h1

/-! ### Notes -/

/-- What a note needs of one term in two kits at the date `t`. -/
def Alike (Y Y' : Depth) (T₁ T₂ : TermKit) (t : ℕ) (C : Term) : Prop :=
  T₂.high C = T₁.high C ∧ (∀ γ, T₂.tag C γ = T₁.tag C γ) ∧ (T₁.high C = true → (T₂.stand C).length = (T₁.stand C).length ∧ ∀ (γ : ℕ) (l l' : StandLayer), (T₁.stand C)[γ]? = some l → (T₂.stand C)[γ]? = some l' → (l'.p₀ = l.p₀ ∧ l'.p₁ = l.p₁) ∧
    ∀ x j q, C.dom.Has x j → l.p₀ ≤ q → q ≤ l.p₁ → Y'.A C l' t x q + Y'.C C l' t q j = Y.A C l t x q + Y.C C l t q j)

theorem Alike.symm {Y Y' : Depth} {T₁ T₂ : TermKit} {t : ℕ} (h : Alike Y Y' T₁ T₂ t C) : Alike Y' Y T₂ T₁ t C := by
  obtain ⟨a, b, c⟩ := h
  refine ⟨a.symm, fun γ => (b γ).symm, fun hh => ?_⟩
  obtain ⟨d, e⟩ := c (a.symm.trans hh)
  refine ⟨d.symm, fun γ l l' h1 h2 => ?_⟩
  obtain ⟨⟨f1, f2⟩, f3⟩ := e γ l' l h2 h1
  exact ⟨⟨f1.symm, f2.symm⟩, fun x j q hx q1 q2 => (f3 x j q hx (f1 ▸ q1) (f2 ▸ q2)).symm⟩

theorem noted_one {Q : ℕ} {I : Place} {M : Meaning} {Y Y' : Depth} {T₁ T₂ : TermKit} {t : ℕ} {x j : ℤ} {a : Notes ℕ} (h : ∀ g ∈ M.G.V (I.loc W t), ∀ C ∈ g.terms, Alike Y Y' T₁ T₂ t C) (hn : Noted Q W I M Y T₁ t x j a) : Noted Q W I M Y' T₂ t x j a := by
  refine ⟨hn.1, fun g hg C hC hh hx => ?_⟩
  obtain ⟨a1, a2, a3⟩ := h g hg C hC
  have hh₁ := a1.symm.trans hh
  obtain ⟨b1, b2⟩ := a3 hh₁
  obtain ⟨c1, c2⟩ := hn.2 g hg C hC hh₁ hx
  refine ⟨fun γ l' hl' q hq => ?_, ?_⟩
  · have lt : γ < (T₁.stand C).length := b1 ▸ (List.getElem?_eq_some_iff.1 hl').1
    have hl := List.getElem?_eq_getElem lt
    obtain ⟨⟨d1, d2⟩, d3⟩ := b2 γ _ l' hl hl'
    rw [a2] at hq
    have o := c1 γ _ hl q hq
    have e : {q | (l'.p₀ ≤ q ∧ q ≤ l'.p₁) ∧ Y'.A C l' t x q + Y'.C C l' t q j = I.score W t x j} = {q | (((T₁.stand C)[γ]).p₀ ≤ q ∧ q ≤ ((T₁.stand C)[γ]).p₁) ∧ Y.A C ((T₁.stand C)[γ]) t x q + Y.C C ((T₁.stand C)[γ]) t q j = I.score W t x j} := by
      ext q
      rw [Set.mem_setOf_eq, Set.mem_setOf_eq, d1, d2]
      exact and_congr_right fun hq => by rw [d3 x j q hx hq.1 hq.2]
    rw [e]; exact o
  · rw [b1]; simp only [a2]; exact c2

/-- **The terms are alike for notes.** -/
theorem alike_of (h : AllTwo K W r) (hG : (meaning W r).G.Good w) (hf : Fixed' W r) (hk : r.Upto k D) (hk' : r.Upto k' D') (hD : D ≤ D') {t : ℕ} (h0 : r.I.D₀ ≤ t) (ht : t ≤ D) (hg : g ∈ (meaning W r).G.V (r.I.loc W t)) (hC : C ∈ g.terms) :
    Alike (depthAt W r k) (depthAt W r k') (GroupSt.terms (r.play W.seed k)) (GroupSt.terms (r.play W.seed k')) t C := by
  rcases h k k' D D' hk hk' hD _ (Place.loc_mono h0 ht) g hg C hC with ⟨a, a', X, X', b, c⟩ | ⟨a, a', -⟩
  swap
  · exact ⟨a'.trans a.symm, fun _ => rfl, fun x => absurd (a.symm.trans x) (by decide)⟩
  refine ⟨a'.trans a.symm, fun _ => rfl, fun _ => ⟨?_, fun γ l l' h1 h2 => ?_⟩⟩
  · have := congrArg List.length b; rw [List.length_map, List.length_map] at this; exact this
  have e := congrArg (fun L => L[γ]?) b
  simp only [List.getElem?_map, h1, h2, Option.map_some] at e
  obtain ⟨e1, e2⟩ := Prod.mk.inj (Option.some.inj e)
  obtain ⟨e2, -⟩ := Prod.mk.inj e2
  refine ⟨⟨e1, e2⟩, fun x j q hx q1 q2 => ?_⟩
  obtain ⟨mk, -, P, Q⟩ := X.geo
  obtain ⟨mk', -, P', Q'⟩ := X'.geo
  have s1 := serves_at hG h0 ht hg
  have s2 := serves_at hG h0 (ht.trans hD) hg
  obtain ⟨-, m, -, L⟩ := Q γ l h1
  obtain ⟨-, m', -, L'⟩ := Q' γ l' h2
  have em : mk' γ q = mk γ q := by
    rw [← (m q q1 q2).1, ← (m' q (e1 ▸ q1) (e2 ▸ q2)).1]; exact (c γ l l' h1 h2).1 q q1 q2
  have ep : ((GroupSt.terms (r.play W.seed k')).pts C t).val = ((GroupSt.terms (r.play W.seed k)).pts C t).val :=
    Logs.sorted_ext (P' t s2).2.1 (P t s1).2.1 fun c => ((P' t s2).1 c).trans ((P t s1).1 c).symm
  have ex : (GroupSt.terms (r.play W.seed k')).ext = (GroupSt.terms (r.play W.seed k)).ext := (slopes_of hf hk').2.2.1.trans (slopes_of hf hk).2.2.1.symm
  have o := (L t s1).1 x q hx.1.1 hx.1.2 q1 q2
  have o' := (L' t s2).1 x q hx.1.1 hx.1.2 (e1 ▸ q1) (e2 ▸ q2)
  have u := (L t s1).2 q j q1 q2 hx.2.1 hx.2.2
  have u' := (L' t s2).2 q j (e1 ▸ q1) (e2 ▸ q2) hx.2.1 hx.2.2
  unfold legFirst at o o'
  unfold legSecond at u u'
  rw [em, ep, ex] at o' u'
  exact congrArg₂ (· + ·) (o'.trans o.symm) (u'.trans u.symm)

/-- **The field `note`.** -/
theorem note_of {Z : Spec (composeMake T B N A A')} (hr : r.Right Z W S κ₀) (h : AllTwo K W r) (hG : (meaning W r).G.Good w) (hf : Fixed' W r) (hk : r.Upto k D) {t : ℕ} (h0 : r.I.D₀ ≤ t) (ht : t ≤ D) (x j : ℤ) (a : Notes ℕ) :
    (meaning W r).note t x j a ↔ Noted W.Q W r.I (meaning W r) (depthAt W r k) (GroupSt.terms (r.play W.seed k)) t x j a := by
  have al := fun g hg C hC => alike_of (g := g) (C := C) h hG hf hk (upto_all hr) hk.le.2.2 h0 ht hg hC
  have e : (meaning W r).note t x j a ↔ Noted W.Q W r.I (meaning W r) (depthAt W r r.cs.length) (GroupSt.terms (r.play W.seed r.cs.length)) t x j a := Iff.rfl
  rw [e]
  exact ⟨noted_one fun g hg C hC => (al g hg C hC).symm, noted_one fun g hg C hC => al g hg C hC⟩

end RangeLIS.Curve.Ind.Comp
