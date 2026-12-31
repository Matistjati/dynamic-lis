import RangeLIS.Short.GroupBoxWork

/-!
# Short proof: lem:group-boxes, the boxes in one marked high term

`TermOut`: what the boxes of one marked term must give: each box is a right `Work`, the result is `Work.out`, more than `3ηQ` layers have reported at both corners, and each helper flags at most `φ` boxes.  `highB_spec`: this holds for a high term.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Grp

open RangeLIS.Steps
open RangeLIS.Curve (Screen Piece Runs full tot Path Box)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L)
open RangeLIS.BelowHalf.Meet (Mat Rising)
open RangeLIS.Short.Pass

theorem card_finRange {Q : ℕ} (p : Fin Q → Prop) [DecidablePred p] : (Finset.univ.filter p).card = (List.finRange Q).countP fun q => decide (p q) := by
  have : Finset.univ.filter p = ((List.finRange Q).filter fun q => decide (p q)).toFinset := by ext q; simp
  rw [this, List.toFinset_card_of_nodup ((List.nodup_finRange Q).filter _), List.countP_eq_length_filter]

theorem count_ofFn {α : Type} {n : ℕ} (a : Fin n → α) (p : α → Bool) : (List.ofFn a).countP p = (List.finRange n).countP fun i => p (a i) := by
  rw [List.ofFn_eq_map, List.countP_map]; rfl

open Classical in
/-- **What the boxes of a marked term `t` must give.** -/
structure TermOut (C : Calc) (W : Truth) (G : GView) (u D f : ℕ) (P : Mk G → Placed) (t : Mk G) (B : List Pre) (res : List (Option ℤ)) (φ : ℕ) (Ws : List (Work (Mk G) fun t => Fin (lays (tvOf G t.1)).length)) : Prop where
  rows : List.Forall₂ (fun p w => w.B = p.q.B ∧ w.Good (stepOf C W G u D f P) (High G) ∧ (w.kind = .low ∨ w.kind = .high t) ∧
    ∀ t', w.kind = .high t' → 3 * (stepOf C W G u D f P).m t' < (Finset.univ.filter fun γ => (w.job t' γ).isSome).card) B Ws
  res : res = Ws.map fun w => w.out (stepOf C W G u D f P)
  flT : Ws.countP (fun w => decide (w.kind = .low ∧ w.ansT = none)) ≤ φ
  flA : ∀ γ, Ws.countP (fun w => decide (∃ j ∈ w.job t γ, j.ansA = none)) ≤ φ
  flC : ∀ γ, Ws.countP (fun w => decide (∃ j ∈ w.job t γ, j.ansC = none)) ≤ φ

/-- More than `3m` layers report, if at most half of them do not. -/
theorem reporters_ok {Q n : ℕ} (Q1 : 1 ≤ Q) {ps ps' : List (Option ℤ)} (h : ps.length = Q) (h' : ps'.length = Q) (most : 2 * ((List.zip ps ps').countP fun x => x.1.isNone || x.2.isNone) ≤ ps.length) {p : Fin Q → Prop} [DecidablePred p]
    (hp : ∀ q : Fin Q, p q ↔ (ps[q.1]'(by omega)).isSome = true ∧ (ps'[q.1]'(by omega)).isSome = true) : 3 * (Q / L n ^ 3) < (Finset.univ.filter p).card := by
  have z : List.zip ps ps' = List.ofFn fun q : Fin Q => (ps[q.1]'(by omega), ps'[q.1]'(by omega)) := List.ext_getElem (by simp; omega) fun i h1 h2 => by simp
  rw [h, z, count_ofFn] at most
  dsimp only at most
  have s := List.length_eq_countP_add_countP (fun q : Fin Q => decide (p q)) (l := List.finRange Q)
  rw [List.length_finRange, ← card_finRange] at s
  have e : (List.finRange Q).countP (fun q => decide ¬(decide (p q)) = true) = (List.finRange Q).countP fun q : Fin Q => (ps[q.1]'(by omega)).isNone || (ps'[q.1]'(by omega)).isNone := List.countP_congr fun q _ => by
    simp only [decide_eq_true_eq, hp q, Bool.or_eq_true, not_and_or]
    cases ps[q.1]'(by omega) <;> cases ps'[q.1]'(by omega) <;> simp
  rw [e] at s
  have l : 6 ^ 3 ≤ L n ^ 3 := Nat.pow_le_pow_left (Curve.Text.six_le n) 3
  have : Q / L n ^ 3 ≤ Q / 216 := Nat.div_le_div_left l (by norm_num)
  omega

section
variable {τ : Type} {b n ω κ cφ cρ : ℕ} {C : Calc} {W : Truth} {K : Desk τ} {X : Parts} {u D : ℕ} {src : ℕ → List PaperText.Below.Pt} {f : ℕ} {P : Mk (X.group f) → Placed}

/-- The reports of the corners as arrays. -/
theorem twoT_spec (A : At b n ω κ cφ cρ C W K X u D src) (hf : 1 ≤ f ∧ f ≤ C.t) {p : Pre} (h : PreGood C W (X.group f) D f u p) {j : ℕ} {t : TermView} (ht : ((X.group f).term j).val = some t) {ls : List LayerView} (hb : t.body = .high ls) (i : inT t.box p = true) :
    let r := twoT j p
    r.val.p = p ∧ r.cost ≤ 2 * ω + 2 ∧ (∀ q : Fin ls.length, (∀ a, r.val.a₁.getD q.1 none = some a → (ls[q].at_ W (C.slab C.I f) D).First (transAt W (C.slab C.I f) D) p.q.fst.x p.q.B.c₁ a) ∧
      ∀ a, r.val.a₂.getD q.1 none = some a → (ls[q].at_ W (C.slab C.I f) D).First (transAt W (C.slab C.I f) D) p.q.lst.x p.q.B.c₂ a) ∧
      ∀ {n : ℕ} {g : Fin ls.length → Prop} [DecidablePred g], (∀ q, g q ↔ (r.val.a₁.getD q.1 none).isSome = true ∧ (r.val.a₂.getD q.1 none).isSome = true) → 3 * (ls.length / L n ^ 3) < (Finset.univ.filter g).card := by
  have S := (pre_ok A hf h ht i).1
  have cs := h.half.corners
  have e1 := h.half.ends.1; have e2 := h.half.ends.2.1
  have z1 : t.box.End p.q.B.c₁ := ⟨S.ends.1, S.ne.2.trans S.ends.2⟩
  have z2 : t.box.End p.q.B.c₂ := ⟨S.ends.1.trans S.ne.2, S.ends.2⟩
  obtain ⟨ps, a1, a2, a3⟩ := high_rep A hf cs.1 ht hb ⟨S.inX.1, by rw [e1]; exact z1⟩
  obtain ⟨ps', c1, c2, c3⟩ := high_rep A hf cs.2 ht hb ⟨S.inX.2, by rw [e2]; exact z2⟩
  obtain ⟨-, g2, g3, -⟩ := (term_good A hf ht).high ls hb
  obtain ⟨r1, r1'⟩ := repArr_spec (some p.q.fst) j
  obtain ⟨r2, r2'⟩ := repArr_spec (some p.q.lst) j
  have r1' := r1' ω fun s hs qs hq => by cases Option.some.inj hs; rw [a1] at hq; cases hq; omega
  have r2' := r2' ω fun s hs qs hq => by cases Option.some.inj hs; rw [c1] at hq; cases hq; omega
  have k1 : ∀ q a, (repArr (some p.q.fst) j).val.getD q none = some a ↔ ps[q]? = some (some a) := fun q a => by
    rw [r1]; constructor
    · rintro ⟨s, hs, qs, h1, h2⟩; cases Option.some.inj hs; rw [a1] at h1; cases h1; exact h2
    · intro h; exact ⟨_, rfl, ps, a1, h⟩
  have k2 : ∀ q a, (repArr (some p.q.lst) j).val.getD q none = some a ↔ ps'[q]? = some (some a) := fun q a => by
    rw [r2]; constructor
    · rintro ⟨s, hs, qs, h1, h2⟩; cases Option.some.inj hs; rw [c1] at h1; cases h1; exact h2
    · intro h; exact ⟨_, rfl, ps', c1, h⟩
  unfold twoT
  simp only [val_bind, cost_bind, val_pure, cost_pure]
  refine ⟨trivial, by omega, fun q => ⟨fun a ha => ?_, fun a ha => ?_⟩, fun {n g _} hg => ?_⟩
  · have := a3 q.1 ls[q] a (by simp) ((k1 _ _).1 ha); rwa [e1] at this
  · have := c3 q.1 ls[q] a (by simp) ((k2 _ _).1 ha); rwa [e2] at this
  · refine reporters_ok g2 a2 c2 (h.half.most j ps a1 ps' c1) fun q => ?_
    rw [hg q, Option.isSome_iff_exists, Option.isSome_iff_exists, Option.isSome_iff_exists, Option.isSome_iff_exists]
    simp only [k1, k2]
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
    simp

end

end RangeLIS.Short.Grp
