import RangeLIS.Curve.UFFrKinds

/-!
# The share of a generation in the logs: the field `own`

**Paper:** `lem:regions`.

`terms_paid`: `≲ 1 + p / S` terms, from `CutOk` and `SmallOk`.  `share_one`: a generation closes at one event only, and pays there `≲ S + p'` for its `p'` records, `p' ≤ p + c` after `c` events.  `own_of`: the sum.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Ind.Comp

open RangeLIS.PaperText.Below (Ev bits)

variable {T : Tools} {B : ℕ} {N : Num} {A A' : Maker} {W : Truth} {r : Script (composeMake T B N A A')} {S κ₀ K w k D s : ℕ} {g : Gen}

/-- The records of the meaning at a clock reading of the life. -/
theorem recs_now {t : ℕ} (h : t ≤ r.I.loc W r.now) : (meaning W r).recs t = r.I.recs W r.now t := by
  show r.I.recs W r.now (min t _) = _; rw [min_eq_left h]

/-- **At its closing `g` pays for itself.** -/
theorem share_le (hE : EventTold W r K) (hF : Fixed' W r) {Z : Spec (composeMake T B N A A')} (hr : r.Right Z W S κ₀) (h1 : 1 ≤ N.S) {m : ℕ} {v : Ev} (hm : r.cs[m]? = some (D, .event v)) :
    shareOf W r g m ≤ 4 * K * (N.S + held (r.I.recs W r.now (r.I.loc W D)) g.dom) + 1 ∧
    (shareOf W r g m ≠ 0 → g ∈ (meaning W r).G.V (r.I.loc W D - 1) ∧ g ∉ (meaning W r).G.V (r.I.loc W D)) := by
  obtain ⟨a, b⟩ := hE m D v hm
  obtain ⟨D', rfl, hk, -⟩ := event_before hr hm
  have fS : (r.play W.seed m).fx.N.S = N.S := by rw [hF m D' hk]
  unfold shareOf
  rw [hm]
  dsimp only at a b ⊢
  split_ifs with hg
  swap
  · exact ⟨Nat.zero_le _, fun h => absurd rfl h⟩
  refine ⟨Nat.add_le_add_right ?_ 1, fun _ => a g hg⟩
  rw [fS]
  set X := (T.log.event (r.play W.seed m).fx (D' + 1) v (r.play W.seed m).logs).val.2.2.map Prod.fst
  set f := fun x : Gen => N.S + held (r.I.recs W r.now (r.I.loc W (D' + 1))) x.dom with hf
  have le : f g ≤ (X.map f).sum := List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hg)
  have pos : 0 < (X.map f).sum := lt_of_lt_of_le (by rw [hf]; dsimp only; omega) le
  have sS : N.S ≤ (X.map f).sum := le_trans (by rw [hf]; dsimp only; omega) le
  show logCost W r m * f g / (X.map f).sum ≤ 4 * K * f g
  refine (Nat.div_le_iff_le_mul_add_pred pos).2 (le_trans (Nat.mul_le_mul_right _ b) ?_)
  have c : 2 * K * N.S + 2 * K * (X.map f).sum ≤ 4 * K * (X.map f).sum := by nlinarith [Nat.mul_le_mul_left (2 * K) sS]
  refine (Nat.mul_le_mul_right _ c).trans ?_
  nlinarith

/-- **All shares of `g` together.** -/
theorem share_sum (hE : EventTold W r K) (hF : Fixed' W r) {Z : Spec (composeMake T B N A A')} (hr : r.Right Z W S κ₀) (h1 : 1 ≤ N.S) (hG : (meaning W r).G.Good w) {Qs : ℕ} (hR : Ruled (meaning W r).G N.S Qs (meaning W r).recs)
    (hk : r.Upto k D) (hs : s ≤ r.I.loc W D) (hg : g ∈ (meaning W r).G.V s) :
    ∑ m ∈ Finset.range k, shareOf W r g m ≤ 4 * K * (N.S + held ((meaning W r).recs g.birth) g.dom + (meaning W r).G.count g.dom g.birth ((meaning W r).G.last g (r.I.loc W D))) + 1 := by
  have ev : ∀ m, shareOf W r g m ≠ 0 → ∃ D v, r.cs[m]? = some (D, .event v) := fun m h => by
    cases hm : r.cs[m]? with
    | none => unfold shareOf at h; rw [hm] at h; exact absurd rfl h
    | some c =>
      obtain ⟨D, c⟩ := c
      cases c with
      | event v => exact ⟨D, v, rfl⟩
      | expose L => unfold shareOf at h; rw [hm] at h; exact absurd rfl h
      | open_ C V => unfold shareOf at h; rw [hm] at h; exact absurd rfl h
  have ends : ∀ m, shareOf W r g m ≠ 0 → ∃ D v, r.cs[m]? = some (D, .event v) ∧ (meaning W r).G.Ends g (r.I.loc W D) := fun m h => by
    obtain ⟨D, v, hm⟩ := ev m h
    obtain ⟨a, b⟩ := (share_le (g := g) hE hF hr h1 hm).2 h
    obtain ⟨D', rfl, -, e, -⟩ := event_before hr hm
    refine ⟨_, v, hm, ?_⟩
    rw [e] at a b ⊢
    rw [Nat.add_sub_cancel] at a
    obtain ⟨u, u1, u2, u3⟩ := hG.ends_exists (Nat.le_succ _) a b
    obtain rfl : u = r.I.loc W D' + 1 := by omega
    exact u1
  by_cases h0 : ∃ m ∈ Finset.range k, shareOf W r g m ≠ 0
  swap
  · rw [Finset.sum_eq_zero fun m hm => by by_contra q; exact h0 ⟨m, hm, q⟩]; exact Nat.zero_le _
  obtain ⟨m, hm, h⟩ := h0
  obtain ⟨Dm, v, em, en⟩ := ends m h
  have one : ∀ m' ∈ Finset.range k, m' ≠ m → shareOf W r g m' = 0 := fun m' _ ne => by
    by_contra q
    obtain ⟨D₂, v₂, em₂, en₂⟩ := ends m' q
    have e := hG.ends_unique en en₂
    have lt : ∀ {m₁ m₂ a b : ℕ} {x y : Ev}, r.cs[m₁]? = some (a, .event x) → r.cs[m₂]? = some (b, .event y) → m₁ < m₂ → r.I.loc W a < r.I.loc W b := fun h h' l => by
      have d := event_dates hr h h' l
      obtain ⟨D', rfl, -, e, -⟩ := event_before hr h'
      have := Place.loc_mono (W := W) (hr.inside _ (List.mem_of_getElem? h)).1 (Nat.lt_succ_iff.1 d)
      dsimp only at this; omega
    rcases Nat.lt_or_gt_of_ne ne with l | l
    · have := lt em₂ em l; omega
    · have := lt em em₂ l; omega
  rw [Finset.sum_eq_single_of_mem m hm one]
  have cm := List.mem_of_getElem? em
  have hD : Dm ≤ D := by
    obtain ⟨l, e⟩ := List.getElem?_eq_some_iff.1 em
    have := hk.past _ (List.mem_take_iff_getElem.2 ⟨m, by have := Finset.mem_range.1 hm; omega, rfl⟩)
    rw [e] at this; exact this
  have i := hr.inside _ cm
  have le := Place.loc_mono (W := W) i.1 hD
  rw [hG.last_ends en le]
  refine (share_le hE hF hr h1 em).1.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ ?_) 1)
  rw [← recs_now (Place.loc_mono i.1 i.2), Nat.add_assoc]
  exact Nat.add_le_add_left (held_grow hR g.dom (hG.ends_birth en).le).2 _

/-- **`≲ 1 + p / S` terms.** -/
theorem terms_paid (hc : CutOk B T.cut) (hS : SmallOk B T.small) : ∃ b : ℕ, ∀ (p : Par) (st : Stage) (κ₀ K₁ K w : ℕ) (A A' : Maker) (Z : Spec A) (Z' : Spec A') (W : Truth) (r : Script (composeMake T B st.N A A')),
    Big B b p st κ₀ K₁ K → Setting B p st κ₀ ((sense T B).of st.N Z Z') W r → Lived W r → (meaning W r).G.Good w →
    ∀ s ≤ r.I.loc W r.now, ∀ g ∈ (meaning W r).G.V s, let q := st.N.S + held ((meaning W r).recs g.birth) g.dom
      g.terms.length ≤ K * q ∧ (((born (final W r) g).map fun P => if P.1.dom.Small then 0 else (T.cut ⟨(final W r).fx, P.1.dom, P.1.p, P.2, P.1.pts⟩).cost).getD 0) ≤ K * q := by
  obtain ⟨b₁, hc⟩ := cut_facts hc
  obtain ⟨b₂, hS⟩ := hS
  refine ⟨b₁ + b₂, fun p st κ₀ K₁ K w A A' Z Z' W r hB hs L hG s hs' g hg => ?_⟩
  have hr : Script.Right (A := composeMake T B st.N A A') r ((sense T B).of st.N Z Z') W p.S κ₀ := hs.right
  have h1 : 1 ≤ st.N.S := by rw [hB.place.num.same.1]; exact hB.par.one.1
  obtain ⟨P, u, v, shut, h⟩ := L.at_ _ _ (upto_all hr) s hs' g hg
  have pe : P.p = held ((meaning W r).recs g.birth) g.dom := h.living.recs.1
  dsimp only
  rw [h.born.1, Option.map_some, Option.getD_some, ← pe, h.fx.2]
  by_cases hsm : g.dom.Small
  · obtain ⟨t1, t2, -⟩ := h.small (h.dom ▸ hsm)
    obtain ⟨-, l, x, -⟩ := hS p st κ₀ K₁ K W r.I (meaning W r) g _ _ v shut (hB.lower (by omega)) hs.truth.1 hs.truth.2 h.living hsm h.dom t1 fun C hC => zero_of L hg hC hsm
    refine ⟨?_, by rw [if_pos (h.dom ▸ hsm)]; exact Nat.zero_le _⟩
    have e : g.terms.length = (T.small.at W r.I (plotOf (fxNow st.N W r.I) P u) v shut).val.2.length := by rw [show (T.small.at W r.I (plotOf (fxNow st.N W r.I) P u) v shut).val.2.length = _ from l, ← List.length_map (f := Term.dom), t2, List.length_map]
    have le : ∀ L : List (T.small.High ⊕ T.small.Flat), ∀ f : (T.small.High ⊕ T.small.Flat) → ℕ, L.length ≤ (L.map fun c => 1 + f c).sum := fun L f => by
      induction L with
      | nil => exact le_rfl
      | cons c L ih => rw [List.length_cons, List.map_cons, List.sum_cons]; omega
    rw [e]
    exact ((le _ _).trans (Nat.le_mul_of_pos_right _ h1)).trans x
  · obtain ⟨a, -, b⟩ := hc p st κ₀ K₁ K w A A' Z Z' W r (hB.lower (by omega)) hs hG _ _ s g hg hsm P u v shut h
    refine ⟨a.trans (Nat.le_mul_of_pos_right _ (by omega)), ?_⟩
    rw [if_neg (h.dom ▸ hsm)]; exact b

/-- **The field `own`.** -/
theorem own_num {S p c K K' t u x : ℕ} (h1 : 1 ≤ S) (hK : 1 ≤ K) (hK' : 22 * K ≤ K') (ht : t ≤ K * (S + p)) (hu : u ≤ K * (S + p)) (hx : x ≤ 4 * K * (S + p + c) + 1) : 8 * (t + 1) + u + x ≤ K' * (S + p) + K' * S * c := by
  have a : c ≤ S * c := Nat.le_mul_of_pos_left _ h1
  have b : 1 ≤ K * (S + p) := Nat.mul_pos hK (by omega)
  calc 8 * (t + 1) + u + x ≤ 22 * K * (S + p) + 22 * K * (S * c) := by nlinarith [Nat.mul_le_mul_left K a]
    _ ≤ K' * (S + p) + K' * (S * c) := Nat.add_le_add (Nat.mul_le_mul_right _ hK') (Nat.mul_le_mul_right _ hK')
    _ = _ := by ring

end RangeLIS.Curve.Ind.Comp
