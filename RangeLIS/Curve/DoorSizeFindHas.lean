import RangeLIS.Curve.KSizeLowShot

/-!
# The size of the stored numbers, part 26: a stored search belongs to a family

**Paper:** `sec:formal`, "The size of the numbers".

* `has_of`: if a generation has searches in the state, then it has a family (`Has`). The invariant of the searches says the converse.
* `quiet_of`: without a family there are no searches.
* `body_in`: all four parts of the group (`Body`), its calls and its history, for one constant.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Size

open RangeLIS.PaperText.Below (bits)
open RangeLIS.Curve.Ind
open RangeLIS.Curve.Ind.Comp (composeMake theTools theStep meaning smallOk the_parts bigLess calls_from log_part)
open RangeLIS.Curve.Quest

variable {T : Tools} {N : Ind.Num} {B w : ℕ} {A A' : Maker} {W : Truth} {r : Script (composeMake T B N A A')} {Z : Spec (composeMake T B N A A')} {S κ₀ : ℕ}

/-- **Only a generation with a family has searches.** -/
theorem has_of (hr : r.Right Z W S κ₀) (hG : (meaning W r).G.Good w) (hc : Quest.Calls W r) (quiet : ∀ k ≤ r.cs.length, r.starts k = [] → ∀ i, (r.play W.seed k).searches i = none) :
    ∀ k D, r.Upto k D → ∀ s ≤ r.I.loc W D, ∀ g ∈ (meaning W r).G.V s, (r.play W.seed k).searches g.name ≠ none → Has r W k g := by
  intro k
  induction k with
  | zero => exact fun D h s _ g _ ne => absurd (quiet 0 (Nat.zero_le _) rfl _) ne
  | succ m ih =>
    intro D h s hs g hg ne
    have hl : m < r.cs.length := h.le.1
    have st : r.starts (m + 1) ≠ [] := fun e => ne (quiet _ h.le.1 e _)
    obtain ⟨⟨d, c⟩, hm⟩ : ∃ c, r.cs[m]? = some c := ⟨_, List.getElem?_eq_getElem hl⟩
    have h₂ := upto_at hr hm
    rw [loc_quiet hr h₂ h (past_at h (Nat.lt_succ_self m) hm)] at hs
    cases hre : r.φ.real with
    | true => unfold Has; rw [if_pos hre]; exact st
    | false =>
      have more : (∃ π ∈ r.starts m, π < r.I.date W g.birth) → Has r W (m + 1) g := fun ⟨π, h1, h2⟩ => by
        unfold Has; rw [hre]
        obtain ⟨i, hi, x, y⟩ := mem_starts.1 h1
        exact ⟨π, mem_starts.2 ⟨i, by omega, x, y⟩, h2⟩
      have less : Has r W m g → ∃ π ∈ r.starts m, π < r.I.date W g.birth := fun x => by unfold Has at x; rw [hre] at x; exact x
      cases c with
      | expose L => have := (hr.exposed m d L hm).1; rw [hre] at this; cases this
      | open_ C V =>
        rw [hc.opened m d C V hm] at ne
        exact more (less (ih d (pre_change hr rfl hm) s hs g hg ne))
      | event e =>
        obtain ⟨v, rfl, -⟩ := event_file hr hm
        have h₁ := pre_event hr hm
        obtain ⟨b1, b2, b3⟩ : _ ∧ _ ∧ _ := life_ends (I := r.I) (W := W) hG h₂.le.2.1 hs hg
        have b3 := b2.trans b3.1
        have b2 := b1.1
        rw [starts_event hm] at st
        rcases b3.eq_or_lt with c | c
        · obtain ⟨π, hπ⟩ := List.exists_mem_of_ne_nil _ st
          obtain ⟨i, hi, x, y, z⟩ := mem_starts.1 hπ
          exact more ⟨π, hπ, by rw [c]; exact (order_at hr hi y hm).2 z⟩
        · have hin : g.birth ≤ r.I.loc W v := by
            have := (life_ends (I := r.I) (W := W) hG h₂.le.2.1 hs hg).1.2
            rw [← this]; exact Ind.Place.loc_mono b2 (by omega)
          obtain ⟨c1, c2⟩ := hc.moved m _ e hm s hs g hg c
          refine more (less (ih v h₁ _ hin g (hG.since hg le_rfl (hG.birth_le hg)) fun z => ne ?_))
          by_cases a : g.dom.Sees e.c.2 ∧ g ∈ (meaning W r).G.V (r.I.loc W (v + 1))
          · rw [c1 a.1 a.2, z]; rfl
          · rw [c2 a, z]

/-- Without a family there are no searches. -/
theorem quiet_of {K : ℕ} (hr : r.Right Z W S κ₀) (hG : (meaning W r).G.Good w) (hsh : Shows W r.I (meaning W r).G r.now) (hL : Comp.Honest.LogFacts K W r) : ∀ k ≤ r.cs.length, r.starts k = [] → ∀ i, (r.play W.seed k).searches i = none := fun k hk e => by
  obtain ⟨h, hs⟩ := Comp.Honest.stands hr hG hsh hL hk
  exact hs.quiet (hs.fam.2 e)

/-- **All facts of a group that the searches need**, for one constant `K₂`. -/
theorem body_in (B : ℕ) : ∃ b : ℕ, ∀ (p : Par) (st : Stage) (κ₀ K K₀ K' : ℕ) (A A' : Maker) (Z : Spec A) (Z' : Spec A') (W : Truth) (r : Script (composeMake (theTools B) B st.N A A')) (X : ℤ),
    Big B b p st κ₀ K₀ K' → K ≤ K₀ → Kids B p st κ₀ K Z Z' → Setting B p st κ₀ ((Comp.sense (theTools B) B).of st.N Z Z') W r → Wide W ⟨st.N, W.seed, bits W.n, r.I⟩ r.now X →
      ∃ K₂, Body (Comp.sense (theTools B) B) st.N K₂ Z Z' W r ∧ Quest.Calls W r ∧ (∀ k ≤ r.cs.length, r.starts k = [] → ∀ i, (r.play W.seed k).searches i = none) ∧
        (∃ K₃ K₄, Comp.Fresh (theTools B) A A' W r.I st.N r.now K₃ ∧ Comp.Known (theTools B) W r.I st.N r.now r.Z (Comp.mkOf W r) K₃ K₄ (meaning W r).G) ∧
        ∀ k ≤ r.cs.length, GroupIn (T₀ := theTools B) (Kt := PaperText.Below.innerT) (540 * X ^ 4) r.now (r.play W.seed k) := by
  have P := the_parts (Quest.lent_layer_is (B := B))
  have lp := log_part (Logs.log_ok B) (Logs.cut_ok B) (smallOk B)
  obtain ⟨b₀, h0⟩ := group_in B
  obtain ⟨b₁, h1⟩ := P.frame
  obtain ⟨b₂, h2⟩ := P.small
  obtain ⟨b₃, h3⟩ := P.high
  obtain ⟨b₄, h4⟩ := P.low
  obtain ⟨b₅, h5⟩ := calls_from lp
  obtain ⟨b₆, h6⟩ := lp
  refine ⟨b₀ + b₁ + b₂ + b₃ + b₄ + b₅ + b₆ + 1, fun p st κ₀ K K₀ K' A A' Z Z' W r X big hK₀ kids hs wide => ?_⟩
  obtain ⟨s, qs⟩ : ∃ s, s = b₀ + b₁ + b₂ + b₃ + b₄ + b₅ + b₆ + 1 := ⟨_, rfl⟩
  rw [← qs] at big
  have L1 : 1 ≤ 2 * bits p.n := by have := Logs.seven_le_bits p.n; omega
  have K1 : 1 ≤ K₀ := (Nat.one_le_pow _ _ L1).trans (big.read.1.trans big.read.2)
  have K2 : K₀ ≤ K' := ((Nat.le_self_pow (by omega) K₀).trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos L1))).trans big.up
  obtain ⟨K₂, e2⟩ : ∃ x, x = (2 * bits p.n) ^ s * K' ^ s := ⟨_, rfl⟩
  have big' : Big B s p st κ₀ K' K₂ := ⟨big.par, big.deep, big.place, ⟨big.read.1, big.read.2.trans K2⟩, e2.ge⟩
  have le2 : K' ≤ K₂ := by rw [e2]; exact (Nat.le_self_pow (by omega) K').trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos L1))
  have big₂ : Big B s p st κ₀ K₀ K₂ := ⟨big.par, big.deep, big.place, big.read, big.up.trans le2⟩
  have f₁ := h1 p st κ₀ K K₀ K' A A' Z Z' W r (bigLess big (by omega)) hK₀ kids hs trivial
  have f₂ := h1 p st κ₀ K K₀ K₂ A A' Z Z' W r (bigLess big₂ (by omega)) hK₀ kids hs trivial
  obtain ⟨hW, hn⟩ := hs.truth
  obtain ⟨-, hF, -, K₃, hKn⟩ := h0 p st κ₀ K₀ K' A A' _ W r 0 X (bigLess big (by omega)) hW hn hs.right (Nat.zero_le _) wide
  exact ⟨K₂, ⟨f₂, h2 p st κ₀ K' K₂ A A' Z Z' W r (bigLess big' (by omega)) hs f₁, h3 p st κ₀ K K' K₂ A A' Z Z' W r (bigLess big' (by omega)) (hK₀.trans K2) kids hs f₁, h4 p st κ₀ K K' K₂ A A' Z Z' W r (bigLess big' (by omega)) (hK₀.trans K2) kids hs f₁⟩,
    h5 p st κ₀ K' K₂ A A' Z Z' W r (bigLess big' (by omega)) hs f₁, quiet_of hs.right f₁.good f₁.shows (h6 p st κ₀ K' K₂ A A' Z Z' W r (bigLess big' (by omega)) hs f₁), ⟨K', K₃, hF, hKn⟩,
    fun k hk => (h0 p st κ₀ K₀ K' A A' _ W r k X (bigLess big (by omega)) hW hn hs.right hk wide).1⟩

end RangeLIS.Curve.Size
