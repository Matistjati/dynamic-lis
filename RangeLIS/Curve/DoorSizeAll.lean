import RangeLIS.Curve.DoorSizeLarge

/-!
# The size of the stored numbers, part 22: one group of the induction with all its parts

**Paper:** `sec:formal`, "The size of the numbers".

* `PartsIn`: the statements of the other parts, together.
* `group_state`, `group_in`: `GroupIn` (and `SmallVersIn`) for every group of the induction, not only the outermost one.
* `AllAt`, `group_all`: **`GroupAll` and the direct data**, if the kids of the group have `Inside` and `Blocks`; the exponents do not depend on the height of the group.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Size

open RangeLIS.PaperText.Below (bits)
open RangeLIS.Curve.Ind
open RangeLIS.Curve.Ind.Comp (composeMake theTools theStep smallOk fresh_of known_of cells_of bigLess)

/-- **What the other parts prove**: `high` for the large high cells; `low`, `opens`, `capture` for the low crossings; `find` for the searches. -/
structure PartsIn (B : ℕ) (P : InnerIn) : Prop where
  high : HighSized B P
  low : LowSized B P
  opens : OpenSized B P
  find : FindSized B P
  capture : CaptureSized B P

theorem loc_le_date (W : Truth) (I : Ind.Place) (t : ℕ) : I.loc W t ≤ t := by
  unfold Ind.Place.loc Ind.Place.own
  refine (List.length_filter_le _ _).trans ?_
  unfold RangeLIS.PaperText.Below.evsAt
  split_ifs <;> simp only [List.length_map, List.length_drop, List.length_take] <;> omega

theorem Wide.mono {W : Truth} {fx : Fix} {D D' : ℕ} {X X' : ℤ} (h : Wide W fx D X) (hD : D' ≤ D) (hX : X ≤ X') : Wide W fx D' X' :=
  ⟨h.size.trans hX, by have := h.dates; omega, fun x hx => (h.fix x hx).trans hX⟩

theorem Wide.large {W : Truth} {fx : Fix} {D : ℕ} {X : ℤ} (h : Wide W fx D X) : 512 ≤ X := by
  have : (2 : ℤ) ^ 9 ≤ ((W.n + 2 : ℕ) : ℤ) ^ 9 := pow_le_pow_left₀ (by norm_num) (by push_cast; omega) 9
  have := h.size
  omega

section
variable {A : Maker} {P : InnerIn} {M M' : ℤ} {Z : Spec A} {W : Truth} {p : Par} {k : ℕ × ℕ} {κ₀ D D' : ℕ} {Q : A.State → Prop}

theorem SaidIn.mono {r : Script A} (h : SaidIn P M r) (hM : M ≤ M') : SaidIn P M' r := fun c hc =>
  ⟨fun C V e => by obtain ⟨m, a, b⟩ := (h c hc).1 C V e; exact ⟨m, a.trans hM, b⟩, fun L e x hx y hy => ((h c hc).2 L e x hx y hy).trans hM⟩

theorem ToldIn.mono {r : Script A} (h : ToldIn M r) (hM : M ≤ M') : ToldIn M' r := ⟨⟨h.1.1.trans hM, h.1.2.trans hM⟩, fun c hc L e => (h.2 c hc L e).trans hM⟩

theorem Inside.less (h : Inside P M' Z W p k κ₀ D' Q) (hM : M ≤ M') (hD : D ≤ D') : Inside P M Z W p k κ₀ D Q := fun r a b c d e => h r a b (c.trans hD) (d.mono hM) (e.mono hM)

theorem Blocks.less (h : Blocks P M Z W p k κ₀ D') (hD : D ≤ D') : Blocks P M Z W p k κ₀ D := fun r a b c => h r a b (c.trans hD)
end

/-- What was proved for the outermost group holds for every group; with the versions of the small cells. -/
theorem group_state (B : ℕ) : ∃ b : ℕ, ∀ (p : Par) (st : Stage) (κ₀ K K' : ℕ) (A A' : Maker) (Y : Spec (composeMake (theTools B) B st.N A A')) (W : Truth) (r : Script (composeMake (theTools B) B st.N A A')) (k : ℕ) (X : ℤ),
    Big B b p st κ₀ K K' → W.Ok B → W.n = p.n → r.Right Y W p.S κ₀ → k ≤ r.cs.length → Wide W ⟨st.N, W.seed, bits W.n, r.I⟩ r.now X →
      GroupIn (T₀ := theTools B) (Kt := PaperText.Below.innerT) (540 * X ^ 4) r.now (r.play W.seed k) ∧
      SmallVersIn (T₀ := theTools B) (X ^ 10) (r.play W.seed k) ∧
      Comp.Fresh (theTools B) A A' W r.I st.N r.now K' ∧ Comp.Cells (theTools B) W r.I st.N r.now ∧ ∃ K₂, Comp.Known (theTools B) W r.I st.N r.now r.Z (Comp.mkOf W r) K' K₂ (Comp.meaning W r).G := by
  obtain ⟨b₂, h₂⟩ := fresh_of (T := theTools B) (Logs.cut_ok B) (smallOk B)
  obtain ⟨b₃, h₃⟩ := known_of (T := theTools B) (Logs.log_ok B)
  obtain ⟨b₄, h₄⟩ := Logs.nums B
  obtain ⟨b₅, h₅⟩ := cells_of (T := theTools B) (Logs.cut_ok B)
  refine ⟨b₂ + b₃ + b₄ + b₅ + 1, fun p st κ₀ K K' A A' Y W r k X big hW hn hr hk hX => ?_⟩
  obtain ⟨s, qs⟩ : ∃ s, s = b₂ + b₃ + b₄ + b₅ + 1 := ⟨_, rfl⟩
  rw [← qs] at big
  have L1 : 1 ≤ 2 * bits p.n := by have := Logs.seven_le_bits p.n; omega
  have K1 : 1 ≤ K := (Nat.one_le_pow _ _ L1).trans (big.read.1.trans big.read.2)
  have K2 : K ≤ K' := ((Nat.le_self_pow (by omega) K).trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos L1))).trans big.up
  have big' : Big B s p st κ₀ K' ((2 * bits p.n) ^ s * K' ^ s) := ⟨big.par, big.deep, big.place, ⟨big.read.1, big.read.2.trans K2⟩, le_rfl⟩
  have hF := h₂ _ _ _ _ _ A A' W _ _ (bigLess big (by omega)) hW hn hr.place hr.span.2
  have hC := h₅ _ _ _ _ _ W _ _ (bigLess big (by omega)) hW hn hr.place hr.span.2
  have hK := h₃ _ _ _ _ _ A A' W r _ _ (bigLess big' (by omega)) hW hn hr hF
  obtain ⟨Λ, nu⟩ := h₄ _ _ _ _ _ W _ _ (bigLess big (by omega)) hW hn hr.place hr.span.1 hr.span.2
  have hS : 256 * bits W.n ^ 6 ≤ st.N.S := (Nat.mul_le_mul_right _ (by norm_num)).trans nu.bins.2
  have dt := hX.dates
  have hX' : (12 * W.n : ℤ) + r.I.loc W r.now + 2 ≤ X := by have := loc_le_date W r.I r.now; omega
  have g1 := group_sized (T₀ := { theTools B with small := Little.smallTool PaperText.Below.innerT }) hW hr hF hK.logs hS hX' (by omega) hX.fix k hk
  have g2 := group_small (T₀ := theTools B) PaperText.Below.innerT hW hr hF hK.logs hS hX' hX.fix k hk _ rfl
  have X4 : (0 : ℤ) ≤ X ^ 4 := by have := hX.large; positivity
  exact ⟨⟨fun x hx => (g1 x hx).trans (by omega), g2.1, g2.2⟩, state_vers (T₀ := theTools B) hW hr hF hK.logs hS hX' hX.large hX.fix k hk _ rfl, hF, hC, _, hK⟩

/-- `group_state` without the versions. -/
theorem group_in (B : ℕ) : ∃ b : ℕ, ∀ (p : Par) (st : Stage) (κ₀ K K' : ℕ) (A A' : Maker) (Y : Spec (composeMake (theTools B) B st.N A A')) (W : Truth) (r : Script (composeMake (theTools B) B st.N A A')) (k : ℕ) (X : ℤ),
    Big B b p st κ₀ K K' → W.Ok B → W.n = p.n → r.Right Y W p.S κ₀ → k ≤ r.cs.length → Wide W ⟨st.N, W.seed, bits W.n, r.I⟩ r.now X →
      GroupIn (T₀ := theTools B) (Kt := PaperText.Below.innerT) (540 * X ^ 4) r.now (r.play W.seed k) ∧
      Comp.Fresh (theTools B) A A' W r.I st.N r.now K' ∧ Comp.Cells (theTools B) W r.I st.N r.now ∧ ∃ K₂, Comp.Known (theTools B) W r.I st.N r.now r.Z (Comp.mkOf W r) K' K₂ (Comp.meaning W r).G := by
  obtain ⟨b, h⟩ := group_state B
  refine ⟨b, fun p st κ₀ K K' A A' Y W r k X big hW hn hr hk hX => ?_⟩
  obtain ⟨g, -, rest⟩ := h p st κ₀ K K' A A' Y W r k X big hW hn hr hk hX
  exact ⟨g, rest⟩

/-- **One step of the induction for the sizes**, with the exponents `c₁` (direct data), `c₂` (what a group is told), `c₃` (all numbers). -/
def AllAt (B : ℕ) (P : InnerIn) (b c₁ c₂ c₃ : ℕ) : Prop :=
  ∀ (p : Par) (st : Stage) (κ₀ K K₁ K' : ℕ) (A A' : Maker) (Z : Spec A) (Z' : Spec A') (QA : A.State → Prop) (QA' : A'.State → Prop) (W : Truth) (r : Script (composeMake (theTools B) B st.N A A')) (X : ℤ),
    Big B b p st κ₀ K₁ K' → K ≤ K₁ → Kids B p st κ₀ K Z Z' → Setting B p st κ₀ ((Comp.sense (theTools B) B).of st.N Z Z') W r → Wide W ⟨st.N, W.seed, bits W.n, r.I⟩ r.now X →
      (∀ t, r.I.D₀ ≤ t → t ≤ r.now → ∃ m ≤ X ^ c₁, P.block m ((composeMake (theTools B) B st.N A A').block ((composeMake (theTools B) B st.N A A').capture (r.play W.seed r.cs.length) t).val)) ∧
      ((∀ i, st.high = some i → Inside P (X ^ c₂) Z W p i κ₀ r.now QA ∧ Blocks P (X ^ c₁) Z W p i κ₀ r.now) →
        (∀ i, st.low = some i → Inside P (X ^ c₂) Z' W p i κ₀ r.now QA' ∧ Blocks P (X ^ c₁) Z' W p i κ₀ r.now) → SaidIn P (X ^ c₂) r → ToldIn (X ^ c₂) r →
        ∀ k D, r.Upto k D → ∀ M, X ^ c₃ ≤ M → GroupAll P QA QA' M (r.play W.seed k))

/-- **One step**, from the other parts. -/
theorem group_all {B : ℕ} {P : InnerIn} (H : PartsIn B P) : ∃ b c₁ c₂ c₃ : ℕ, AllAt B P b c₁ c₂ c₃ := by
  obtain ⟨b₀, h₀⟩ := group_state B
  obtain ⟨b₁, h₁⟩ := H.high; obtain ⟨b₂, h₂⟩ := H.low; obtain ⟨b₃, h₃⟩ := H.opens; obtain ⟨b₄, h₄⟩ := H.find; obtain ⟨b₅, h₅⟩ := H.capture
  refine ⟨b₀ + b₁ + b₂ + b₃ + b₄ + b₅, b₅ + 1, (b₅ + 1) * (b₁ + b₂ + 1), (b₅ + 1) * (b₁ + b₂ + 1) * (b₃ + b₄ + 1) + 10,
    fun p st κ₀ K K₁ K' A A' Z Z' QA QA' W r X big hK kids hs hX => ?_⟩
  have X0 := hX.large
  have up : ∀ {i j : ℕ}, i ≤ j → X ^ i ≤ X ^ j := fun h => pow_le_pow_right₀ (by omega) h
  have hr := hs.right
  refine ⟨fun t h h' => ⟨_, up (Nat.le_succ b₅), h₅ p st κ₀ K K₁ K' A A' Z Z' W r t X (bigLess big (by omega)) hK kids hs hX h h'⟩, fun hh hl said told k D hk M hM => ?_⟩
  obtain ⟨X₁, q₁⟩ : ∃ X₁, X₁ = X ^ (b₅ + 1) := ⟨_, rfl⟩
  obtain ⟨X₂, q₂⟩ : ∃ X₂, X₂ = X₁ ^ (b₁ + b₂ + 1) := ⟨_, rfl⟩
  have e₂ : X ^ ((b₅ + 1) * (b₁ + b₂ + 1)) = X₂ := by rw [q₂, q₁, pow_mul]
  have l₁ : X ≤ X₁ := by rw [q₁]; exact le_self_pow₀ (by omega) (by omega)
  have up₁ : ∀ {i j : ℕ}, i ≤ j → X₁ ^ i ≤ X₁ ^ j := fun h => pow_le_pow_right₀ (by omega) h
  have l₂ : X₁ ≤ X₂ := by rw [q₂]; exact le_self_pow₀ (by omega) (by omega)
  have up₂ : ∀ {i j : ℕ}, i ≤ j → X₂ ^ i ≤ X₂ ^ j := fun h => pow_le_pow_right₀ (by omega) h
  have top : X₂ ^ (b₃ + b₄ + 1) ≤ M := by
    rw [← e₂, ← pow_mul]; exact (up (Nat.le_add_right _ _)).trans hM
  have five : 540 * X ^ 4 ≤ M := by
    have a : X ^ 6 ≤ M := (up ((by norm_num : 6 ≤ 10).trans (Nat.le_add_left _ _))).trans hM
    have b : X ^ 4 * (X * X) = X ^ 6 := by ring
    have c : 540 ≤ X * X := by nlinarith
    have d : X ^ 4 * 540 ≤ X ^ 4 * (X * X) := mul_le_mul_of_nonneg_left c (by positivity)
    omega
  rw [← q₁, e₂] at hh hl
  rw [e₂] at said told
  obtain ⟨g, gv, hF, hC, K₂, hKn⟩ := h₀ p st κ₀ K₁ K' A A' _ W r k X (bigLess big (by omega)) hs.truth.1 hs.truth.2 hr hk.le.1 hX
  obtain ⟨-, hD, hn⟩ := hk.le
  have w₁ : Wide W ⟨st.N, W.seed, bits W.n, r.I⟩ D X₁ := hX.mono hn l₁
  have w₂ : Wide W ⟨st.N, W.seed, bits W.n, r.I⟩ r.now X₂ := hX.mono le_rfl (l₁.trans l₂)
  have rk : r.I.Rank W p st.top D := Comp.rank_at hs.rank hD hn
  have nx : (r.now : ℤ) ≤ M := by have := hX.dates; have : X ≤ M := l₁.trans (l₂.trans ((le_self_pow₀ (by omega) (by omega)).trans top)); omega
  have large : ∀ c ∈ (r.play W.seed k).cells.toList, (∀ x, c ≠ Comp.smallCell x) → _ := fun c hc h => large_from hr hs.truth.1 hF hC hKn hk hc h
  refine ⟨⟨_, five, _, nx, g⟩, ⟨_, (up (Nat.le_add_left _ _)).trans hM, gv⟩, fun c hc x hx => ?_, fun c hc x hx => ?_, fun o ho => ⟨_, (up₂ (by omega)).trans top, h₃ p st κ₀ K K₁ K' A A' Z Z' W r k D X₂ (bigLess big (by omega)) hK kids hs hk w₂ said told o ho⟩,
    fun g hg n hn' => ⟨_, (up₂ (by omega)).trans top, h₄ p st κ₀ K K₁ K' A A' Z Z' W r k D X₂ (bigLess big (by omega)) hK kids hs hk w₂ said told g hg n hn'⟩⟩
  · obtain ⟨g, q, hi, v, shut, a1, a2, a3, a4, a5⟩ := large c hc (fun y e => by
      rw [hx] at e; rcases y with y | y
      · exact Sum.inr_ne_inl (Sum.inl.inj e)
      · exact Sum.inl_ne_inr e)
    cases hi with
    | false => rw [hx] at a5; exact absurd a5 Sum.inl_ne_inr
    | true =>
      rw [hx] at a5
      have e : x = _ := Sum.inr.inj (Sum.inl.inj a5)
      refine ⟨X₁ ^ b₁, (up₁ (by omega)).trans (q₂ ▸ (le_self_pow₀ (by omega) (by omega)).trans top), ?_⟩
      rw [e]
      exact h₁ p st κ₀ K K₁ K' A Z W r.I _ g q D v shut QA X₁ (bigLess big (by omega)) hK (fun i hi' => ⟨kids.high i hi', (hh i hi').1.less (q₂ ▸ up₁ (by omega)) hn, (hh i hi').2.less hn⟩) hs.truth.1 hs.truth.2 rk a1 a2 a3 (a4 ▸ w₁)
  · obtain ⟨g, q, hi, v, shut, a1, a2, a3, a4, a5⟩ := large c hc (fun y e => by
      rw [hx] at e; rcases y with y | y
      · exact Sum.inr_ne_inl e
      · exact Sum.inr_ne_inl (Sum.inr.inj e))
    cases hi with
    | true => rw [hx] at a5; exact absurd a5 Sum.inr_ne_inl
    | false =>
      rw [hx] at a5
      have e : x = _ := Sum.inr.inj (Sum.inr.inj a5)
      refine ⟨X₁ ^ b₂, (up₁ (by omega)).trans (q₂ ▸ (le_self_pow₀ (by omega) (by omega)).trans top), ?_⟩
      rw [e]
      exact h₂ p st κ₀ K K₁ K' A' Z' W r.I _ g q D v shut QA' X₁ (bigLess big (by omega)) hK (fun i hi' => ⟨kids.low i hi', (hl i hi').1.less (q₂ ▸ up₁ (by omega)) hn, (hl i hi').2.less hn⟩) hs.truth.1 hs.truth.2 rk a1 a2 a3 (a4 ▸ w₁)

end RangeLIS.Curve.Size
