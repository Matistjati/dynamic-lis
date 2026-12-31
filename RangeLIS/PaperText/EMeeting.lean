import RangeLIS.PaperText.EChange
import RangeLIS.PaperText.EContact

/-!
# `E*.lean`, part 8: `lem:meeting` (a section of an earlier version of the text, "Where a patch meets the contacts")

Proved directly, as in the text. In the library: `Meet.meet_iff`, `Meet.meet_convex`, `Meet.below_iff`, `Meet.above_iff`, `Meet.away_convex`.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText
namespace E

/-- the ends `c₀(s)`, `c₁(s)` of the columns at which row `s` changes: `eq:ends` with rows and columns exchanged. The lemmas below hold for all `RowEnds`; these are the exact ones (`rowEnds_c`). -/
noncomputable def c₀ (F : Frame) (up dn : ℤ → ℤ → ℤ) (s : ℤ) : ℤ := endLo (swap (F.patch up dn)) F.c₁ s
noncomputable def c₁ (F : Frame) (up dn : ℤ → ℤ → ℤ) (s : ℤ) : ℤ := endHi (swap (F.patch up dn)) F.c₁ s

variable {F : Frame} {ω : ℤ → ℤ} {up dn : ℤ → ℤ → ℤ} {κ₀ κ₁ : ℤ → ℤ} {s s' z y y' : ℤ}

theorem rowEnds_c (hp : F.ByPatch up dn) : RowEnds F up dn (c₀ F up dn) (c₁ F up dn) := rowEnds_exact hp

/-- **`eq:both`**: "Let `s < s'` and `y' < y` with `y ∈ I(s)`, `y' ∈ I(s')`, and let `(s,y), (s',y') ∈ A`. Then `y' ∈ I(s)`, `y ∈ I(s')`, and `(s,y'), (s',y) ∈ A`." "It is about the lower
state." Difference: none. -/
theorem eq_both (hfull : F.Full) (hp : F.ByPatch up dn) (hss : s < s') (hyy : y' < y) (hy : y ∈ I F ω dn s) (hy' : y' ∈ I F ω dn s') (ha : F.patch up dn s y)
    (ha' : F.patch up dn s' y') : (y' ∈ I F ω dn s ∧ y ∈ I F ω dn s') ∧ F.patch up dn s y' ∧ F.patch up dn s' y := by
  obtain ⟨m1, m2, q⟩ := lem_contact_b hfull hp.crossDn hss hy hy' hyy
  have c := (hp.crossUp s s' y' y hss hyy hy.1 hy'.1).2.2
  have d1 := hp.diff _ _ m1.1
  have d2 := hp.diff _ _ m2.1
  have d3 := ha.2
  have d4 := ha'.2
  exact ⟨⟨m1, m2⟩, ⟨m1.1, by omega⟩, ⟨m2.1, by omega⟩⟩

/-- **`lem:meeting`** (a): "Let `W` be a non-empty interval of columns. In the *lower* state the rows `s` for which `I(s) ∩ [c₀(s), c₁(s)] ∩ W` is not empty form an interval." `κ₀`, `κ₁` are
`c₀`, `c₁`: any ends of the rows with the properties of `lem:ends`, exact (`rowEnds_c`) or clipped (`RowEnds.clip`). Difference: none. (`W = [w₀,w₁]`; it need not lie inside of the columns of the frame.) -/
theorem _root_.RangeLIS.PaperText.lem_meeting_a (hF : F.Mono) (hfull : F.Full) (hp : F.ByPatch up dn) (he : RowEnds F up dn κ₀ κ₁) {w₀ w₁ : ℤ} (hW : w₀ ≤ w₁) :
    {s | F.Row s ∧ (I F ω dn s ∩ Set.Icc (κ₀ s) (κ₁ s) ∩ Set.Icc w₀ w₁).Nonempty}.OrdConnected := by
  refine ⟨?_⟩
  rintro s₁ ⟨r1, z₁, ⟨m1, p1⟩, q1⟩ s₂ ⟨r2, z₂, ⟨m2, p2⟩, q2⟩ s ⟨l1, l2⟩
  have hs : F.Row s := ⟨r1.1.trans l1, l2.trans r2.2⟩
  refine ⟨hs, ?_⟩
  rcases l1.eq_or_lt with rfl | l1'
  · exact ⟨z₁, ⟨m1, p1⟩, q1⟩
  rcases l2.eq_or_lt with rfl | l2'
  · exact ⟨z₂, ⟨m2, p2⟩, q2⟩
  have hσ := hp.crossDn
  -- the row `s` of the patch is not empty
  have ne : κ₀ s ≤ κ₁ s := by
    have a1 := (he.iff r1 z₁).2 p1
    have a2 := (he.iff r2 z₂).2 p2
    rcases le_or_gt z₁ z₂ with c | c
    · have := (he.iff hs z₁).1 (hp.mask _ _ _ _ a1 a2 (l1.trans l2) c s z₁ l1 l2 le_rfl c)
      exact this.1.trans this.2
    · obtain ⟨_, b1, b2⟩ := eq_both hfull hp (l1'.trans l2') c m1 m2 a1 a2
      have := (he.iff hs z₂).1 (hp.mask _ _ _ _ b1 b2 (l1.trans l2) c.le s z₂ l1 l2 le_rfl c.le)
      exact this.1.trans this.2
  have e1 := lem_contact_c (ω := ω) hfull hσ r1 hs l1
  have e2 := lem_contact_c (ω := ω) hfull hσ hs r2 l2
  have c1 := he.anti s₁ s r1 hs l1
  have c2 := he.anti s s₂ hs r2 l2
  have k1 := (mem_I hF hσ hfull r1).1 m1
  have k2 := (mem_I hF hσ hfull r2).1 m2
  have k := (i₀_least (ω := ω) (σ := dn) hfull hs).2 (i₁_greatest hfull hs).1
  obtain ⟨p11, p12⟩ := p1
  obtain ⟨p21, p22⟩ := p2
  obtain ⟨q11, q12⟩ := q1
  obtain ⟨q21, q22⟩ := q2
  refine ⟨max (i₀ F ω dn s) (max (κ₀ s) w₀), ⟨(mem_I hF hσ hfull hs).2 ?_, ?_, ?_⟩, ?_, ?_⟩ <;> omega

/-- (b) for any function `κ` that does not increase on the rows: the rows whose contact has an element of `W` that is less than `κ(s)` -/
theorem below_convex {σ : ℤ → ℤ → ℤ} (hF : F.Mono) (hfull : F.Full) (hσ : F.Crossing σ) {κ : ℤ → ℤ} (hκ : ∀ s s', F.Row s → F.Row s' → s ≤ s' → κ s' ≤ κ s) {w₀ w₁ : ℤ} (hW : w₀ ≤ w₁) :
    {s | F.Row s ∧ ∃ z ∈ I F ω σ s ∩ Set.Icc w₀ w₁, z < κ s}.OrdConnected := by
  refine ⟨?_⟩
  rintro s₁ ⟨r1, z₁, ⟨m1, q1, q2⟩, p1⟩ s₂ ⟨r2, z₂, ⟨m2, q3, q4⟩, p2⟩ s ⟨l1, l2⟩
  have hs : F.Row s := ⟨r1.1.trans l1, l2.trans r2.2⟩
  have e1 := lem_contact_c (ω := ω) hfull hσ r1 hs l1
  have e2 := lem_contact_c (ω := ω) hfull hσ hs r2 l2
  have c2 := hκ s s₂ hs r2 l2
  have k1 := (mem_I hF hσ hfull r1).1 m1
  have k2 := (mem_I hF hσ hfull r2).1 m2
  have k := (i₀_least (ω := ω) (σ := σ) hfull hs).2 (i₁_greatest hfull hs).1
  refine ⟨hs, max (i₀ F ω σ s) w₀, ⟨(mem_I hF hσ hfull hs).2 ?_, ?_, ?_⟩, ?_⟩ <;> omega

theorem above_convex {σ : ℤ → ℤ → ℤ} (hF : F.Mono) (hfull : F.Full) (hσ : F.Crossing σ) {κ : ℤ → ℤ} (hκ : ∀ s s', F.Row s → F.Row s' → s ≤ s' → κ s' ≤ κ s) {w₀ w₁ : ℤ} (hW : w₀ ≤ w₁) :
    {s | F.Row s ∧ ∃ z ∈ I F ω σ s ∩ Set.Icc w₀ w₁, κ s < z}.OrdConnected := by
  refine ⟨?_⟩
  rintro s₁ ⟨r1, z₁, ⟨m1, q1, q2⟩, p1⟩ s₂ ⟨r2, z₂, ⟨m2, q3, q4⟩, p2⟩ s ⟨l1, l2⟩
  have hs : F.Row s := ⟨r1.1.trans l1, l2.trans r2.2⟩
  have e1 := lem_contact_c (ω := ω) hfull hσ r1 hs l1
  have e2 := lem_contact_c (ω := ω) hfull hσ hs r2 l2
  have c1 := hκ s₁ s r1 hs l1
  have k1 := (mem_I hF hσ hfull r1).1 m1
  have k2 := (mem_I hF hσ hfull r2).1 m2
  have k := (i₀_least (ω := ω) (σ := σ) hfull hs).2 (i₁_greatest hfull hs).1
  refine ⟨hs, min (i₁ F ω σ s) w₁, ⟨(mem_I hF hσ hfull hs).2 ?_, ?_, ?_⟩, ?_⟩ <;> omega

/-- **`lem:meeting`** (b): "In both states the rows for which `I(s) ∩ W` has an element that is less than `c₀(s)` form an interval, and so do those for which it has an element that is greater than
`c₁(s)`." `σ` is the score of one of the two states, `κ₀`, `κ₁` are any ends as in (a). Difference: none. The last sentence, "These intervals can be found in `Õ(1)` time", is `RangeLIS.BelowHalf.Dual.liveGood` (`Dual.meets`,
`Dual.below`, `Dual.above`). -/
theorem _root_.RangeLIS.PaperText.lem_meeting_b (hF : F.Mono) (hfull : F.Full) (hp : F.ByPatch up dn) (he : RowEnds F up dn κ₀ κ₁) {w₀ w₁ : ℤ} (hW : w₀ ≤ w₁) {σ : ℤ → ℤ → ℤ} (hσ : σ = up ∨ σ = dn) :
    {s | F.Row s ∧ ∃ z ∈ I F ω σ s ∩ Set.Icc w₀ w₁, z < κ₀ s}.OrdConnected ∧ {s | F.Row s ∧ ∃ z ∈ I F ω σ s ∩ Set.Icc w₀ w₁, κ₁ s < z}.OrdConnected := by
  have hc : F.Crossing σ := by rcases hσ with rfl | rfl <;> [exact hp.crossUp; exact hp.crossDn]
  exact ⟨below_convex hF hfull hc (fun s s' a b l => (he.anti s s' a b l).1) hW, above_convex hF hfull hc (fun s s' a b l => (he.anti s s' a b l).2) hW⟩

/-! ### "The rule for the state in (a) is necessary" -/

/-- "take three rows and two columns, all feasible, with the rows `(0,1)`, `(-1,0)` and `(1,2)` of `σ↑` and the patch `{(1,2),(3,1)}`": rows 1, 2, 3 and columns 1, 2 -/
def exUp (s z : ℤ) : ℤ := (if s = 1 then 0 else if s = 2 then -1 else 1) + (z - 1)
def exDn (s z : ℤ) : ℤ := exUp s z - if (s = 1 ∧ z = 2) ∨ (s = 3 ∧ z = 1) then 1 else 0
def exF : Frame := ⟨1, 3, 1, 2, fun _ => 1⟩

private theorem ex_feas (s z : ℤ) : exF.Feas s z ↔ (s = 1 ∨ s = 2 ∨ s = 3) ∧ (z = 1 ∨ z = 2) := by
  simp only [Frame.Feas, Frame.Row, Frame.Col, exF]; omega

private theorem ex_patch (s z : ℤ) : exF.patch exUp exDn s z ↔ (s = 1 ∧ z = 2) ∨ (s = 3 ∧ z = 1) := by
  rw [Frame.patch, ex_feas]
  unfold exDn
  constructor
  · rintro ⟨_, h⟩
    by_contra c
    rw [ite_eq_right c] at h
    omega
  · intro h
    refine ⟨by omega, ?_⟩
    rw [ite_eq_left h]; omega

/-- **The example of the text**: in the higher state all three rows have a contact with both columns (weights `0, 1, -1`), rows 1 and 3 meet the patch and row 2 does not. -/
theorem upper_state_fails : exF.Mono ∧ exF.Full ∧ exF.ByPatch exUp exDn ∧
    (∀ s z, exF.Feas s z → z ∈ I exF (fun s => if s = 1 then 0 else if s = 2 then 1 else -1) exUp s) ∧
    exF.patch exUp exDn 1 2 ∧ exF.patch exUp exDn 3 1 ∧ ∀ z, ¬ exF.patch exUp exDn 2 z := by
  have full : exF.Full := ⟨fun s hs => ⟨1, hs, ⟨by decide, by decide⟩, le_rfl⟩, fun z hz => ⟨1, ⟨by decide, by decide⟩, hz, hz.1⟩⟩
  refine ⟨fun _ _ _ _ _ => le_rfl, full, ⟨fun s z _ => ?_, ?_, ?_, ?_⟩, ?_, (ex_patch 1 2).2 (by omega), (ex_patch 3 1).2 (by omega), fun z hz => ?_⟩
  · unfold exDn; split_ifs <;> omega
  · intro i i' j j' h1 h2 h3 h4
    simp only [ex_feas] at *
    exact ⟨by omega, by omega, by unfold exUp; omega⟩
  · intro i i' j j' h1 h2 h3 h4
    simp only [ex_feas] at *
    refine ⟨by omega, by omega, ?_⟩
    obtain rfl : j = 1 := by omega
    obtain rfl : j' = 2 := by omega
    rcases h3.1 with rfl | rfl | rfl <;> rcases h4.1 with rfl | rfl | rfl <;> first | omega | decide
  · intro s z s' z' h1 h2 hs hz x y x1 x2 y1 y2
    simp only [ex_patch] at *
    omega
  · intro s z hf
    have val : ∀ s z, exF.Feas s z → (if s = 1 then 0 else if s = 2 then 1 else -1) + exUp s z = z - 1 := by
      intro s z hf
      rcases ((ex_feas s z).1 hf).1 with rfl | rfl | rfl <;> (simp [exUp]; try ring)
    have g : ∀ z, exF.Col z → exF.g (fun s => if s = 1 then 0 else if s = 2 then 1 else -1) exUp z = z - 1 := by
      intro z hz
      have f1 : exF.Feas 1 z := ⟨⟨by decide, by decide⟩, hz, hz.1⟩
      have b : exF.Best (fun s => if s = 1 then 0 else if s = 2 then 1 else -1) exUp 1 z := ⟨f1, fun r hr => (val r z hr).le.trans (val 1 z f1).ge⟩
      exact b.g_eq.trans (val 1 z f1)
    refine (mem_I_iff full).2 ⟨hf, ?_⟩
    obtain ⟨z', hz', e⟩ := (h_least (ω := fun s => if s = 1 then 0 else if s = 2 then 1 else -1) (σ := exUp) full hf.1).1
    have a := g z hf.2.1
    have b := g z' hz'.2.1
    have : exUp s z - (z - 1) = exUp s z' - (z' - 1) := by unfold exUp; ring
    rw [e]; unfold f; omega
  · rw [ex_patch] at hz; omega

end E
end RangeLIS.PaperText
