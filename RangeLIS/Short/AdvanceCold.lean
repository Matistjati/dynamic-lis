import RangeLIS.Short.AdvanceDefs
import RangeLIS.Curve.KSizeFindCell

/-!
# Short proof: cold cells

**Paper:** `lem:cold-desk`.  The selectors are those of the cold desk (`shortSel`, `layer_picks`); here they are put into cells (`Cel`), that is, into live maxima that lem:renew can change.

| text | here |
|---|---|
| "live maxima … from the best rows for the first weights" | `cel_cold` |
| (a), an ordinary term | `cel_ord` |
| (b), one layer | `layer_cold` |
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Steps
open RangeLIS.Curve
open WaveLIS
open RangeLIS.BelowHalf (Dual.liveGood Dual.start)
open RangeLIS.BelowHalf.Meet (Mat Rising)
open RangeLIS.BelowHalf.Store (Vec Cold.Reads)
open RangeLIS.BelowHalf.Sel (shortSel shortSrc buildShort Tree Frame Frame2 Two legSrc Marks)
open Pass (Term mx)
open DynLIS.CubeOuter (Price lg)

/-- **The initial functions are small** if weights and scores are: only the gaps have a least value that is not `0`. -/
theorem low_solo {B : BelowHalf.Dual.Base} {κ Y : ℕ} {r0 r1 c0 c1 : ℤ} {S : Mat} {b G g u : ℤ → ℤ} (ax : B.lo = r0 ∧ B.hi = r1 ∧ B.x0 = c0 ∧ B.x1 = c1) (h : B.Good κ (full r0 r1 c0 c1) S b G g u)
    (hz : ∀ x y, (B.b.least x y).val = 0 ∧ (B.G.least x y).val = 0 ∧ (B.u.least x y).val = 0) (hb : ∀ p, r0 ≤ p → p ≤ r1 → |b p| ≤ Y) (hS : ∀ p z, (full r0 r1 c0 c1).Feas p z → |S p z| ≤ Y) : Curve.Size.BaseLow B ((4 * Y : ℕ) : ℤ) := by
  obtain ⟨rfl, rfl, rfl, rfl⟩ := ax
  have zero : ∀ {x : ℤ}, x = 0 → |x| ≤ ((4 * Y : ℕ) : ℤ) := fun h => by rw [h, abs_zero]; positivity
  refine ⟨fun x y _ _ _ => zero (hz x y).1, fun x y _ _ _ => zero (hz x y).2.1, fun x y _ _ _ => zero (hz x y).2.2, fun x y h1 h2 h3 => ?_⟩
  obtain ⟨⟨p, p1, p2, p3⟩, -⟩ := h.coldZ.2 x y h1 h2 h3
  have s := h.sit p (row_full.2 ⟨by omega, by omega⟩)
  have f := feas_full.1 s.1
  have q1 := Curve.Size.top_abs h.top hb hS f.2.1 f.2.2
  have q2 := hS p _ s.1
  have q3 := hb p f.1.1 f.1.2
  have e := h.gap p _ s
  rw [← p3, e]; push_cast
  simp only [abs_le] at *; omega

/-- **A cell that has never changed**: right for the weights `N i` of all names. -/
theorem cel_cold : ∃ P : Price, ∀ (n κ d Y : ℕ) (i₀ i₁ r0 r1 c0 c1 : ℤ) (N S : Mat) (pick : ℤ → Pick₂) (w c : Entry), r0 ≤ r1 → r1 - r0 ≤ n → c0 ≤ c1 → c1 - c0 ≤ n → i₁ - i₀ < 2 ^ d → Rising (full r0 r1 c0 c1) S →
    w.Reads (full i₀ i₁ r0 r1) N κ → c.Reads (full r0 r1 c0 c1) S κ →
    (∀ i j q q', i₀ ≤ i → i ≤ i₁ → c0 ≤ j → j ≤ c1 → r0 ≤ q → q ≤ q' → q' ≤ r1 → IsLeast (Winners q q' fun p => N i p + S p j) (pick i j q q').val.1 ∧ (pick i j q q').cost ≤ κ) →
    1 ≤ Y → (|r0| ≤ Y ∧ |r1| ≤ Y) ∧ |c0| ≤ Y ∧ |c1| ≤ Y → (∀ i p, i₀ ≤ i → i ≤ i₁ → r0 ≤ p → p ≤ r1 → |N i p| ≤ Y) → (∀ p z, (full r0 r1 c0 c1).Feas p z → |S p z| ≤ Y) →
    let K : Cel := ⟨i₀, d, fun i => soloBase (pick i) (w i) c r0 r1 c0 c1, .nil⟩
    ∀ κ', P.unit n κ + d + 1 ≤ κ' → K.Fits n κ' (4 * Y) r0 r1 c0 c1 i₁ ∧ ∀ i, i₀ ≤ i → i ≤ i₁ → K.At κ' (4 * Y) r0 r1 c0 c1 i (N i) S := by
  obtain ⟨P₁, h₁⟩ := soloGood
  obtain ⟨P₂, h₂⟩ := Dual.liveGood
  obtain ⟨P, hP⟩ : DynLIS.CubeBlock.K3.Cheap fun n κ => P₁.unit n κ + P₂.unit n 0 := by cheap
  refine ⟨P, fun n κ d Y i₀ i₁ r0 r1 c0 c1 N S pick w c w1 w2 v1 v2 hd hS hw hc hp y1 y2 y3 y4 => ?_⟩
  intro K κ' hκ
  refine ⟨⟨⟨w1, w2⟩, ⟨v1, v2⟩, hd, by show d + 1 ≤ κ'; omega, trivial⟩, fun i i1 i2 => ?_⟩
  have pr := hP n κ
  beta_reduce at pr
  obtain ⟨G₀, g, u, q⟩ := h₁ n κ r0 r1 c0 c1 (pick i) (w i) c (N i) S w1 w2 v1 v2 hS (fun p p1 p2 => hw i p (feas_full.2 ⟨⟨i1, i2⟩, p1, p2⟩)) hc
    (fun j q q' j1 j2 q1 q2 q3 => hp i j q q' i1 i2 j1 j2 q1 q2 q3)
  have q' := OldRow.baseMono (κ' := κ') q (by omega)
  obtain ⟨⟨s1, s2⟩, -⟩ := h₂ n _ _ _ _ _ _ _ _ q' w2 v2
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, _, _, _, _, _, q', ?_, ?_, ⟨by omega, low_solo ⟨rfl, rfl, rfl, rfl⟩ q' (fun _ _ => ⟨rfl, rfl, rfl⟩) (fun p a b => y3 i p i1 i2 a b) y4, ⟨⟨y2.1.1.trans (by push_cast; omega), y2.1.2.trans (by push_cast; omega)⟩, y2.2.1.trans (by push_cast; omega), y2.2.2.trans (by push_cast; omega)⟩, fun p a b => (y3 i p i1 i2 a b).trans (by push_cast; omega), fun p z f => (y4 p z f).trans (by push_cast; omega)⟩⟩
  · have e : (K.cur i).val = (Dual.start (K.base i)).val := by
      simp only [Cel.cur, val_bind]
      rw [show (K.got.getT K.d (i - K.i₀).toNat).val = none from Dic.getT_nil _ _]
    rw [e]
    exact ⟨_, s1⟩
  · have e : (K.cur i).cost = (d + 1) + (Dual.start (K.base i)).cost := by
      simp only [Cel.cur, cost_bind, Dic.getT_cost_eq]
      rw [show (K.got.getT K.d (i - K.i₀).toNat).val = none from Dic.getT_nil _ _]
    rw [e]
    have : (Dual.start (K.base i)).cost ≤ P₂.unit n 0 := s2
    omega

/-- **lem:cold-desk (a), as a cell.** -/
theorem cel_ord : ∃ P : Price, ∀ (n κ d Y : ℕ) (Z : List Point) (a b Ω : ℤ) (t : Pass.Term) (i₀ i₁ : ℤ) (rows : List ℤ) (F : Mat) (f r : Entry), Sorted Z → (Z.map Prod.snd).Nodup → a ≤ b → 1 ≤ Ω →
    t.X₀ ≤ t.X₁ → t.X₀ ≤ t.C₀ → t.C₀ ≤ t.C₁ → t.X₁ ≤ t.C₁ → t.C₁ - t.X₀ ≤ n → i₁ - i₀ < 2 ^ d → i₁ - i₀ ≤ n → RowsOf Z t.X₀ t.X₁ rows →
    Profiles i₀ i₁ t.X₀ t.X₁ Ω F → f.Reads (full i₀ i₁ t.X₀ t.X₁) F κ → r.Reads (full t.X₀ t.X₁ t.C₀ t.C₁) (transfer Z a b Ω) κ →
    1 ≤ Y → (|t.X₀| ≤ Y ∧ |t.X₁| ≤ Y) ∧ |t.C₀| ≤ Y ∧ |t.C₁| ≤ Y → (∀ i p, i₀ ≤ i → i ≤ i₁ → t.X₀ ≤ p → p ≤ t.X₁ → |F i p| ≤ Y) → (∀ x z, (full t.X₀ t.X₁ t.C₀ t.C₁).Feas x z → |transfer Z a b Ω x z| ≤ Y) →
    let K := coldCelT d t i₀ i₁ rows f r
    (K.val.i₀ = i₀ ∧ K.val.d = d) ∧ (∀ κ', P.unit n κ + d + 1 ≤ κ' → K.val.Fits n κ' (4 * Y) t.X₀ t.X₁ t.C₀ t.C₁ i₁ ∧ ∀ i, i₀ ≤ i → i ≤ i₁ → K.val.At κ' (4 * Y) t.X₀ t.X₁ t.C₀ t.C₁ i (F i) (transfer Z a b Ω)) ∧
      K.cost ≤ P.unit n κ * ((coldSpan Z t).length + 1) := by
  obtain ⟨P₁, h₁⟩ := shortSel
  obtain ⟨P₂, h₂⟩ := cel_cold
  obtain ⟨P, hP⟩ : DynLIS.CubeBlock.K3.Cheap fun n κ => P₂.unit n (P₁.unit n κ + 3 * κ + lg n * (2 * κ + 1) + 1) + P₁.unit n κ + 1 := by cheap
  refine ⟨P, fun n κ d Y Z a b Ω t i₀ i₁ rows F f r hZ hd hab hΩ x1 x2 c1 c2 n1 n2 n4 hR hF hf hr y1 y2 y3 y4 => ?_⟩
  have pr := hP n κ
  beta_reduce at pr
  have hn := span_few (Z := Z) hd n1
  set Z' := coldSpan Z t with eZ
  obtain ⟨e1, e2⟩ := edgesOf_spec hZ hd hn x1 c2 hR
  set B : Frame := ⟨i₀, i₁, t.X₀, t.X₁, t.C₁⟩ with eB
  set S := shortSrc f (fun _ => return t.X₀) r t.C₀ with eS
  set T := Tree.build S B (edgesOf rows).val with eT
  have sc : ∀ x z, t.X₀ ≤ x → x ≤ z → z ≤ t.C₁ → score Z' (a, x) (b, z) = transfer Z a b Ω x z := fun x z h1 h2 h3 => by
    rw [eZ, span_score (t := t) h1 h3]; unfold transfer; rw [if_pos h2]
  obtain ⟨g1, g2⟩ := h₁ n κ Z' a b t.C₀ B (weightMat ⟨i₀, i₁, t.X₀, t.X₁, t.C₀, t.C₁, d⟩ F) (fun _ => t.X₀) f (fun _ => return t.X₀) r (span_sorted hZ) (span_nodup hd) hab hn
    ⟨n4, x1, by show t.X₁ - t.X₀ ≤ n; omega, by show t.C₁ - max t.C₀ t.X₀ ≤ n; have := le_max_left t.C₀ t.X₀; omega⟩ (hF.names _ _ _) ⟨fun i z k => hf i z k, fun _ _ _ => ⟨rfl, Nat.zero_le _⟩⟩
    (fun x z k => by
      obtain ⟨⟨k1, k2⟩, k3⟩ := k
      have k3 : x ≤ z := k3.2
      obtain ⟨q1, q2⟩ := hr x z (feas_full.2 ⟨k1, k2⟩)
      exact ⟨q1.trans (sc x z k1.1 k3 k2.2).symm, q2⟩)
  have ev : (buildShort S B Z').val = T.val := by
    have e1 : (edgesOf rows).val = (BelowHalf.Sel.edges B.s0 B.s1 Z').val := e1
    simp only [buildShort, val_bind, e1, eT]
  have ec : T.cost ≤ (buildShort S B Z').cost := by
    have e1 : (edgesOf rows).val = (BelowHalf.Sel.edges B.s0 B.s1 Z').val := e1
    simp only [buildShort, cost_bind, e1, eT]; exact Nat.le_add_left _ _
  rw [ev] at g2
  set Λ := P₁.unit n κ + 3 * κ + lg n * (2 * κ + 1) + 1 with eΛ
  have pk : PickOk (steepPickT (fun i z s s' => T.val.read S B i z s s') (fun z => return z) f r) i₀ i₁ t.X₀ t.X₁ t.C₀ t.C₁ F (transfer Z a b Ω) Λ :=
    fun i z s s' i1 i2 z1 z2 s1 s2 s3 => by
      obtain ⟨q1, q2⟩ := (g2 i z s s' i1 i2 z2).1
      refine steepPick_spec (n := n) (g := fun x => F i x + transfer Z a b Ω x z) (y := z) s2 (by omega) ⟨rfl, Nat.zero_le _⟩ ⟨near_of q1 (fun x h1 h2 => ?_) (fun x h1 h2 h3 => ?_), q2⟩
        (fun x h1 h2 => scoreT_sum hf hr (feas_full.2 ⟨⟨i1, i2⟩, s1.trans h1, h2.trans s3⟩) (feas_full.2 ⟨⟨s1.trans h1, h2.trans s3⟩, z1, z2⟩)) (fun x x' h1 h2 h3 h4 => ?_)
      · exact ⟨fun k => k.2.2.2, fun k => ⟨feas_full.2 ⟨⟨i1, i2⟩, s1.trans h1, h2.trans s3⟩, ⟨⟨s1.trans h1, h2.trans s3⟩, z1, z2⟩, hab, k⟩⟩
      · show F i x + score Z' (a, x) (b, z) = _
        rw [sc x z (by omega) h3 z2]
      · have g := (hF.far ⟨i1, i2⟩ (s1.trans h1) x' h3 (h4.trans s3)).2
        unfold transfer
        rw [if_neg (by omega), if_neg (by omega)]
        have : -Ω * (x' - z) = -Ω * (x - z) - Ω * (x' - x) := by ring
        omega
  have cel := h₂ n Λ d Y i₀ i₁ t.X₀ t.X₁ t.C₀ t.C₁ F (transfer Z a b Ω) (steepPickT (fun i z s s' => T.val.read S B i z s s') (fun z => return z) f r) f r x1 (by omega) c1 (by omega) n2
    (steep_a_order hZ hd hΩ _ _ _ _ (p₀ := 0) (p₁ := 0) (mk := fun z => (b, z)) hab (marks_ends hab _ _)).1 (hf.mono (by omega)) (hr.mono (by omega))
    (fun i j q q' i1 i2 j1 j2 q1 q2 q3 => by obtain ⟨a1, -, a3⟩ := pk i j q q' i1 i2 j1 j2 q1 q2 q3; exact ⟨a1, a3⟩) y1 y2 y3 y4
  intro K
  have vK : K.val = ⟨i₀, d, fun i => soloBase (steepPickT (fun i z s s' => T.val.read S B i z s s') (fun z => return z) f r i) (f i) r t.X₀ t.X₁ t.C₀ t.C₁, .nil⟩ := by
    simp only [K, coldCelT, val_bind, val_pure]; rfl
  have cK : K.cost = (edgesOf rows).cost + T.cost := by simp only [K, coldCelT, cost_bind, cost_pure, add_zero]; rfl
  refine ⟨by rw [vK]; exact ⟨rfl, rfl⟩, fun κ' hκ => by rw [vK]; exact cel κ' (by omega), ?_⟩
  rw [cK]
  calc _ ≤ ((coldSpan Z t).length + 1) + P₁.unit n κ * ((coldSpan Z t).length + 1) := Nat.add_le_add e2 (ec.trans g1)
    _ = (1 + P₁.unit n κ) * ((coldSpan Z t).length + 1) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

end RangeLIS.Short
