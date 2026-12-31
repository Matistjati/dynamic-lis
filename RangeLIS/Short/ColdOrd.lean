import RangeLIS.Short.ColdSites

/-!
# The short proof, §12.6: lem:cold-desk (a), an ordinary term

"For an ordinary term we build the same one with the scores `T_f`: only the sites `x` for which `x+1` is the height of a point of the span, and the last site, are kept as rows …  For rows that are not feasible the sum falls weakly with the site, because the weights grow by at most `Ω` in a step."

The selector is `ShortSel` of the library.  A leaf (`X = Z`) is covered: the hypotheses are only `X₀ ≤ C₀`, `X₁ ≤ C₁`.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Steps
open RangeLIS.Curve
open WaveLIS
open RangeLIS.BelowHalf.Meet (Mat Rising)
open RangeLIS.BelowHalf.Store (Vec)
open RangeLIS.BelowHalf.Sel (shortSel shortSrc buildShort Tree Frame Right)
open OldRow (Old)
open Pass (Term mx)
open DynLIS.CubeOuter (Price lg)

/-- **lem:cold-desk (a)**, with a price in the form of the library. -/
theorem cold_ord : ∃ P : Price, ∀ (n κ d : ℕ) (Z : List Point) (a b Ω : ℤ) (t : Term) (i₀ i₁ : ℤ) (rows : List ℤ) (F : Mat) (f r : Entry), Sorted Z → (Z.map Prod.snd).Nodup → a ≤ b → 1 ≤ Ω →
    t.X₀ ≤ t.X₁ → t.X₀ ≤ t.C₀ → t.C₀ ≤ t.C₁ → t.X₁ ≤ t.C₁ → t.C₁ - t.X₀ ≤ n → t.X₁ - t.X₀ < 2 ^ d → d ≤ lg n + 1 → i₁ - i₀ ≤ n → (coldSpan Z t).length ≤ n → RowsOf Z t.X₀ t.X₁ rows →
    Profiles i₀ i₁ t.X₀ t.X₁ Ω F → f.Reads (full i₀ i₁ t.X₀ t.X₁) F κ → r.Reads (full t.X₀ t.X₁ t.C₀ t.C₁) (transfer Z a b Ω) κ →
    let K := coldOrdT d t i₀ i₁ rows f r
    (∃ I, K.val.Good t.X₀ t.X₁ t.C₀ t.C₁ i₀ i₁ F (transfer Z a b Ω) I (P.unit n κ)) ∧ K.cost ≤ P.unit n κ * ((coldSpan Z t).length + 1) := by
  obtain ⟨P₁, h₁⟩ := shortSel
  obtain ⟨P₂, h₂⟩ := siteOld_good
  obtain ⟨P, hP⟩ : DynLIS.CubeBlock.K3.Cheap fun n κ => P₂.unit n (P₁.unit n κ + 3 * κ + lg n * (2 * κ + 1) + 1) + P₁.unit n κ + 1 := by cheap
  refine ⟨P, fun n κ d Z a b Ω t i₀ i₁ rows F f r hZ hd hab hΩ x1 x2 c1 c2 n1 n2 n3 n4 hn hR hF hf hr => ?_⟩
  have pr := hP n κ
  beta_reduce at pr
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
  have pk : PickOk (steepPickT (fun i z s s' => T.val.read S B i z s s') (fun z => return z) f r) i₀ i₁ t.X₀ t.X₁ t.C₀ t.C₁ F (transfer Z a b Ω) (P₁.unit n κ + 3 * κ + lg n * (2 * κ + 1) + 1) :=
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
  obtain ⟨I, hI⟩ := h₂ n _ d _ i₀ i₁ t.X₀ t.X₁ t.C₀ t.C₁ F (transfer Z a b Ω) f r pk x1 (by omega) n2 n3 c1 (by omega) hF.ord (steep_a_order hZ hd hΩ _ _ _ _ (p₀ := 0) (p₁ := 0) (mk := fun z => (b, z)) hab (marks_ends hab _ _)).1
    (hf.mono (by omega)) (hr.mono (by omega))
  intro K
  have vK : K.val = siteOld (steepPickT (fun i z s s' => T.val.read S B i z s s') (fun z => return z) f r) d t.X₀ t.X₁ t.C₀ t.C₁ f r := by
    simp only [K, coldOrdT, val_bind, val_pure]; rfl
  have cK : K.cost = (edgesOf rows).cost + T.cost := by simp only [K, coldOrdT, cost_bind, cost_pure, add_zero]; rfl
  refine ⟨⟨I, ?_⟩, ?_⟩
  · rw [vK]
    exact ⟨fun i h1 h2 => ⟨fun s w G h hG j hj => by obtain ⟨a1, a2, a3, a4⟩ := (hI.live i h1 h2).ask s w G h hG j hj; exact ⟨a1, a2, a3, a4.trans (by omega)⟩,
      fun s w h up v v' => by obtain ⟨a1, a2⟩ := (hI.live i h1 h2).shift s w h up v v'; exact ⟨a1, a2.trans (by omega)⟩⟩, fun i h1 h2 => ⟨(hI.start i h1 h2).1, (hI.start i h1 h2).2.trans (by omega)⟩,
      fun i s h1 h2 h3 h4 => ⟨(hI.F i s h1 h2 h3 h4).1, (hI.F i s h1 h2 h3 h4).2.trans (by omega)⟩, fun s z h1 h2 h3 h4 => ⟨(hI.S s z h1 h2 h3 h4).1, (hI.S s z h1 h2 h3 h4).2.trans (by omega)⟩⟩
  · rw [cK]
    calc _ ≤ ((coldSpan Z t).length + 1) + P₁.unit n κ * ((coldSpan Z t).length + 1) := Nat.add_le_add e2 (ec.trans g1)
      _ = (1 + P₁.unit n κ) * ((coldSpan Z t).length + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

end RangeLIS.Short
