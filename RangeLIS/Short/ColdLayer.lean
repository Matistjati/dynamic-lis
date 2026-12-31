import RangeLIS.Short.ColdSites
import RangeLIS.CubeBlock.GridExt

/-!
# The short proof, §12.6: lem:cold-desk (b), the two live maxima of a layer

"All pivots have heights above the first site of `Ξ`, so each has a feasible site, and `w_i` is the weight in lem:cold, for inputs with all sites of `Ξ`.  The second selector there answers for the feasible rows `p₂ ≤ z`.  For the others the score is `-Ω p₂ + Ω z`."

| text | here |
|---|---|
| "`w_i` is the weight in lem:cold": the infeasible sites change nothing | `first_prod` |
| "So their order does not depend on `z`, and lem:shared with the scores `-Ω p₂` and a single column gives a selector" | not needed: `firstMax_step`: a higher pivot has at most `Ω` more for each height, so `w_i(p) - Ω p₂` falls weakly with `p`, and the **first** infeasible pivot is best |
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Steps
open RangeLIS.Curve
open WaveLIS
open RangeLIS.BelowHalf (Dual.liveGood)
open RangeLIS.BelowHalf.Meet (Mat Rising)
open RangeLIS.BelowHalf.Store (Vec)
open RangeLIS.BelowHalf.Ord (PMat IsProd exists_prod)
open RangeLIS.BelowHalf.Sel (Marks legSel legSrc legA legB buildLegs Two Frame2 Right)
open OldRow (Old)
open Pass (Term mx le_mx mx_le)
open DynLIS.CubeOuter (Price lg)

variable {Z : List Point} {t : Term} {a b Ω W i₀ i₁ : ℤ} {mk : ℤ → Point} {F : Mat}

/-- A higher pivot has at most `Ω` more for each height. -/
theorem legFirst_step (hZ : Sorted Z) (hd : (Z.map Prod.snd).Nodup) (hΩ : 1 ≤ Ω) (hm : Marks a b 1 W mk) {p p' : ℤ} (h1 : 1 ≤ p) (h2 : p ≤ p') (h3 : p' ≤ W) (x : ℤ) :
    legFirst Z a mk Ω x p' ≤ legFirst Z a mk Ω x p + Ω * ((mk p').2 - (mk p).2) := by
  have nw := hm.nw p p' ⟨h1, h2.trans h3⟩ ⟨h1.trans h2, h3⟩ h2
  have n1 : (mk p').1 ≤ (mk p).1 := nw.1
  have n2 : (mk p).2 ≤ (mk p').2 := nw.2
  unfold legFirst
  by_cases c : x ≤ (mk p).2
  · rw [if_pos c, if_pos (c.trans n2)]
    have e1 : score Z (a, x) (mk p') ≤ score Z (a, x) ((mk p).1, (mk p').2) := DynLIS.CubeBlock.K1.score_mono hZ fun z _ d1 d2 => ⟨d1, d2.1.trans n1, d2.2⟩
    have e2 := up_near hZ hd (mk p).1 n2 (a, x)
    have e3 : (((mk p).1, (mk p).2) : Point) = mk p := rfl
    rw [e3] at e2
    nlinarith
  · rw [if_neg c]
    by_cases c' : x ≤ (mk p').2
    · rw [if_pos c']
      have := score_heights hZ hd (u := (a, x)) (v := mk p') c'
      have : score Z (a, x) (mk p') ≤ (mk p').2 - x := this
      nlinarith
    · rw [if_neg c']; nlinarith

theorem firstMax_step (hZ : Sorted Z) (hd : (Z.map Prod.snd).Nodup) (hΩ : 1 ≤ Ω) (hm : Marks a b 1 W mk) (hX : t.X₀ ≤ t.X₁) {p p' : ℤ} (h1 : 1 ≤ p) (h2 : p ≤ p') (h3 : p' ≤ W) (i : ℤ) :
    firstMax t F (legFirst Z a mk Ω) i p' ≤ firstMax t F (legFirst Z a mk Ω) i p + Ω * ((mk p').2 - (mk p).2) :=
  mx_le hX fun y y1 y2 => by
    have := legFirst_step hZ hd hΩ hm h1 h2 h3 y
    have := le_mx (fun x => F i x + legFirst Z a mk Ω x p) y1 y2
    unfold firstMax; beta_reduce at this ⊢; omega

/-- The product of what is feasible is the whole maximum. -/
theorem first_prod (hF : Profiles i₀ i₁ t.X₀ t.X₁ Ω F) (hm : Marks a b 1 W mk) {p : ℤ} (hp : 1 ≤ p ∧ p ≤ W) (low : t.X₀ ≤ (mk p).2) (hZ : Sorted Z) (hX : t.X₀ ≤ t.X₁) {i : ℤ} (hi : i₀ ≤ i ∧ i ≤ i₁) (n1 : (mk p).2 ≤ t.C₁) {d : ℕ} {C : PMat}
    (hC : IsProd (weightMat ⟨i₀, i₁, t.X₀, t.X₁, 1, W, d⟩ F) (legA (coldSpan Z t) a t.X₀ t.X₁ 1 W mk) C) : C.ok i p ∧ C.val i p = firstMax t F (legFirst Z a mk Ω) i p := by
  have ok : ∀ y, t.X₀ ≤ y → y ≤ t.X₁ → y ≤ (mk p).2 → (weightMat ⟨i₀, i₁, t.X₀, t.X₁, 1, W, d⟩ F).ok i y ∧ (legA (coldSpan Z t) a t.X₀ t.X₁ 1 W mk).ok y p := fun y y1 y2 y3 =>
    ⟨feas_full.2 ⟨hi, y1, y2⟩, ⟨⟨y1, y2⟩, hp⟩, (hm.col p hp.1 hp.2).1, y3⟩
  have sc : ∀ y, t.X₀ ≤ y → y ≤ (mk p).2 → score (coldSpan Z t) (a, y) (mk p) = legFirst Z a mk Ω y p := fun y y1 y2 => by
    rw [span_score (t := t) y1 n1]; unfold legFirst; rw [if_pos y2]
  have o : C.ok i p := (hC i p).1.2 ⟨t.X₀, ok t.X₀ le_rfl hX low⟩
  obtain ⟨z, ⟨z1, z2⟩, z3⟩ := (hC i p).2 o
  refine ⟨o, ?_⟩
  obtain ⟨⟨z4, z5⟩, z6⟩ : (t.X₀ ≤ z ∧ z ≤ t.X₁) ∧ z ≤ (mk p).2 := ⟨z1.2.1.1, z1.2.2.2⟩
  have ez : F i z + legFirst Z a mk Ω z p = C.val i p := by rw [← sc z z4 z6]; exact z3
  have up : ∀ y, t.X₀ ≤ y → y ≤ t.X₁ → y ≤ (mk p).2 → F i y + legFirst Z a mk Ω y p ≤ C.val i p := fun y y1 y2 y3 => by
    rw [← ez, ← sc y y1 y3, ← sc z z4 z6]; exact z2 y (ok y y1 y2 y3)
  refine le_antisymm ?_ (mx_le hX fun y y1 y2 => ?_)
  · rw [← ez]; exact le_mx (fun x => F i x + legFirst Z a mk Ω x p) z4 z5
  · by_cases c : y ≤ (mk p).2
    · exact up y y1 y2 c
    · have u := up (mk p).2 low (by omega) le_rfl
      have g := (hF.far hi low y (by omega) y2).2
      have pos := score_pos Z (a, (mk p).2) (mk p)
      have e : legFirst Z a mk Ω (mk p).2 p = score Z (a, (mk p).2) (mk p) := by unfold legFirst; rw [if_pos le_rfl]
      have e' : legFirst Z a mk Ω y p = -Ω * (y - (mk p).2) := by unfold legFirst; rw [if_neg c]
      have : -Ω * (y - (mk p).2) = -(Ω * (y - (mk p).2)) := by ring
      rw [e']; rw [e] at u; omega

/-- **The selectors of a layer**: the best sites and the best pivots for the first weights, for all names. -/
theorem layer_picks : ∃ P : Price, ∀ (n κ d : ℕ) (Z : List Point) (a b Ω : ℤ) (t : Term) (i₀ i₁ W : ℤ) (mk : ℤ → Point) (rows : List ℤ) (h : ℤ → Steps ℤ) (F : Mat) (f r c : Entry), Sorted Z → (Z.map Prod.snd).Nodup → 1 ≤ Ω →
    Marks a b 1 W mk → (∀ p, 1 ≤ p → p ≤ W → t.X₀ ≤ (mk p).2 ∧ (mk p).2 ≤ t.C₁) → (∀ p, 1 ≤ p → p ≤ W → (h p).val = (mk p).2 ∧ (h p).cost ≤ κ) → 1 ≤ W → W ≤ n →
    t.X₀ ≤ t.X₁ → t.X₀ ≤ t.C₀ → t.C₀ ≤ t.C₁ → t.X₁ ≤ t.C₁ → t.C₁ - t.X₀ ≤ n → i₁ - i₀ ≤ n → (coldSpan Z t).length ≤ n → RowsOf Z t.X₀ t.X₁ rows →
    Profiles i₀ i₁ t.X₀ t.X₁ Ω F → f.Reads (full i₀ i₁ t.X₀ t.X₁) F κ → r.Reads (full t.X₀ t.X₁ 1 W) (legFirst Z a mk Ω) κ → c.Reads (full 1 W t.C₀ t.C₁) (legSecond Z b mk Ω) κ →
    let S := legSrc f (fun _ => return t.X₀) r c h 1 W t.C₀
    let B : Frame2 := ⟨i₀, i₁, t.X₀, t.X₁, 1, W, t.C₁⟩
    let T := Two.build S B (edgesOf rows).val
    let pick := steepPickT (fun i p s s' => T.val.one.read S.src1 B.one i p s s') h f r
    let w := coldFirstT pick t f r
    T.cost ≤ P.unit n κ * ((coldSpan Z t).length + W.toNat + 1) ∧ PickOk pick i₀ i₁ t.X₀ t.X₁ 1 W F (legFirst Z a mk Ω) (P.unit n κ) ∧ w.Reads (full i₀ i₁ 1 W) (firstMax t F (legFirst Z a mk Ω)) (P.unit n κ) ∧
      ∀ i j q q', i₀ ≤ i → i ≤ i₁ → t.C₀ ≤ j → j ≤ t.C₁ → 1 ≤ q → q ≤ q' → q' ≤ W → let r := pivotPickT (fun j q q' => T.val.two.read (S.src2 B T.val.one) B.two i j q q') h (w i) c j q q'
        IsLeast (Winners q q' fun p => firstMax t F (legFirst Z a mk Ω) i p + legSecond Z b mk Ω p j) r.val.1 ∧ r.cost ≤ P.unit n κ := by
  obtain ⟨P₁, h₁⟩ := legSel
  obtain ⟨P, hP⟩ : DynLIS.CubeBlock.K3.Cheap fun n κ => P₁.unit n κ + 2 * (P₁.unit n κ + 5 * κ + lg n * (2 * κ + 1) + 1) + lg n * (P₁.unit n κ + 5 * κ + lg n * (2 * κ + 1) + 1 + 1) + 1 := by cheap
  refine ⟨P, fun n κ d Z a b Ω t i₀ i₁ W mk rows h F f r c hZ hd hΩ hm hin hh w1 w2 x1 x2 c1 c2 n1 n4 hn hR hF hf hr hc => ?_⟩
  have pr := hP n κ
  beta_reduce at pr
  intro S B T pick w
  obtain ⟨e1, -⟩ := edgesOf_spec hZ hd hn x1 c2 hR
  have ht : ∀ p, 1 ≤ p → p ≤ W → t.X₀ ≤ (mk p).2 := fun p p1 p2 => (hin p p1 p2).1
  have ms : Marks a b B.p0 B.p1 mk := hm
  obtain ⟨C, hC⟩ := exists_prod (F := weightMat ⟨i₀, i₁, t.X₀, t.X₁, 1, W, d⟩ F) (M := legA (coldSpan Z t) a t.X₀ t.X₁ 1 W mk) (lo := t.X₀) (hi := t.X₁) fun i z k => (feas_full.1 k).2
  obtain ⟨D, hD⟩ := exists_prod (F := legA (coldSpan Z t) a t.X₀ t.X₁ 1 W mk) (M := legB (coldSpan Z t) b 1 W t.C₀ t.C₁ mk) (lo := 1) (hi := W) fun i z k => k.1.2
  have s1 : ∀ x p, t.X₀ ≤ x → 1 ≤ p → p ≤ W → x ≤ (mk p).2 → score (coldSpan Z t) (a, x) (mk p) = legFirst Z a mk Ω x p := fun x p h1 h2 h3 h4 => by
    rw [span_score (t := t) h1 (hin p h2 h3).2]; unfold legFirst; rw [if_pos h4]
  have s2 : ∀ p j, 1 ≤ p → p ≤ W → j ≤ t.C₁ → (mk p).2 ≤ j → score (coldSpan Z t) (mk p) (b, j) = legSecond Z b mk Ω p j := fun p j h2 h3 h1 h4 => by
    rw [span_score (t := t) (ht p h2 h3) h1]; unfold legSecond; rw [if_pos h4]
  obtain ⟨g1, ⟨g2, g3⟩, -⟩ := h₁ n κ (coldSpan Z t) a b t.C₀ B mk (weightMat ⟨i₀, i₁, t.X₀, t.X₁, 1, W, d⟩ F) (fun _ => t.X₀) f (fun _ => return t.X₀) r c h (span_sorted hZ) (span_nodup hd) hn ms
    ⟨n4, ⟨x1, by show t.X₁ - t.X₀ ≤ n; omega⟩, ⟨w1, by show W - 1 ≤ n; omega⟩, by show t.C₁ - t.C₀ ≤ n; omega⟩ (hF.names _ _ _) ⟨fun i z k => hf i z k, fun _ _ _ => ⟨rfl, Nat.zero_le _⟩⟩
    (fun x p k => by
      obtain ⟨⟨k1, k2⟩, k3⟩ := k
      obtain ⟨q1, q2⟩ := hr x p (feas_full.2 ⟨k1, k2⟩)
      exact ⟨q1.trans (s1 x p k1.1 k2.1 k2.2 k3.2).symm, q2⟩)
    (fun p j k => by
      obtain ⟨⟨k1, k2⟩, k3⟩ := k
      obtain ⟨q1, q2⟩ := hc p j (feas_full.2 ⟨k1, k2⟩)
      exact ⟨q1.trans (s2 p j k1.1 k1.2 k2.2 k3.2).symm, q2⟩)
    hh C D hC hD
  have ev : (buildLegs S B (coldSpan Z t)).val = T.val := by
    have e1 : (edgesOf rows).val = (BelowHalf.Sel.edges B.s0 B.s1 (coldSpan Z t)).val := e1
    simp only [buildLegs, val_bind, e1, T]
  have ec : T.cost ≤ (buildLegs S B (coldSpan Z t)).cost := by
    have e1 : (edgesOf rows).val = (BelowHalf.Sel.edges B.s0 B.s1 (coldSpan Z t)).val := e1
    simp only [buildLegs, cost_bind, e1, T]; exact Nat.le_add_left _ _
  rw [ev] at g2 g3
  set Λ := P₁.unit n κ + 3 * κ + lg n * (2 * κ + 1) + 1 with eΛ
  have pk : PickOk pick i₀ i₁ t.X₀ t.X₁ 1 W F (legFirst Z a mk Ω) Λ := fun i p s s' i1 i2 z1 z2 s1' s2' s3' => by
    obtain ⟨q1, q2⟩ := (g2 i p s s' i1 i2 z2).1
    refine steepPick_spec (n := n) (g := fun x => F i x + legFirst Z a mk Ω x p) (y := (mk p).2) s2' (by omega) (hh p z1 z2) ⟨near_of q1 (fun x h1 h2 => ?_) (fun x h1 h2 h3 => ?_), q2⟩
      (fun x h1 h2 => scoreT_sum hf hr (feas_full.2 ⟨⟨i1, i2⟩, s1'.trans h1, h2.trans s3'⟩) (feas_full.2 ⟨⟨s1'.trans h1, h2.trans s3'⟩, z1, z2⟩)) (fun x x' h1 h2 h3 h4 => ?_)
    · exact ⟨fun k => k.2.2.2, fun k => ⟨feas_full.2 ⟨⟨i1, i2⟩, s1'.trans h1, h2.trans s3'⟩, ⟨⟨s1'.trans h1, h2.trans s3'⟩, z1, z2⟩, (hm.col p z1 z2).1, k⟩⟩
    · show F i x + score (coldSpan Z t) (a, x) (mk p) = _
      rw [s1 x p (by omega) z1 z2 h3]
    · have g := (hF.far ⟨i1, i2⟩ (s1'.trans h1) x' h3 (h4.trans s3')).2
      unfold legFirst
      rw [if_neg (by omega), if_neg (by omega)]
      have : -Ω * (x' - (mk p).2) = -Ω * (x - (mk p).2) - Ω * (x' - x) := by ring
      omega
  have wr : w.Reads (full i₀ i₁ 1 W) (firstMax t F (legFirst Z a mk Ω)) (Λ + 2 * κ) := fun i p k => by
    obtain ⟨⟨i1, i2⟩, p1, p2⟩ := feas_full.1 k
    obtain ⟨⟨⟨q1, q2⟩, -⟩, -, q3⟩ := pk i p t.X₀ t.X₁ i1 i2 p1 p2 le_rfl x1 le_rfl
    obtain ⟨r1, r2⟩ := scoreT_sum hf hr (feas_full.2 ⟨⟨i1, i2⟩, q1⟩) (feas_full.2 ⟨q1, p1, p2⟩)
    simp only [w, coldFirstT, val_bind, cost_bind, r1]
    exact ⟨le_antisymm (le_mx (fun x => F i x + legFirst Z a mk Ω x p) q1.1 q1.2) (mx_le x1 fun y y1 y2 => q2 y y1 y2), by omega⟩
  refine ⟨?_, fun i p s s' a1 a2 a3 a4 a5 a6 a7 => ?_, fun i p k => ⟨(wr i p k).1, (wr i p k).2.trans (by omega)⟩, fun i j q q' i1 i2 j1 j2 q1 q2 q3 => ?_⟩
  · have e : (B.p1 - B.p0).toNat ≤ W.toNat := by show (W - 1).toNat ≤ _; omega
    calc _ ≤ P₁.unit n κ * ((coldSpan Z t).length + (B.p1 - B.p0).toNat + 1) := ec.trans g1
      _ ≤ _ := Nat.mul_le_mul (by omega) (by omega)
  · obtain ⟨b1, b2, b3⟩ := pk i p s s' a1 a2 a3 a4 a5 a6 a7
    exact ⟨b1, b2, b3.trans (by omega)⟩
  · obtain ⟨u1, u2⟩ := (g3 i j q q' i1 i2 j2).1
    have pC : ∀ p, 1 ≤ p → p ≤ W → C.ok i p ∧ C.val i p = firstMax t F (legFirst Z a mk Ω) i p := fun p p1 p2 => first_prod hF hm ⟨p1, p2⟩ (ht p p1 p2) hZ x1 ⟨i1, i2⟩ (hin p p1 p2).2 hC
    have key := pivotPick_spec (n := n) (κ := Λ + 2 * κ) (H := fun p => (mk p).2) (g := fun p => firstMax t F (legFirst Z a mk Ω) i p + legSecond Z b mk Ω p j) (h := h) (w := w i) (c := c) (j := j)
      (near := fun j q q' => T.val.two.read (S.src2 B T.val.one) B.two i j q q') q2 (by omega) (fun p p1 p2 => ⟨(hh p (by omega) (by omega)).1, (hh p (by omega) (by omega)).2.trans (by omega)⟩)
      (fun p p' p1 p2 p3 => (hm.nw p p' ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ p2).2)
      ⟨near_of u1 (fun p p1 p2 => ⟨fun k => k.2.2.2, fun k => ⟨(pC p (by omega) (by omega)).1, ⟨⟨q1.trans p1, p2.trans q3⟩, j1, j2⟩, (hm.col p (by omega) (by omega)).2, k⟩⟩)
        (fun p p1 p2 p3 => by
          show C.val i p + score (coldSpan Z t) (mk p) (b, j) = _
          rw [(pC p (by omega) (by omega)).2, s2 p j (by omega) (by omega) j2 p3]), u2⟩
      (fun p p1 p2 => by
        obtain ⟨a1, a2⟩ := wr i p (feas_full.2 ⟨⟨i1, i2⟩, q1.trans p1, p2.trans q3⟩)
        obtain ⟨b1, b2⟩ := hc p j (feas_full.2 ⟨⟨q1.trans p1, p2.trans q3⟩, j1, j2⟩)
        exact ⟨by rw [a1, b1], a2, b2.trans (by omega)⟩)
      (fun p p' p1 p2 p3 p4 => by
        have st := firstMax_step (t := t) (F := F) hZ hd hΩ hm x1 (show 1 ≤ p by omega) p3 (show p' ≤ W by omega) i
        have up : (mk p).2 ≤ (mk p').2 := (hm.nw p p' ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ p3).2
        have e1 : legSecond Z b mk Ω p j = -Ω * ((mk p).2 - j) := by unfold legSecond; rw [if_neg (by omega)]
        have e2 : legSecond Z b mk Ω p' j = -Ω * ((mk p').2 - j) := by unfold legSecond; rw [if_neg (by omega)]
        beta_reduce
        rw [e1, e2]
        have : -Ω * ((mk p').2 - j) = -Ω * ((mk p).2 - j) - Ω * ((mk p').2 - (mk p).2) := by ring
        omega)
    refine ⟨key.1, key.2.trans ?_⟩
    have : lg n * (Λ + 2 * κ + 1) = lg n * (P₁.unit n κ + 5 * κ + lg n * (2 * κ + 1) + 1 + 1) := by congr 1; omega
    omega

end RangeLIS.Short
