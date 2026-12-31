import RangeLIS.Short.OldRowLive
import RangeLIS.Short.ColdOrd
import RangeLIS.Short.ColdLayer

/-!
# The short proof, §12.6: **`lem_cold_desk`** (lem:cold-desk)

"Let the profiles `F^{f-1}_i` at the present date be read directly for all names `i` with `f_i<f`.
(a) Let an ordinary term with `m_*` points in its span be read directly. After `≲ 1+m_*` time for preparation, the live maximum in (D2) is started for any name in `≲ 1` time.
(b) For a layer with `W` pivots of a high term with `m_*` points in its span, whose legs are read directly, `≲ 1+m_*+W` time is enough for (D3) and to start the two live maxima in (D2) for any name in `≲ 1` time."

| text | here |
|---|---|
| "all names `i` with `f_i < f`" | the names `i₀ … i₁`; **there can be none** (`i₁ < i₀`), then only the columns count |
| the profiles | `F`, with `Profiles` (def:calculation (ii), (iii)); direct reads `f` |
| a term, its points, its kept rows | `SpanOk`; `m_*` is `(coldSpan Z t).length` |
| "started for any name in `≲ 1`" | `Old.Good.start`, and `Old.Good.live` for all later changes |
| (D3) | `LayerDesk.Good.lo`, `.hi` |
| a layer without pivots | allowed: `W = 0` |
| `≲` | a power of `L n`; the exponent depends only on the exponent `e` of the given prices |
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Steps
open RangeLIS.Curve
open RangeLIS.Curve.Text (L one_le_pow pow_mono unit_le)
open WaveLIS
open RangeLIS.BelowHalf (Dual.liveGood Dual.Roots)
open RangeLIS.BelowHalf.Meet (Mat Rising Top)
open RangeLIS.BelowHalf.Store (Vec)
open RangeLIS.BelowHalf.Sel (Marks)
open OldRow (Old)
open Pass (Term mx le_mx mx_le)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (lg_le_of_lt)

/-- A term `X₀ … X₁` × `C₀ … C₁` (a leaf or not) with its kept rows; `n` bounds the heights. -/
structure SpanOk (n d : ℕ) (Z : List Point) (t : Term) (rows : List ℤ) : Prop where
  sites : t.X₀ ≤ t.X₁
  ends : t.C₀ ≤ t.C₁
  low : t.X₀ ≤ t.C₀
  high : t.X₁ ≤ t.C₁
  wide : t.C₁ - t.X₀ ≤ n
  deep : t.X₁ - t.X₀ < 2 ^ d ∧ d ≤ lg n + 1
  rows : RowsOf Z t.X₀ t.X₁ rows

theorem span_few {Z : List Point} {t : Term} {n : ℕ} (hd : (Z.map Prod.snd).Nodup) (h : t.C₁ - t.X₀ ≤ n) : (coldSpan Z t).length ≤ n := by
  have e : (coldSpan Z t).length = ((coldSpan Z t).map Prod.snd).toFinset.card := by rw [List.toFinset_card_of_nodup (span_nodup hd), List.length_map]
  have : ((coldSpan Z t).map Prod.snd).toFinset ⊆ Finset.Ioc t.X₀ t.C₁ := fun y hy => by
    obtain ⟨c, c1, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hy)
    exact Finset.mem_Ioc.2 (span_mem.1 c1).2
  have := Finset.card_le_card this
  rw [Int.card_Ioc] at this
  omega

theorem Picks.dear {p : ℤ → ℤ → Steps (ℤ × ℤ)} {G : ℤ → ℤ} {c c' : ℕ} {l r : ℤ} (h : Picks p G c l r) (k : c ≤ c') : Picks p G c' l r :=
  fun u v h1 h2 h3 => ⟨(h u v h1 h2 h3).1, (h u v h1 h2 h3).2.trans k⟩

/-- **The second live maximum starts in `≲ 1`**: the pivots are the rows. -/
theorem pivotOld_good : ∃ P : Price, ∀ (n κ : ℕ) (i₀ i₁ W C₀ C₁ : ℤ) (G C : Mat) (pick₂ : ℤ → Pick₂) (w c : Entry), 1 ≤ W → W ≤ n → C₀ ≤ C₁ → C₁ - C₀ ≤ n → Rising (full 1 W C₀ C₁) C →
    w.Reads (full i₀ i₁ 1 W) G κ → c.Reads (full 1 W C₀ C₁) C κ →
    (∀ i j q q', i₀ ≤ i → i ≤ i₁ → C₀ ≤ j → j ≤ C₁ → 1 ≤ q → q ≤ q' → q' ≤ W → IsLeast (Winners q q' fun p => G i p + C p j) (pick₂ i j q q').val.1 ∧ (pick₂ i j q q').cost ≤ κ) →
    ∃ I, (pivotOld pick₂ w c W C₀ C₁).Good 1 W C₀ C₁ i₀ i₁ G C I (P.unit n κ) := by
  obtain ⟨P₁, h₁⟩ := soloGood
  obtain ⟨P₂, h₂⟩ := Dual.liveGood
  obtain ⟨P, hP⟩ : DynLIS.CubeBlock.K3.Cheap fun n κ => P₂.unit n (P₁.unit n κ + κ) + P₂.unit n 0 + κ := by cheap
  refine ⟨P, fun n κ i₀ i₁ W C₀ C₁ G C pick₂ w c w1 w2 c1 c2 hC hw hc hp => ?_⟩
  have pr := hP n κ
  beta_reduce at pr
  have key : ∀ i, ∃ I : Dual.Roots → (ℤ → ℤ) → Prop, i₀ ≤ i → i ≤ i₁ → (live (soloBase (pick₂ i) (w i) c 1 W C₀ C₁) c).Good (full 1 W C₀ C₁) C (P₂.unit n (P₁.unit n κ + κ)) I ∧
      I (BelowHalf.Dual.start (soloBase (pick₂ i) (w i) c 1 W C₀ C₁)).val (G i) ∧ (BelowHalf.Dual.start (soloBase (pick₂ i) (w i) c 1 W C₀ C₁)).cost ≤ P₂.unit n 0 := fun i => by
    by_cases hi : i₀ ≤ i ∧ i ≤ i₁
    · obtain ⟨G₀, g, u, q⟩ := h₁ n κ 1 W C₀ C₁ (pick₂ i) (w i) c (G i) C w1 (by omega) c1 c2 hC (fun p p1 p2 => hw i p (feas_full.2 ⟨hi, p1, p2⟩)) hc
        (fun j q q' j1 j2 q1 q2 q3 => hp i j q q' hi.1 hi.2 j1 j2 q1 q2 q3)
      have q' : (soloBase (pick₂ i) (w i) c 1 W C₀ C₁).Good (P₁.unit n κ + κ) (full 1 W C₀ C₁) C (G i) G₀ g u :=
        { q with
          adm := fun z k => ⟨(q.adm z k).1, (q.adm z k).2.trans (Nat.le_add_right _ _)⟩
          coldB := Cold.Reads.mono' q.coldB (Nat.le_add_right _ _)
          coldG := Cold.Reads.mono' q.coldG (Nat.le_add_right _ _)
          coldU := Cold.Reads.mono' q.coldU (Nat.le_add_right _ _)
          coldZ := ⟨Cold.Reads.mono' q.coldZ.1 (Nat.le_add_right _ _), q.coldZ.2⟩ }
      obtain ⟨⟨s1, s2⟩, -⟩ := h₂ n _ _ _ _ _ _ _ _ q' (by show W - 1 ≤ n; omega) c2
      exact ⟨_, fun _ _ => ⟨live_solver h₂ q' (by show W - 1 ≤ n; omega) c2 (fun z x k => ⟨(hc z x k).1, (hc z x k).2.trans (by omega)⟩), ⟨_, s1⟩, s2⟩⟩
    · exact ⟨fun _ _ => True, fun h1 h2 => absurd ⟨h1, h2⟩ hi⟩
  choose I hI using key
  refine ⟨I, OldRow.Old.Good.mono (κ := P₂.unit n (P₁.unit n κ + κ) + P₂.unit n 0 + κ) ⟨fun i h1 h2 => ?_, fun i h1 h2 => ?_, fun i s h1 h2 h3 h4 => ?_, fun s z h1 h2 h3 h4 => ?_⟩ pr⟩
  · obtain ⟨g, -⟩ := hI i h1 h2
    exact ⟨fun s w G h hG j hj => by obtain ⟨a1, a2, a3, a4⟩ := g.ask s w G h hG j hj; exact ⟨a1, a2, a3, a4.trans (by omega)⟩,
      fun s w h up v v' => by obtain ⟨a1, a2⟩ := g.shift s w h up v v'; exact ⟨a1, a2.trans (by omega)⟩⟩
  · obtain ⟨-, g1, g2⟩ := hI i h1 h2
    exact ⟨g1, g2.trans (by omega)⟩
  · obtain ⟨g1, g2⟩ := hw i s (feas_full.2 ⟨⟨h1, h2⟩, h3, h4⟩)
    exact ⟨g1, g2.trans (by omega)⟩
  · obtain ⟨g1, g2⟩ := hc s z (feas_full.2 ⟨⟨h1, h2⟩, h3, h4⟩)
    exact ⟨g1, g2.trans (by omega)⟩

/-- Nothing is asked of a layer without pivots. -/
theorem blank_good {τ σ : Type} (s : τ) (s' : σ) {f : Entry} {t : Term} {W i₀ i₁ : ℤ} (hW : W < 1) {F : Mat} (A C : Mat) {κ : ℕ} (hf : f.Reads (full i₀ i₁ t.X₀ t.X₁) F κ) :
    (blankDesk s s' f).Good t W i₀ i₁ F A C (fun _ _ _ => True) (fun _ _ _ => True) κ where
  one := ⟨fun _ _ _ => ⟨fun _ _ _ _ _ j hj => absurd hj (by simp only [BelowHalf.Meet.Shape.Col, full]; omega), fun _ _ _ _ _ _ => ⟨trivial, Nat.zero_le _⟩⟩, fun _ _ _ => ⟨trivial, Nat.zero_le _⟩,
    fun i s h1 h2 h3 h4 => hf i s (feas_full.2 ⟨⟨h1, h2⟩, h3, h4⟩), fun _ _ _ _ _ _ => by omega⟩
  two := ⟨fun _ _ _ => ⟨fun _ _ _ _ hG j hj => by obtain ⟨p, k, -⟩ := hG.hit j hj; have := (feas_full.1 k).1; omega, fun _ _ _ _ _ _ => ⟨trivial, Nat.zero_le _⟩⟩, fun _ _ _ => ⟨trivial, Nat.zero_le _⟩,
    fun _ _ _ _ _ _ => by omega, fun _ _ _ _ _ _ => by omega⟩
  lo := fun _ _ _ _ _ _ _ => by omega
  hi := fun _ _ _ _ _ _ _ => by omega

/-- **lem:cold-desk (Cold start).**  For the family `F` on the names `i₀ … i₁` and a term `t` with its kept rows; `Z` are the points of the group at the date, `L n ^ e` the price of a direct read. -/
theorem lem_cold_desk (e : ℕ) : ∃ e', ∀ (n d : ℕ) (Z : List Point) (a b Ω : ℤ) (t : Term) (i₀ i₁ : ℤ) (rows : List ℤ) (F : Mat) (f : Entry), Sorted Z → (Z.map Prod.snd).Nodup → a ≤ b → 1 ≤ Ω → SpanOk n d Z t rows → i₁ - i₀ ≤ n →
    Profiles i₀ i₁ t.X₀ t.X₁ Ω F → f.Reads (full i₀ i₁ t.X₀ t.X₁) F (L n ^ e) →
    (∀ r : Entry, r.Reads (full t.X₀ t.X₁ t.C₀ t.C₁) (transfer Z a b Ω) (L n ^ e) →
      let K := coldOrdT d t i₀ i₁ rows f r
      (∃ I, K.val.Good t.X₀ t.X₁ t.C₀ t.C₁ i₀ i₁ F (transfer Z a b Ω) I (L n ^ e')) ∧ K.cost ≤ L n ^ e' * (1 + (coldSpan Z t).length)) ∧
    ∀ (W : ℕ) (mk : ℤ → Point) (h : ℤ → Steps ℤ) (r c : Entry), W ≤ n → Marks a b 1 W mk → (∀ p : ℤ, 1 ≤ p → p ≤ W → t.X₀ ≤ (mk p).2 ∧ (mk p).2 ≤ t.C₁) → (∀ p : ℤ, 1 ≤ p → p ≤ W → (h p).val = (mk p).2 ∧ (h p).cost ≤ L n ^ e) →
      r.Reads (full t.X₀ t.X₁ 1 W) (legFirst Z a mk Ω) (L n ^ e) → c.Reads (full 1 W t.C₀ t.C₁) (legSecond Z b mk Ω) (L n ^ e) →
      let K := coldLayerT d t i₀ i₁ W rows h f r c
      (∃ I₁ I₂, K.val.Good t W i₀ i₁ F (legFirst Z a mk Ω) (legSecond Z b mk Ω) I₁ I₂ (L n ^ e')) ∧ K.cost ≤ L n ^ e' * (1 + (coldSpan Z t).length + W) := by
  obtain ⟨P₁, h₁⟩ := cold_ord
  obtain ⟨P₂, h₂⟩ := layer_picks
  obtain ⟨P₃, h₃⟩ := siteOld_good
  obtain ⟨P₄, h₄⟩ := pivotOld_good
  obtain ⟨q, h₅⟩ := col_build e
  obtain ⟨P₆, h₆⟩ := BelowHalf.Store.vecGood
  -- the exponents
  obtain ⟨P, hP⟩ : DynLIS.CubeBlock.K3.Cheap fun n κ => P₁.unit n κ + P₂.unit n κ + P₃.unit n (P₂.unit n κ + κ) + P₄.unit n (P₂.unit n κ + κ) + 1 + 5 * P₆.unit 0 0 := by cheap
  refine ⟨P.c + P.e + e + 1 + q + 3, fun n d Z a b Ω t i₀ i₁ rows F f hZ hd hab hΩ hS hi hF hf => ?_⟩
  have pr := hP n (L n ^ e)
  beta_reduce at pr
  set κ := L n ^ e with eκ
  have lgL : lg n ≤ L n := lg_le_of_lt (by have := Text.lt_L n; omega)
  have uL : P.unit n κ ≤ L n ^ (P.c + P.e + e + 1) := unit_le P lgL le_rfl
  have L2 : 6 ≤ L n := Text.six_le n
  have top : P.unit n κ + 2 * L n ^ q ≤ L n ^ (P.c + P.e + e + 1 + q + 1) := by
    have a1 : L n ^ (P.c + P.e + e + 1) ≤ L n ^ (P.c + P.e + e + 1 + q) := pow_mono _ (by omega)
    have a2 : L n ^ q ≤ L n ^ (P.c + P.e + e + 1 + q) := pow_mono _ (by omega)
    rw [pow_succ (L n) (P.c + P.e + e + 1 + q)]
    nlinarith
  have big : P.unit n κ + 2 * L n ^ q ≤ L n ^ (P.c + P.e + e + 1 + q + 3) := top.trans (pow_mono _ (by omega))
  obtain ⟨x1, c1, x2, c2, n1, ⟨n2, n3⟩, hR⟩ := hS
  have hn := span_few (Z := Z) hd n1
  constructor
  · intro r hr K
    obtain ⟨⟨I, g1⟩, g2⟩ := h₁ n κ d Z a b Ω t i₀ i₁ rows F f r hZ hd hab hΩ x1 x2 c1 c2 n1 n2 n3 hi hn hR hF hf hr
    exact ⟨⟨I, g1.mono (by omega)⟩, g2.trans (Nat.mul_le_mul (by omega) (by omega))⟩
  · intro W mk h r c wn hm hin hh hr hc K
    by_cases w0 : (W : ℤ) < 1
    · have ek : K = (do
          let v ← Vec.start 0 0
          let R ← BelowHalf.Dual.start (soloBase (fun _ _ _ => return (0, 0)) (fun _ => return 0) c 1 1 0 0)
          return blankDesk (v, .nil) R f) := if_pos w0
      have v0 : ∀ x, (Vec.start x x).cost ≤ P₆.unit 0 0 := fun x => (h₆ 0 0 x x zeroCold _ le_rfl (by simp) zero_reads).1.2
      rw [ek]
      refine ⟨⟨_, _, blank_good _ _ w0 _ _ (hf.mono (pow_mono _ (by omega)))⟩, ?_⟩
      have := v0 0; have := v0 1
      simp only [BelowHalf.Dual.start, soloBase, cost_bind, cost_pure]
      calc _ ≤ L n ^ (P.c + P.e + e + 1 + q + 3) * 1 := by omega
        _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
    · have ek : K = _ := if_neg w0
      have w1 : (1 : ℤ) ≤ W := not_lt.1 w0
      have wn' : (W : ℤ) ≤ n := by exact_mod_cast wn
      obtain ⟨p1, p2, p3, p4⟩ := h₂ n κ d Z a b Ω t i₀ i₁ W mk rows h F f r c hZ hd hΩ hm hin hh w1 wn' x1 x2 c1 c2 n1 hi hn hR hF hf hr hc
      obtain ⟨-, o2, o3, -⟩ := steep_a_order hZ hd hΩ t.X₀ t.X₁ t.C₀ t.C₁ hab hm
      obtain ⟨I₁, g1⟩ := h₃ n (P₂.unit n κ + κ) d _ i₀ i₁ t.X₀ t.X₁ 1 W F (legFirst Z a mk Ω) f r
        (fun i p s s' a1 a2 a3 a4 a5 a6 a7 => by obtain ⟨b1, b2, b3⟩ := p2 i p s s' a1 a2 a3 a4 a5 a6 a7; exact ⟨b1, b2, b3.trans (Nat.le_add_right _ _)⟩)
        x1 (by omega) n2 n3 w1 (by omega) hF.ord o2 (hf.mono (Nat.le_add_left _ _)) (hr.mono (Nat.le_add_left _ _))
      obtain ⟨I₂, g2⟩ := h₄ n (P₂.unit n κ + κ) i₀ i₁ W t.C₀ t.C₁ (firstMax t F (legFirst Z a mk Ω)) (legSecond Z b mk Ω) _ _ c w1 wn' c1 (by omega) o3 (p3.mono (Nat.le_add_right _ _)) (hc.mono (Nat.le_add_left _ _))
        (fun i j q q' a1 a2 a3 a4 a5 a6 a7 => by obtain ⟨b1, b2⟩ := p4 i j q q' a1 a2 a3 a4 a5 a6 a7; exact ⟨b1, b2.trans (Nat.le_add_right _ _)⟩)
      have col := fun (z : ℤ) (z1 : t.C₀ ≤ z ∧ z ≤ t.C₁) => h₅ n t.X₀ t.X₁ 1 W z (legFirst Z a mk Ω) (fun p => legSecond Z b mk Ω p z) r (fun p => c p z) w1 (by omega) (by omega) o2
        (fun x p h1 h2 h3 h4 => hr x p (feas_full.2 ⟨⟨h1, h2⟩, h3, h4⟩)) fun p h1 h2 => hc p z (feas_full.2 ⟨⟨h1, h2⟩, z1⟩)
      obtain ⟨u1, u2⟩ := col t.C₀ ⟨le_rfl, c1⟩
      obtain ⟨v1, v2⟩ := col t.C₁ ⟨c1, le_rfl⟩
      obtain ⟨-, e2⟩ := edgesOf_spec hZ hd hn x1 c2 hR
      rw [ek]
      simp only [val_bind, cost_bind, val_pure, cost_pure, add_zero]
      refine ⟨⟨I₁, I₂, g1.mono (by omega), g2.mono (by omega), fun x h => (u2 x h.1 h.2).dear (by omega), fun x h => (v2 x h.1 h.2).dear (by omega)⟩, ?_⟩
      have u1' : (buildCol r (fun p => c p t.C₀) t.X₀ t.X₁ 1 W t.C₀).cost ≤ L n ^ q * (1 + W) := by zify; refine u1.trans (le_of_eq ?_); push_cast; ring
      have v1' : (buildCol r (fun p => c p t.C₁) t.X₀ t.X₁ 1 W t.C₁).cost ≤ L n ^ q * (1 + W) := by zify; refine v1.trans (le_of_eq ?_); push_cast; ring
      set m := (coldSpan Z t).length
      have s1 : L n ^ q * (1 + W) ≤ L n ^ q * (1 + m + W) := Nat.mul_le_mul_left _ (by omega)
      calc _ ≤ (m + 1) + (P₂.unit n κ * (m + (W : ℤ).toNat + 1) + (L n ^ q * (1 + m + W) + L n ^ q * (1 + m + W))) := Nat.add_le_add e2 (Nat.add_le_add p1 (Nat.add_le_add (u1'.trans s1) (v1'.trans s1)))
        _ ≤ (1 + P₂.unit n κ + 2 * L n ^ q) * (1 + m + W) := by
          have : m + (W : ℤ).toNat + 1 = 1 + m + W := by omega
          rw [this]
          have : (1 + P₂.unit n κ + 2 * L n ^ q) * (1 + m + W) = (1 + m + W) + (P₂.unit n κ * (1 + m + W) + (L n ^ q * (1 + m + W) + L n ^ q * (1 + m + W))) := by ring
          omega
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

end RangeLIS.Short
