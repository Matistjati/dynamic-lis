import RangeLIS.Short.SweepTime
import RangeLIS.Short.SweepDrops
import RangeLIS.Short.SweepCongr

/-!
# Short proof: lem:sweep

**Paper:** `lem:sweep` (eq:sweep).  "Suppose that at the date of a save the high terms are dense, and that `dv`, the transfers of all ordinary terms and both legs of all pivots are read directly.  Let `ψ` be the number of terms and pivots in all `t` groups, with repetitions.  Then the desk of the low calculation is made, the scores `T(x,z)` of the low rectangle at this date are made directly readable, and they are described by at most `2V'` signed rectangles, in `≲ ψ + (1+t)(1+V')` time.  This does not depend on the number of starts."

| words of the text | here |
|---|---|
| "the desk … is made" | `Swept.group`: for each group the profiles at its entrance and, for each term, a right `TermDesk` |
| "`T(x,z)` … directly readable" | `Swept.last`: the profiles behind the last group; the exponent of its price does not depend on that of the given reads |
| "at most `2V'` signed rectangles" | `Swept.rects`: at most `2V' + 1`, since one rectangle with the value `F^t_{x₁}(x₁) = 0` is not left out |
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Steps
open RangeLIS.Curve hiding Term Place
open RangeLIS.Curve.Low (Ver Block Stair famReadT famGood groupsGood)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L pow_mono one_le_pow)
open DynLIS.CubeOuter (Price lg)
open Pass (Term)

/-- What a sweep has made: `a'` is the exponent of the desk, `a₀` that of the last profiles. -/
structure Swept (S : LowSt) (W : Truth) (I : Place) (Cd : CalcData) (μ : ℤ) (u V a₀ a' : ℕ) (G : ℕ → GView) : Prop where
  group : ∀ f < Cd.t, ∃ g, S.groups[f]? = some g ∧ (famReadT g.kept.store).Reads (full I.d μ I.d I.e) ((lowCalc W I Cd μ).F u f) (L W.n ^ a') ∧
    ∀ j τ, ((G (f + 1)).term j).val = some τ → ∃ E, (groupDesk W.n g τ.box).val = some E ∧ E.Good W (Cd.slab I (f + 1)) u I.d μ ((lowCalc W I Cd μ).F u f) (L W.n ^ a') τ
  last : (famReadT S.last).Reads (full I.d μ I.d I.e) ((lowCalc W I Cd μ).F u Cd.t) (L W.n ^ a₀)
  rects : S.rects.length ≤ 2 * V + 1 ∧ (∀ x ∈ S.rects, x.1.r₁ ≤ x.1.r₂ ∧ x.1.c₁ ≤ x.1.c₂) ∧ ∀ x z, I.d ≤ x → x ≤ μ → μ ≤ z → z ≤ I.e → rectSum S.rects x z = transAt W I u x z
  cold : S.cold = .nil

theorem groupDesk_cost (n : ℕ) (g : GroupKept) (t : Term) : (groupDesk n g t).cost ≤ 4 * L n + 2 := by
  have a := Dic.getT_cost (2 * L n) (corner n t) g.items.at_
  have b := Dic.getT_cost (2 * L n) (corner n t) g.terms
  have : (groupDesk n g t).cost = (Dic.getT (2 * L n) (corner n t) g.items.at_).cost + ((Dic.getT (2 * L n) (corner n t) g.terms).cost + 0) := by
    unfold groupDesk; simp only [cost_bind]; congr 2; split <;> rfl
  omega

/-- The place of a group is right. -/
theorem slab_ok {W : Truth} {I : Place} {C : CalcData} (hI : I.Ok W) (hc : C.CutsOk I) {f : ℕ} (hf : f < C.t) : (C.slab I (f + 1)).Ok W := by
  have up : ∀ k, k ≤ C.t → I.a ≤ C.cut k ∧ ∀ m, k + m ≤ C.t → C.cut k ≤ C.cut (k + m) := fun k => by
    have st : ∀ k m, k + m ≤ C.t → C.cut k ≤ C.cut (k + m) := fun k m => by
      induction m with
      | zero => intro _; exact le_rfl
      | succ m ih => intro h; exact (ih (by omega)).trans (hc.2.2 (k + m) (by omega))
    exact fun h => ⟨by have := st 0 k (by omega); rw [zero_add, hc.2.1.1] at this; exact this, st k⟩
  have a := (up f (by omega)).1
  have b := (up (f + 1) (by omega)).2 (C.t - (f + 1)) (by omega)
  rw [show f + 1 + (C.t - (f + 1)) = C.t by omega, hc.2.1.2] at b
  have s := hI.slab
  exact ⟨⟨by show 0 ≤ C.cut (f + 1 - 1); rw [Nat.add_sub_cancel]; omega, by show C.cut (f + 1 - 1) ≤ C.cut (f + 1); rw [Nat.add_sub_cancel]; exact hc.2.2 f hf, by show C.cut (f + 1) ≤ W.X; omega⟩, hI.labels, hI.birth⟩

set_option maxHeartbeats 1000000 in
/-- **lem:sweep.** -/
theorem lem_sweep : ∃ a₀, ∀ a, ∃ a', ∀ (b : ℕ) (W : Truth) (I : Place) (Cd : CalcData) (μ : ℤ) (u V : ℕ) (dv : ℤ → Steps ℤ) (G : ℕ → GView), W.Ok b → I.Ok W → Cd.CutsOk I → I.d < μ → μ ≤ I.e →
    ReadsAt (lowCalc W I Cd μ) W G u W.n (L W.n ^ a) → (∀ x, I.d ≤ x → x ≤ μ → (dv x).val = dividerAt W I μ u x ∧ (dv x).cost ≤ L W.n ^ a) → transAt W I u I.d I.e ≤ V →
      let r := lowSweepT W.n Cd.t I μ dv G
      Swept r.val W I Cd μ u V a₀ a' G ∧ r.cost ≤ L W.n ^ a' * (viewSum (lowCalc W I Cd μ) G + (1 + Cd.t) * (1 + V)) := by
  obtain ⟨Pd, hPd⟩ := sweepDesk_good
  refine ⟨famGood.1.c + famGood.1.e + 0 + 1, fun a => ?_⟩
  obtain ⟨e, hpre⟩ := pre_one a
  obtain ⟨e₂, hcol⟩ := term_cols a
  set a₀ := famGood.1.c + famGood.1.e + 0 + 1 with ha₀
  obtain ⟨g, hg⟩ : ∃ g, g = groupsGood.1.c + (2 * a + 5) * groupsGood.1.e + e + 1 := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = Pd.c + Pd.e + (a + g + 1) + 1 := ⟨_, rfl⟩
  refine ⟨a₀ + e + e₂ + p + 3 * a + g + 6, fun b W I Cd μ u V dv G hW hI hc h1 h2 hG hdv hV => ?_⟩
  have L6 := Text.six_le W.n
  have hμ : I.d < μ ∧ μ ≤ I.e := ⟨h1, h2⟩
  obtain ⟨r1, r2, r3⟩ := place_range hI
  have lgL := Text.lg_le_L W.n
  set P := preT W.n G Cd.t 1 with eP
  obtain ⟨p1, p2, p3⟩ := pre_spec (n := W.n) (G := G) Cd.t 1
  rw [← eP] at p1 p2 p3
  -- line 1 for each group
  have key : ∀ f, f < Cd.t → ∃ s, (preOneT W.n (G (f + 1))).cost ≤ L W.n ^ e * (1 + (G (f + 1)).psi) ∧ (∀ j τ, ((G (f + 1)).term j).val = some τ → (Dic.getT (2 * L W.n) (corner W.n τ.box) (preOneT W.n (G (f + 1))).val.terms).val = some (τ, (termColsT τ).val)) ∧
      Numbered W.n (2 * L W.n) (lg W.n) (G (f + 1)) (G (f + 1)).all.val (preOneT W.n (G (f + 1))).val.items s ∧
        (preOneT W.n (G (f + 1))).val.block.Good (blockI W (Cd.slab I (f + 1)) u (G (f + 1)) s) (blockCand W (Cd.slab I (f + 1)) u (G (f + 1)) s) (transAt W (Cd.slab I (f + 1)) u) I.d I.e (L W.n ^ e) (L W.n ^ (3 * a)) (blockR W (G (f + 1)) s) W.n ∧
        (∀ k j τ q, IsItem W (G (f + 1)) s k j τ q → k < (preOneT W.n (G (f + 1))).val.block.N ∧ ((preOneT W.n (G (f + 1))).val.block.term k).x₀ = τ.box.X₀) ∧
        (preOneT W.n (G (f + 1))).val.block.N ≤ many W.n a ∧ (preOneT W.n (G (f + 1))).val.block.weight (blockR W (G (f + 1)) s) ≤ L W.n ^ e * (G (f + 1)).psi := fun f hf => by
    obtain ⟨D, κ, cφ, cρ, fin, src, hV', -⟩ := hG (f + 1) (by omega) hf
    obtain ⟨x1, x2, s, x3, x4, x5, x6, x7⟩ := hpre b W (Cd.slab I (f + 1)) u D κ cφ cρ fin (G (f + 1)) src _ hW (slab_ok hI hc hf) hV'
    exact ⟨s, x1, x2, x3, x4, x5, x6, x7⟩
  choose! s hs using key
  have Pf : ∀ f (hf : f < P.val.length), P.val[f] = (preOneT W.n (G (f + 1))).val := fun f hf => by
    have := p2 f (by omega)
    rw [List.getElem?_eq_getElem hf, show 1 + f = f + 1 by ring] at this
    exact Option.some.inj this
  set Bl := P.val.map Pre.block with eBl
  have lB : Bl.length = Cd.t := by rw [eBl, List.length_map, p1]
  have Bf : ∀ f (hf : f < Bl.length), Bl[f] = (preOneT W.n (G (f + 1))).val.block := fun f hf => by
    simp only [eBl, List.getElem_map]; rw [Pf f (by omega)]
  -- line 2
  have hq := Low.divider_ok (I.file W u) (Cd.cut 0) (Cd.cut Cd.t) μ
  obtain ⟨d1, d2⟩ := drops_of (n := W.n) (V := V) hμ hq (Low.divider_end _ _ _ le_rfl) (dv := dv) (ω := L W.n ^ a) (fun x x1 x2 => by
      obtain ⟨y1, y2⟩ := hdv x x1 x2; exact ⟨y1.trans (divider_eq (C := Cd) hW hc hμ x1).symm, y2⟩) (by omega) (by
      have := divider_eq (u := u) (C := Cd) hW hc hμ (le_refl I.d)
      refine (show _ = _ from this).le.trans ?_
      have low := low_total hW hc hμ hV (f := Cd.t) le_rfl
      unfold dividerAt; rw [min_eq_left h1.le]
      have t0 := low_last (u := u) hW hc hμ (i := I.d) (z := μ) ⟨le_rfl, h1.le⟩ ⟨le_rfl, h2⟩
      have up := low_shaped (u := u) hW hc hμ (f := Cd.t) le_rfl
      have t1 := low_last (u := u) hW hc hμ (i := I.d) (z := I.e) ⟨le_rfl, h1.le⟩ ⟨h2, le_rfl⟩
      have mono := OldMono up.steps (x := μ) (y := I.e) h1.le h2 le_rfl
      rw [t0, t1] at mono
      exact mono.trans hV)
  set E := dropsOfT I.d μ dv with eE
  -- lines 3 to 7
  obtain ⟨f1, f2, f3, f4⟩ := groupsGood.2 Ver (many W.n a) (L W.n ^ e) (L W.n ^ (3 * a)) V I.d μ I.d I.e W.n (fun i => (lowRect W I Cd μ u).q false i ≠ (lowRect W I Cd μ u).q false (i - 1)) Bl
    (fun k => blockI W (Cd.slab I (k + 1)) u (G (k + 1)) (s k)) (fun k => blockCand W (Cd.slab I (k + 1)) u (G (k + 1)) (s k)) (fun k => transAt W (Cd.slab I (k + 1)) u) (fun k => lowF W I Cd μ u k) (fun k => blockR W (G (k + 1)) (s k)) E.val
    h1.le (by have := le_many W.n a; omega) (by omega) (by have := le_many W.n a; omega) (fun k hk => by
      obtain ⟨-, -, -, y4, -, y6, -⟩ := hs k (by omega)
      rw [Bf k hk]; exact ⟨y6, y4⟩)
    ⟨d1.rises, d1.drops, d1.names, fun i x i1 i2 x1 x2 => (Low.empty_prefix (Z := lowRect W I Cd μ u) false x1).trans (d1.val i x i1 i2 x1 x2)⟩
    (fun k hk => ⟨low_shaped hW hc hμ (by omega), low_total hW hc hμ hV (by omega)⟩) (low_drops hW hc hμ hV)
    (fun k hk i j i1 i2 j1 j2 => low_next hW hc hμ (by omega) ⟨i1, i2⟩ ⟨j1, j2⟩) (fun k hk i x y _ _ x1 x2 y1 y2 => low_spread hI i ⟨x1, x2⟩ ⟨y1, y2⟩)
  set R := Low.groupsT I.d μ I.d I.e Bl E.val with eR
  rw [lB] at f1
  -- the last profiles and the rectangles
  obtain ⟨g1, g2⟩ := famGood.2 W.n I.d μ I.d I.e _ _ R.val.2 h1.le (by omega) (by omega) (by omega) f1
  obtain ⟨c1, c2, c3, c4⟩ := Low.cross_spec h1.le h2 f1
  obtain ⟨k1, k2⟩ := keep_spec P.val R.val.1
  have up : ∀ {x y}, x ≤ y → L W.n ^ x ≤ L W.n ^ y := fun h => pow_mono _ h
  have F0 : famGood.1.unit W.n 0 ≤ L W.n ^ a₀ := Text.unit_le (a := 0) famGood.1 lgL (Nat.zero_le _)
  have G0 : groupsGood.1.unit (many W.n a) 0 ≤ L W.n ^ g := by rw [hg]; exact unit_pow _ (lg_many _ _) (Nat.zero_le _)
  have G1 : groupsGood.1.unit (many W.n a) (L W.n ^ e) ≤ L W.n ^ g := by rw [hg]; exact unit_pow _ (lg_many _ _) le_rfl
  have fam : ∀ f ≤ Cd.t, ∀ i x, I.d ≤ i → i ≤ μ → I.d ≤ x → x ≤ I.e → lowF W I Cd μ u f i x = (lowCalc W I Cd μ).F u f i x := fun f hf i x i1 i2 x1 x2 => (sweep_fam hW hI hc hμ hf ⟨i1, i2⟩ ⟨x1, x2⟩).symm
  intro r
  have rv : r.val = ⟨(keepT P.val R.val.1).val.toArray, (Low.famT I.d μ I.d I.e R.val.2).val, (Low.crossT I.d μ I.e R.val.2).val, .nil⟩ := rfl
  have rc : r.cost = P.cost + (E.cost + ((P.val.length + 1) + (R.cost + ((Low.famT I.d μ I.d I.e R.val.2).cost + ((Low.crossT I.d μ I.e R.val.2).cost + ((keepT P.val R.val.1).cost + 0)))))) := rfl
  refine ⟨⟨fun f hf => ?_, fun i x hx => ?_, ⟨by rw [rv]; dsimp only; omega, by rw [rv]; exact c1, fun x z x1 x2 z1 z2 => ?_⟩, by rw [rv]⟩, ?_⟩
  · obtain ⟨K, K1, K2⟩ := f3 f (by omega)
    obtain ⟨-, y2, y3, -, y5, -, -⟩ := hs f hf
    rw [Bf f (by omega)] at K2
    refine ⟨⟨(preOneT W.n (G (f + 1))).val.items, (preOneT W.n (G (f + 1))).val.terms, K⟩, ?_, fun i x hx => ?_, fun j τ hj => ?_⟩
    · rw [rv, List.getElem?_toArray]
      exact k1 f _ K (by rw [p2 f hf, show 1 + f = f + 1 by ring]) K1
    · obtain ⟨⟨i1, i2⟩, x1, x2⟩ := feas_full.1 hx
      have := K2.store i x hx
      exact ⟨this.1.trans (fam f hf.le i x i1 i2 x1 x2), this.2.trans (G0.trans (up (by omega)))⟩
    · obtain ⟨D, κ, cφ, cρ, fin, src, hV', -⟩ := hG (f + 1) (by omega) hf
      have t := (hV'.term j).2.2 τ hj
      have jin : j ∈ (G (f + 1)).all.val := (hV'.term j).2.1.2 (by rw [hj]; simp)
      obtain ⟨-, cl⟩ := hcol b W (Cd.slab I (f + 1)) u D κ cφ cρ fin τ hW (slab_ok hI hc hf) t
      have good := hPd b W (Cd.slab I (f + 1)) u D (L W.n ^ a) κ cφ cρ W.n (groupsGood.1.unit (many W.n a) 0) (L W.n ^ e₂) fin (G (f + 1)) src _ hW (slab_ok hI hc hf) (one_le_pow _ _) le_rfl hV'
        _ _ (s f) K (lowF W I Cd μ u f) I.d μ y3 y5 K2 j τ (termColsT τ).val hj fun ls els => ⟨by
          unfold termColsT; rw [els]; simp only [(layerCols_val τ.box ls).1, List.length_map], fun q l hq hl => cl ls els q l hq hl⟩
      refine ⟨_, ?_, good.congr ?_ fun i x i1 i2 x1 x2 => fam f hf.le i x i1 i2 ?_ ?_⟩
      · simp only [groupDesk, val_bind, y3.find j jin τ hj, y2 j τ hj, val_pure]
      · have q1 : L W.n ^ a + groupsGood.1.unit (many W.n a) 0 ≤ L W.n ^ (a + g + 1) := two_pows le_rfl G0 le_rfl
        have q2 := Text.unit_le Pd lgL q1
        rw [← hp] at q2
        exact two_pows q2 le_rfl (by omega)
      · exact t.box.1.x₀.trans x1
      · exact x2.trans t.box.1.x₁
  · obtain ⟨⟨i1, i2⟩, x1, x2⟩ := feas_full.1 hx
    have := g1 i x hx
    exact ⟨this.1.trans (fam Cd.t le_rfl i x i1 i2 x1 x2), this.2.trans F0⟩
  · rw [rv]; dsimp only
    rw [c3 x z x1 x2 z1 z2]; exact low_last hW hc hμ ⟨x1, x2⟩ ⟨z1, z2⟩
  · have t1 : ∀ f < Cd.t, (preOneT W.n (G (1 + f))).cost ≤ L W.n ^ e * (1 + (G (f + 1)).psi) := fun f hf => by
      rw [Nat.add_comm 1 f]; exact (hs f hf).1
    have t2 : ∀ k (h : k < Bl.length), Bl[k].weight (blockR W (G (k + 1)) (s k)) ≤ L W.n ^ e * (G (k + 1)).psi := fun k hk => by
      rw [Bf k hk]; exact (hs k (lB ▸ hk)).2.2.2.2.2.2
    have t3 := g2.trans (Nat.mul_le_mul_right (R.val.2.size + 1) F0)
    have t4 : a₀ + e + 3 * a + g + 6 ≤ a₀ + e + e₂ + p + 3 * a + g + 6 := by omega
    clear hs k1 f3 c3 c1 g1 f1 d1 Pf p2 rv up fam hcol hPd hpre hG hdv Bf
    clear_value r R E Bl P a₀
    exact sweep_time (I := I) (μ := μ) (w := fun k => blockR W (G (k + 1)) (s k)) lgL rc p3 t1 d2 p1 f4 G1 lB t2 t3 c4 f2 k2 t4

end RangeLIS.Short
