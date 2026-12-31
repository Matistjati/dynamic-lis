import RangeLIS.Curve.OLife
import RangeLIS.Curve.TMild

/-!
# D5: `LowOk B lowTool`

**Paper:** `lem:low-step`.  `lowOk` belongs to `lem:low-step`.

`Cell`, `Fit`, `FitLo`, `Env` come from `Living`, `CellFacts`, `Stage.Ok` and the induction hypothesis; no number and no price is assumed.
`nnF`: a power of `n` above all sizes; `lowF`: the sum of all constants, a mild function of `n` and `K`, so one power `b` absorbs it.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Low

open Steps
open RangeLIS.Curve.Ind
open RangeLIS.BelowHalf.Meet (Shape Mat)
open RangeLIS.PaperText.Below (Ev bits)
open DynLIS.CubeOuter (Price lg)

/-! ### Events in the span -/

theorem sub_filter {W : Truth} {I : Ind.Place} {b : Box} (hb : I.d ≤ b.r₁ ∧ b.c₂ ≤ I.e) (w s t : ℕ) : (span I b w).own W s t = (I.own W s t).filter fun v => decide (b.Sees v.c.2) := by
  unfold Ind.Place.own
  rw [List.filter_filter]
  refine List.filter_congr fun v _ => ?_
  rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
  show (I.a < v.c.1 ∧ v.c.1 ≤ I.b ∧ b.r₁ < v.c.2 ∧ v.c.2 ≤ b.c₂) ↔ (b.r₁ < v.c.2 ∧ v.c.2 ≤ b.c₂) ∧ (I.a < v.c.1 ∧ v.c.1 ≤ I.b ∧ I.d < v.c.2 ∧ v.c.2 ≤ I.e)
  omega

theorem seen_len {W : Truth} {I : Ind.Place} {b : Box} (hb : I.d ≤ b.r₁ ∧ b.c₂ ≤ I.e) (w : ℕ) {s t : ℕ} (h : s ≤ t) : ∑ v ∈ Finset.Ico s t, I.seen W b v = ((span I b w).own W s t).length := by
  induction t, h using Nat.le_induction with
  | base =>
    have := congrArg List.length (Ind.Place.own_split (W := W) (I := span I b w) (le_refl s) (le_refl s))
    rw [List.length_append] at this
    rw [Finset.Ico_self, Finset.sum_empty]; omega
  | succ t h ih =>
    rw [Finset.sum_Ico_succ_top h, ih, Ind.Place.own_split h (Nat.le_succ t), List.length_append, sub_filter hb w t (t + 1)]; rfl

/-! ### The constants -/

/-- Above all sizes. -/
def nnF (B n : ℕ) : ℕ := n ^ 4 + 64 * (n + 2) + (n + n ^ B + 1) + (10 * n + 10)

noncomputable def kapF (B n : ℕ) : ℕ := openGood.1.unit (nnF B n) 0

/-- All constants together. -/
noncomputable def lowF (B n K : ℕ) : ℕ := readU (nnF B n) K (kapF B n) + grabU (nnF B n) K + lifeU (nnF B n) K + (ap (nnF B n) + tp (nnF B n) + kapF B n) + 25

theorem lg_nnF (B : ℕ) : Mild fun n _ => lg (nnF B n) := by unfold nnF; mild

theorem lowF_mild (B : ℕ) : Mild (lowF B) := by
  have l := lg_nnF B
  have t : Mild fun n _ => tp (nnF B n) := by unfold tp; mild
  have a : Mild fun n _ => ap (nnF B n) := by unfold ap; mild
  have k : Mild fun n _ => kapF B n := by unfold kapF; mild
  have o : Mild fun n K => openU (nnF B n) K := by unfold openU; mild
  have v : Mild fun n K => partV (nnF B n) K (kapF B n) := by unfold partV partU; mild
  have r : Mild fun n K => readU (nnF B n) K (kapF B n) := by unfold readU; mild
  have g : Mild fun n K => grabU (nnF B n) K := by unfold grabU; mild
  have b : Mild fun n _ => birthU (nnF B n) := by unfold birthU; mild
  have e : Mild fun n _ => evU (nnF B n) := by unfold evU; mild
  have w : Mild fun n K => lifeU (nnF B n) K := by unfold lifeU; mild
  have : Mild fun n K => readU (nnF B n) K (kapF B n) + grabU (nnF B n) K + lifeU (nnF B n) K + (ap (nnF B n) + tp (nnF B n) + kapF B n) + 25 := by mild
  exact this

/-! ### From the contract to the state -/

/-- The facts of one cell, from the hypotheses of `CellOk`. -/
theorem stand_of {A : Maker} {Y : Spec A} {B b : ℕ} {pr : Par} {st : Stage} {κ₀ K K₁ K' : ℕ} {W : Truth} {I : Ind.Place} {M : Meaning} {g : Gen} {dom : Box} {p u : ℕ} {pts : List WaveLIS.Point} {D v : ℕ} {shut : Bool}
    (hb : ∀ n K, 1 ≤ K → lowF B n K ≤ (2 * bits n) ^ b * K ^ b) (big : Big B b pr st κ₀ K₁ K') (le : K ≤ K₁) (kids : ∀ k, st.low = some k → Ind.Holds B pr (pr.num k.2) k κ₀ K A Y) (hW : W.Ok B) (hn : W.n = pr.n) (rank : I.Rank W pr st.top D)
    (L : Comp.Living W I st.N M g ⟨⟨st.N, W.seed, bits W.n, I⟩, dom, p, u, pts⟩ D v shut) (large : ¬ g.dom.Small) (cf : Comp.CellFacts W I st.N dom p u false) :
    (∃ M', ∃ h : Cell W I st.N dom p u v pts, ∃ f : Fit st.N M', ∃ _ : FitLo st.N M', Env Y W I dom (rowG W I st.N dom p pts false) (rowG W I st.N dom p pts true) (rowC W I st.N dom p pts false) (rowC W I st.N dom p pts true) M' u v (vb st.N p W.n) st.N.S κ₀ K) ∧
      (W.n ^ 4 ≤ nnF B W.n ∧ 64 * (W.n + 2) ≤ nnF B W.n ∧ p + 1 ≤ nnF B W.n ∧ rowG W I st.N dom p pts false ≤ nnF B W.n ∧ rowG W I st.N dom p pts true ≤ nnF B W.n) ∧
      ap (nnF B W.n) + tp (nnF B W.n) + kapF B W.n ≤ κ₀ ∧ p ≤ W.n + W.es.length ∧ (1 ≤ K → lowF B W.n K ≤ K') := by
  have b1 : 1 ≤ bits pr.n := one_le_bits _
  -- the slack is at least 25
  have c25 : 25 ≤ (2 * bits pr.n) ^ b := by
    have := hb pr.n 1 le_rfl
    rw [one_pow, Nat.mul_one] at this
    have : 25 ≤ lowF B pr.n 1 := Nat.le_add_left _ _
    omega
  have num := big.place.num
  have nS : st.N.S = pr.S := num.same.1
  have w1 : 25 * st.N.L ≤ st.N.S := (Nat.mul_le_mul_right _ c25).trans num.wide.2.1
  have w2 : st.N.D ≤ st.N.S := (Nat.le_mul_of_pos_left _ (by omega)).trans num.wide.2.2
  obtain ⟨n1, n2, n3, n4⟩ := num.one
  have q := L.quota
  rw [if_neg large] at q
  have q1 : st.N.S ^ 2 < p := q.1
  have q2 : (span I dom u).loc W v * st.N.S ≤ p := q.2
  have dt : (I.D₀ ≤ u ∧ u ≤ v) ∧ v ≤ D ∧ D ≤ W.es.length := L.dates
  have bx : dom.Proper ∧ I.d ≤ dom.r₁ ∧ dom.c₂ ≤ I.e := L.box
  have rc : p ≤ I.cap W D := L.recs.2
  have cell : Cell W I st.N dom p u v pts := ⟨L.place, ⟨dt.1.2, dt.2.1.trans dt.2.2⟩, ⟨⟨bx.1.1.1, cf.apart, bx.1.1.2⟩, bx.2⟩, q1, ⟨L.list.1, L.list.2.1⟩, L.list.2.2, q2, cf.low rfl⟩
  obtain ⟨k, k1, k2⟩ := big.place.low (I.cap W D) rank (by rw [← nS]; omega)
  have fac : pr.factor st.low = pr.J k.2 := by rw [k1]; rfl
  have sv := num.save; have lw := num.low
  rw [fac] at sv lw
  have one := big.par.one
  have F1 : 1 ≤ pr.F := one.2.1
  have J1 : 1 ≤ pr.J k.2 := one.2.2.1 _
  have fit : Fit st.N (pr.num k.2) := ⟨⟨nS.symm, by omega⟩, ⟨n1, by omega, n4, Nat.mul_pos F1 J1⟩, ⟨by omega, w2⟩, ⟨(Nat.le_add_right _ _).trans sv.1, (Nat.le_add_left _ _).trans sv.1, sv.2⟩⟩
  have lo : FitLo st.N (pr.num k.2) := by
    refine ⟨(Nat.le_add_right _ _).trans lw, max_le ?_ ((Nat.le_add_left _ _).trans lw)⟩
    exact (Nat.le_mul_of_pos_left _ (Nat.pow_pos F1)).trans ((Nat.le_add_left _ _).trans lw)
  have env := cell.env (A := A) (Y := Y) (κ₀ := κ₀) (K := K) hW n1 (by omega) (by omega) (by omega) hn nS.symm (j := k)
    (fun X' hX => k2 X' (by rw [← nS]; exact hX.imp id fun a => a.trans rc)) (kids k k1)
  have size : p ≤ W.n + W.es.length := rc.trans (cap_le hW L.place D)
  obtain ⟨-, d2⟩ := cell.division (by omega) (by omega)
  have Sn : st.N.S ≤ W.n := by rw [nS, hn]; exact one.2.2.2
  have g0 := (d2 false).1.2.2
  have g1 := (d2 true).1.2.2
  have sh := hW.short
  refine ⟨⟨_, cell, fit, lo, env⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, size, fun hK => ?_⟩
  · unfold nnF; omega
  · unfold nnF; omega
  · unfold nnF; omega
  · unfold nnF; omega
  · unfold nnF; omega
  · have := hb pr.n 1 le_rfl
    rw [one_pow, Nat.mul_one] at this
    have r := big.read.1
    rw [hn]
    have : ap (nnF B pr.n) + tp (nnF B pr.n) + kapF B pr.n ≤ lowF B pr.n 1 := (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
    omega
  · rw [hn]
    exact (hb _ _ hK).trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le b)).trans big.up)

/-- **D5**: the low cell from the groups of its two rows. -/
theorem lowOk (B : ℕ) : Comp.LowOk B lowTool := by
  obtain ⟨b, hb⟩ := lowF_mild B
  refine ⟨b, fun pr st κ₀ K K₁ K' A Y W I M g C q D v shut big le kids hW hn rank L large hC cf hP hA => ?_⟩
  obtain ⟨fx, dom, p, u, pts⟩ := q
  obtain rfl : fx = ⟨st.N, W.seed, bits W.n, I⟩ := L.fix
  obtain rfl : C.dom = dom := hC
  obtain ⟨⟨M', cell, fit, lo, env⟩, sizes, hκ₀, size, small⟩ := stand_of hb big le kids hW hn rank L large cf
  have hK := cell.one_le fit env
  have hF := small hK
  obtain ⟨⟨O, kl, rs, X⟩, cost, same⟩ := life_spec (κ := kapF B W.n) cell fit lo env sizes le_rfl hκ₀ size
  have pcE : M.PC C = pc st.N p := hP
  have acE : M.AC C = ac st.N p := hA
  set nn := nnF B W.n with enn
  set κ := kapF B W.n with eκ
  have f1 : readU nn K κ ≤ K' := by have : lowF B W.n K = readU nn K κ + grabU nn K + lifeU nn K + (ap nn + tp nn + κ) + 25 := rfl; omega
  have f2 : grabU nn K ≤ K' := by have : lowF B W.n K = readU nn K κ + grabU nn K + lifeU nn K + (ap nn + tp nn + κ) + 25 := rfl; omega
  have f3 : lifeU nn K ≤ K' := by have : lowF B W.n K = readU nn K κ + grabU nn K + lifeU nn K + (ap nn + tp nn + κ) + 25 := rfl; omega
  have f4 : ap nn + tp nn + κ ≤ K' ∧ 25 ≤ K' := by have : lowF B W.n K = readU nn K κ + grabU nn K + lifeU nn K + (ap nn + tp nn + κ) + 25 := rfl; omega
  set life : ℕ → Steps (Cross A) := fun w => (do let x ← bornT A st.N W.seed (bits W.n) p I C.dom u pts; Comp.runT ev₁ ((span I C.dom u).dated W u w) x) with elife
  set qq : Plot := ⟨⟨st.N, W.seed, bits W.n, I⟩, C.dom, p, u, pts⟩ with eqq
  have atv : ∀ w s, ((lowTool A).at W I qq w s).val = (life w).val := fun w s => by cases s <;> rfl
  have atc : ∀ w s, ((lowTool A).at W I qq w s).cost = (life w).cost := fun w s => by
    have e : ((lowTool A).at W I qq w s).cost = (bornT A st.N W.seed (bits W.n) p I C.dom u pts).cost + ((Comp.runT ev₁ ((span I C.dom u).dated W u w) (bornT A st.N W.seed (bits W.n) p I C.dom u pts).val).cost + 0) := by cases s <;> rfl
    rw [e, Nat.add_zero]; rfl
  have serve : ∀ {t}, I.Serving W M.G g D t → u ≤ t ∧ t ≤ v := fun {t} s => ⟨(show I.date W g.birth = u from L.birth) ▸ s.1, (show I.until_ W M.G g D = v from L.until_) ▸ s.2⟩
  have ap' : C.dom.r₂ < C.dom.c₁ := cf.apart
  have sp : ∀ {s t}, s ≤ t → ∑ w ∈ Finset.Ico s t, I.seen W C.dom w = ((span I C.dom u).own W s t).length := fun h => seen_len L.box.2 u h
  have sub : ∀ a c, (boxS C.dom).Feas a c → (full C.dom.r₁ C.dom.c₁ C.dom.c₁ C.dom.c₂).Feas a c := fun a c h => by
    have h' := feas_full.1 h
    exact feas_full.2 (by omega)
  have hal : ∀ a c, (One.half C.dom).Feas a c → (full C.dom.r₁ C.dom.c₁ C.dom.c₁ C.dom.c₂).Feas a c := fun a c h => by
    have h1 : C.dom.r₁ ≤ a ∧ a < C.dom.r₂ + 1 := h.1
    have h2 : max C.dom.c₁ a ≤ c := h.2.1
    have h3 : c < C.dom.c₂ + 1 := h.2.2
    have := (max_le_iff.1 h2).1
    exact feas_full.2 (by omega)
  have pay : (life v).cost ≤ Comp.dueT st.N K' W I qq v := cost.trans (Nat.add_le_add (Nat.mul_le_mul_right _ f3) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ f3)))
  refine ⟨?_, (atc v false).trans_le pay, fun _ => ((atc v true).trans (atc v false).symm).trans_le (Nat.le_add_right _ _)⟩
  show (FlatTerm K' W I M ((lowTool A).kit.one ((lowTool A).at W I qq v shut).val W.n (bits W.n)) D g C ∧ Renews st.N K' W I M ((lowTool A).kit.one ((lowTool A).at W I qq v shut).val W.n (bits W.n)) D g C) ∧
    ∀ w, u ≤ w → w ≤ v → ∀ t, u ≤ t → t ≤ w → ((((lowTool A).at W I qq v shut).val : Cross A).lastT t).val = ((((lowTool A).at W I qq w false).val : Cross A).lastT t).val
  rw [atv]
  refine ⟨⟨⟨fun s t hs hst ht => ?_, fun h => absurd h large, fun t ht l ord ok => ?_, fun t ht => ?_, fun t ht => ?_⟩, fun t t' ht htt ht' _ => ?_⟩, fun w w1 w2 t t1 t2 => ?_⟩
  · -- across
    obtain ⟨s1, s2⟩ := serve hs
    obtain ⟨t1, t2⟩ := serve ht
    intro c
    have hc : c = ((span I C.dom u).own W s t).length := sp hst
    rw [hc, pcE]
    refine (((X.across_full s1 hst t2).inside sub).congr fun a k f => ?_).up f1 (Nat.mul_le_mul_right _ f1) (Nat.mul_le_mul_right _ f1)
    have h' := feas_full.1 f
    unfold onF
    rw [if_pos (by omega)]
  · -- values
    obtain ⟨t1, t2⟩ := serve ht
    obtain ⟨a, b'⟩ := X.values_ t1 t2 l (fun y hy => by
      have o := ok y hy
      have h1 : (C.dom.r₁ ≤ y.1 ∧ y.1 ≤ C.dom.r₂) ∧ C.dom.c₁ ≤ y.2 ∧ y.2 ≤ C.dom.c₂ := o.1
      exact feas_full.2 (by omega)) ord
    exact ⟨a, by rw [pcE]; exact b'.trans (Nat.add_le_add (Nat.mul_le_mul_right _ f1) (Nat.mul_le_mul_right _ f1))⟩
  · -- grab
    obtain ⟨t1, t2⟩ := serve ht
    obtain ⟨a, b'⟩ := X.grab_ t1 t2
    exact ⟨by rw [acE]; exact a.trans (Nat.mul_le_mul f2 (Nat.le_succ _)), fun a c h => ⟨(b' a c (hal a c h)).1, (b' a c (hal a c h)).2.trans (by omega)⟩⟩
  · -- kept
    obtain ⟨t1, t2⟩ := serve ht
    obtain ⟨⟨a1, a2⟩, a3, a4, a5⟩ := X.kept_ t1 t2
    refine ⟨⟨⟨?_, ?_⟩, a2⟩, ?_, ?_, fun a c h => ⟨(a5 a c (hal a c h)).1, (a5 a c (hal a c h)).2.trans f4.1⟩⟩
    · rw [show I.date W g.birth = u from L.birth]; exact a1
    · rw [show I.until_ W M.G g D = v from L.until_]; exact a2.trans t2
    · refine (le_of_eq (sp a2)).trans (a3.trans ?_)
      rw [pcE]; exact Nat.mul_le_mul (by omega) (Nat.le_succ _)
    · exact a4.trans (by omega)
  · -- a new reference
    obtain ⟨t1, -⟩ := serve ht
    obtain ⟨-, t2⟩ := serve ht'
    intro w w' lt
    rw [if_pos ap'.le]
    refine (X.fresh t1 htt t2 lt).trans ?_
    rw [sp (le_of_lt lt)]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  · rw [atv]; exact same w w1 w2 t t1 t2

end RangeLIS.Curve.Low
