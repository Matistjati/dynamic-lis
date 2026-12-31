import RangeLIS.Curve.PCellHitOk
import RangeLIS.Curve.QHNear

/-!
# D4, (25) and (31) for one leg: **`priceOk : PriceOk B`**

**Paper:** `lem:high-step`.

| text | here |
|---|---|
| (25) "`P'_G ≲ F³ J_{i+1} z_G`" for one group, `z_G S²` records | `Claims.load_le`: from the two rows of the table of D1 (`Life.rows`) with `High4.load_le` |
| (27) "Each initial point and event is counted a bounded number of times" | `Team.loads_le`: once for each row on a branch, `Nest.Ok.slabs` |
| (31) "`(1 + A + F²) H + F Σ_G P'_G ≲ hi y`" | `priceOk`, with `Num.Ok.high` |
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind

open RangeLIS.PaperText.Below (bits)
open RangeLIS.Curve.High4 (Priced)

variable {A : Maker} {Z : Spec A} {W : Truth} {p : Par} {k : ℕ × ℕ} {K : ℕ} {r : Script A}

/-- **(25) for one group at the level `i`**, at any date of its life. -/
theorem Claims.load_le {i : ℕ} (h : Claims (p.num i) K A Z W r) (hF : 1 ≤ p.F) (t : ℕ) :
    (Z.of W r).load W r.I t * p.S ^ 2 ≤ K ^ 3 * (p.F ^ 3 * p.J i) * ((r.I.pop W r.I.D₀).card + r.I.loc W t) := by
  obtain ⟨L⟩ := h
  obtain ⟨Qs, hr, -⟩ := L.ruled
  have F3 : 1 ≤ p.F ^ 3 := Nat.pow_pos hF
  have hP : Priced (Z.of W r).G p.S (Z.of W r).recs (Z.of W r).PC K K (p.F ^ 3 * p.J i) := by
    refine ⟨fun s g hg hl => (L.rows.few s g hg hl).1, fun s g hg hl C hC => ?_⟩
    cases e : (Z.of W r).low C with
    | true => exact (L.rows.low s g hg hl C hC e).1
    | false =>
      refine (L.rows.high s g hg hl C hC e).1.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ?_))
      exact Nat.le_mul_of_pos_left _ F3
  have a := (High4.load_le L.good hr hP (r.I.loc W t)).1
  have b := High4.records_le hr (r.I.loc W t)
  have c : ((Z.of W r).recs 0).card ≤ (r.I.pop W r.I.D₀).card := by rw [L.start]; exact Finset.card_image_le
  show High4.load _ _ _ * _ ≤ _
  calc _ ≤ K * K * (p.F ^ 3 * p.J i) * ((Z.of W r).G.levels * ((Z.of W r).recs (r.I.loc W t)).card) := a
    _ ≤ K * K * (p.F ^ 3 * p.J i) * (K * ((r.I.pop W r.I.D₀).card + r.I.loc W t)) := by
      refine Nat.mul_le_mul_left _ (Nat.mul_le_mul L.levels ?_); omega
    _ = _ := by ring

namespace Tall

open RangeLIS.Curve.Net (Role)

variable {κ₀ B b K₁ K' v fan D κg : ℕ} {st : Stage} {I : Place} {q : Plot} {F : Flank A} {T : ℕ → ℕ} {scr : Role → Script A}

/-- **(27) with (25)**: the loads of all groups of a flank at one date. -/
theorem Flank.Team.loads_le {i : ℕ} (hT : F.Team (p.num i) K Z W p k κ₀ κg T D scr) (h : F.Good Z W p k κ₀ B fan T D) (hF : 1 ≤ p.F) (t : ℕ) :
    F.loads Z W scr t * p.S ^ 2 ≤ K ^ 3 * (p.F ^ 3 * p.J i) * ((B + 1) * ((F.J.pop W F.J.D₀).card + F.J.loc W t)) := by
  have one : ∀ r ∈ F.net.roles, F.load Z W scr t r * p.S ^ 2 ≤ K ^ 3 * (p.F ^ 3 * p.J i) * (((F.spot r).pop W F.J.D₀).card + (F.spot r).loc W t) := fun r hr => by
    unfold Flank.load
    split_ifs with c
    · obtain ⟨G, -, x, y⟩ := (hT r hr).2.2 c
      have := y.load_le hF t
      rw [x.place.1] at this; exact this
    · rw [Nat.zero_mul]; exact Nat.zero_le _
  have m1 := (h.tree.slabs (pops_add W F.J.g F.J.d F.J.e F.J.D₀ F.J.D₀)).trans (Nat.mul_le_mul_right _ h.sizes.1.2)
  have m2 := (h.tree.slabs (locs_add W F.J.g F.J.d F.J.e F.J.D₀ t)).trans (Nat.mul_le_mul_right _ h.sizes.1.2)
  have e : ∀ (R : List Role) (f u : Role → ℕ) (a : ℕ), (R.map fun r => a * (f r + u r)).sum = a * ((R.map f).sum + (R.map u).sum) := by
    intro R f u a
    induction R with
    | nil => simp
    | cons r R ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  unfold Flank.loads
  rw [← List.sum_map_mul_right]
  refine (List.sum_le_sum one).trans ?_
  rw [e, Nat.mul_add (B + 1)]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add m1 m2)

/-- The points and the events of the span, for a flank in one of the two orientations. -/
theorem Env.mass (h : Env B b p st k κ₀ K K₁ K' A Z W I q v) {κ : ℕ} {L : Layer A} (g : L.Linked q) (two : Bool) {t : ℕ} (h1 : q.D ≤ t) (h2 : t ≤ v) :
    ((L.side two).J.pop W (L.side two).J.D₀).card + (L.side two).J.loc W t ≤ 2 * q.p := by
  have s := h.site
  have pts : ((home I q).pop W q.D).card ≤ q.p := by
    have e : (home I q).pop W q.D = q.pts.toFinset := by ext c; rw [List.mem_toFinset]; exact (s.list.1 c).symm
    rw [e]; exact (List.toFinset_card_le _).trans s.list.2.2
  have S1 : 1 ≤ st.N.S := by rw [h.big.place.num.same.1]; exact h.big.par.one.1
  have ev : (home I q).loc W t ≤ q.p := (Place.loc_mono (W := W) (I := home I q) h1 h2).trans ((Nat.le_mul_of_pos_right _ S1).trans s.quota)
  cases two
  · have one : L.one.J = (home I q).turn W := by rw [g.one.1, s.fix]; rfl
    show (L.one.J.pop W L.one.J.D₀).card + L.one.J.loc W t ≤ _
    rw [one, loc_turn, show ((home I q).turn W).D₀ = q.D from rfl, pop_turn]; omega
  · have two : L.two.J = home I q := by rw [g.two.1, s.fix]; rfl
    show (L.two.J.pop W L.two.J.D₀).card + L.two.J.loc W t ≤ _
    rw [two, show (home I q).D₀ = q.D from rfl]; omega

/-- **(31) for one leg.** -/
theorem priceOk (B : ℕ) : PriceOk B := by
  refine ⟨0, fun e _ => ⟨8 * B + 100, fun p st k κ₀ K K₁ K' A Z W I q v E L hL two => ?_⟩⟩
  intro F
  have big := E.big
  have num := big.place.num
  obtain ⟨sS, sF⟩ := num.same
  have F1 := big.par.one.2.1
  have S1 : 1 ≤ st.N.S := by rw [sS]; exact big.par.one.1
  have high : 1 + st.N.G + p.F ^ 2 + p.F ^ 4 * p.J k.2 ≤ 4 * st.N.hi := by
    have := num.high; rw [E.high] at this; exact this
  have k1 : 1 ≤ K₁ := (Nat.one_le_pow _ _ (by have := one_le_bits p.n; omega)).trans (big.read.1.trans big.read.2)
  -- the constant
  have cst : (8 * B + 96) * K₁ ^ 3 ≤ K' := by
    refine le_trans (Nat.mul_le_mul ?_ (Nat.pow_le_pow_right k1 (show 3 ≤ 8 * B + 100 by omega))) big.up
    calc 8 * B + 96 ≤ 8 * B + 100 := by omega
      _ ≤ 2 ^ (8 * B + 100) := Nat.lt_two_pow_self.le
      _ ≤ _ := Nat.pow_le_pow_left (by have := one_le_bits p.n; omega) _
  have K3 : 1 ≤ K₁ ^ 3 := Nat.pow_pos k1
  obtain ⟨g, own⟩ := hL.legs two
  constructor
  · -- the solitary work
    have wide := own.wide.1
    rw [E.site.fix] at wide
    have wide : F.net.width ≤ 8 * st.N.G := wide
    have f2 : p.F ≤ p.F ^ 2 := Nat.le_self_pow (by norm_num) _
    have a : 1 + F.net.width + st.N.F ≤ 32 * st.N.hi := by rw [sF]; omega
    have per : (q.per + 1) * st.N.S ^ 2 ≤ 3 * q.p := by
      have e : q.per = (q.p + st.N.S ^ 2 - 1) / st.N.S ^ 2 := by unfold Plot.per period; rw [E.site.fix]
      have l := E.site.large.1
      have := Nat.div_mul_le_self (q.p + st.N.S ^ 2 - 1) (st.N.S ^ 2)
      rw [e, Nat.add_mul, Nat.one_mul]; omega
    calc _ = (1 + F.net.width + st.N.F) * ((q.per + 1) * st.N.S ^ 2) := by ring
      _ ≤ 32 * st.N.hi * (3 * q.p) := Nat.mul_le_mul a per
      _ = 96 * (st.N.hi * q.p) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (le_trans (by nlinarith) cst)
  · -- the loads
    intro κg scr team t h1 h2
    have a := team.loads_le g F1 t
    have m := E.mass (κ := 0) hL.linked two h1 h2
    have f4 : p.F ^ 3 * p.J k.2 ≤ 4 * st.N.hi := by
      have : p.F ^ 3 * p.J k.2 ≤ p.F ^ 4 * p.J k.2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right F1 (by norm_num))
      omega
    rw [sS]
    calc _ ≤ K ^ 3 * (p.F ^ 3 * p.J k.2) * ((B + 1) * ((F.J.pop W F.J.D₀).card + F.J.loc W t)) := a
      _ ≤ K₁ ^ 3 * (4 * st.N.hi) * ((B + 1) * (2 * q.p)) := Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left E.le 3) f4) (Nat.mul_le_mul_left _ m)
      _ = ((8 * B + 8) * K₁ ^ 3) * (st.N.hi * q.p) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ (by omega)).trans cst)

end Tall

end RangeLIS.Curve.Ind
