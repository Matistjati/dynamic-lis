import RangeLIS.Curve.THStand
import RangeLIS.Curve.PCellStatements
import RangeLIS.Curve.TMild

/-!
# The retirement of a high cell: `CloseOk`

**Paper:** `lem:adoptions`, `lem:edges`, `lem:endpoints`.

"T3 at retirement uses static scores with the old vertices": the points of the span at the closing date are in general position (`row_pts`), there are at most `2 p` of them (`Site.count`), and the `Q` layers have at most `p` pivots each.  So the price is `≲ p`.

`close_ok` uses `PicksOk` for the number of layers and for "the pivots are points of the span at the birth".
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Tall

open Steps
open WaveLIS (Point)
open RangeLIS.PaperText.Below (bits Ev OneEach ptsAt_run runEv)
open DynLIS.CubeOuter (Price lg)

/-! ### The points of a span -/

section
variable {W : Truth} {I : Place} {q : Plot} {B : ℕ} {u t : ℕ}

theorem run_count (P : Point → Prop) [DecidablePred P] : ∀ (es : List Ev) (X : Finset Point), ((runEv X es).filter P).card ≤ (X.filter P).card + (es.filter fun v => decide (P v.c)).length
  | [], X => by simp [runEv]
  | e :: es, X => by
    have h := run_count P es (e.app X)
    have one : ((e.app X).filter P).card ≤ (X.filter P).card + if P e.c then 1 else 0 := by
      unfold Ev.app
      split_ifs with h1 h2 h2
      · rw [Finset.filter_insert, if_pos h2]; exact Finset.card_insert_le _ _
      · rw [Finset.filter_insert, if_neg h2]; exact le_rfl
      · exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))).trans (Nat.le_succ _)
      · exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))
    have e1 : runEv X (e :: es) = runEv (e.app X) es := rfl
    rw [e1, List.filter_cons]
    by_cases h2 : P e.c
    · simp only [h2, decide_true, if_true, List.length_cons] at one ⊢; omega
    · simp only [h2, decide_false, if_false, Bool.false_eq_true] at one ⊢; omega

/-- A span wins at most one point for each of its events. -/
theorem pop_count (hW : W.Ok B) (h : u ≤ t) : (I.pop W t).card ≤ (I.pop W u).card + (I.own W u t).length := by
  have := run_count (fun c => (I.a < c.1 ∧ c.1 ≤ I.b) ∧ I.d < c.2 ∧ c.2 ≤ I.e) (RangeLIS.PaperText.Below.evsAt W.X W.n W.es I.g u t) (I.file W u)
  unfold Place.pop Place.own
  rw [show I.file W t = _ from (ptsAt_run hW.run hW.one I.g h).2.2]
  refine this.trans (Nat.add_le_add_left (le_of_eq (congrArg List.length (List.filter_congr fun v _ => ?_))) _)
  rw [decide_eq_decide]
  unfold RangeLIS.PaperText.Below.Ev.InBox
  exact ⟨fun h => ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2.1, h.2.2.2⟩⟩

theorem span_one (hW : W.Ok B) (t : ℕ) : OneEach (I.pop W t) := fun c hc c' hc' h => (ptsAt_run hW.run hW.one I.g (le_refl t)).1 c (Finset.mem_filter.1 hc).1 c' (Finset.mem_filter.1 hc').1 h

theorem mem_row {c : Point} : c ∈ row W I q t ↔ c ∈ (home I q).pop W t := by
  unfold row; rw [List.mem_insertionSort, Finset.mem_toList]

theorem row_card : (row W I q t).length = ((home I q).pop W t).card := by
  unfold row; rw [List.length_insertionSort, Finset.length_toList]

/-- **The points of the span at any date** are in general position and in the box. -/
theorem row_pts (hW : W.Ok B) (t : ℕ) : Pts (row W I q t) I.a I.b q.dom.r₁ q.dom.c₂ := by
  have nd : (row W I q t).Nodup := by unfold row; exact (List.perm_insertionSort _ _).nodup_iff.2 (Finset.nodup_toList _)
  have one := span_one (I := home I q) hW t
  refine ⟨?_, nd.map_on fun c hc c' hc' h => one c (mem_row.1 hc) c' (mem_row.1 hc') (Or.inr h), fun c hc => (Finset.mem_filter.1 (mem_row.1 hc)).2⟩
  have s : (row W I q t).Pairwise fun c c' => c.1 ≤ c'.1 := by unfold row; exact List.pairwise_insertionSort _ _
  exact (s.and nd).imp_of_mem fun {c c'} hc hc' h => lt_of_le_of_ne h.1 fun e => h.2 (one c (mem_row.1 hc) c' (mem_row.1 hc') (Or.inl e))

/-- D2, the quota `⌊S y⌋` with `p = S² y`: the span has at most `p` events in the life of the cell, and so at most `2 p` points. -/
theorem Site.count {N : Num} {v : ℕ} (h : Site W I N q v) (hW : W.Ok B) (hS : 1 ≤ N.S) : (row W I q v).length ≤ 2 * q.p ∧ ((home I q).pop W q.D).card ≤ q.p := by
  have h0 : ((home I q).pop W q.D).card ≤ q.p := by
    have : (home I q).pop W q.D = q.pts.toFinset := by ext c; rw [List.mem_toFinset]; exact (h.list.1 c).symm
    rw [this]; exact (List.toFinset_card_le _).trans h.list.2.2
  have hb : 1 ≤ Sample.bins W.n := by unfold Sample.bins; have := Nat.one_le_pow 6 (bits W.n) (one_le_bits _); omega
  have h1 : (home I q).loc W v ≤ q.p := by
    first
      | exact (Nat.le_mul_of_pos_right _ hS).trans h.quota
      | exact (Nat.le_mul_of_pos_right _ (Nat.mul_pos hS hb)).trans h.quota
  have h2 := pop_count (I := home I q) hW h.dates.2.1
  rw [row_card]
  have h3 : ((home I q).own W q.D v).length = (home I q).loc W v := rfl
  omega

/-- The sizes of a cell, `N = 12 n` for the slab. -/
theorem Site.sized {N : Num} {v : ℕ} (h : Site W I N q v) (hW : W.Ok B) : Sized I.a I.b q.dom W.n (12 * W.n) := by
  have h1 := h.place.slab; have h2 := h.place.labels; have h3 := h.box; have h4 := hW.pos
  exact ⟨⟨h1.2.1, by omega⟩, ⟨⟨h3.1.1, h3.1.2.2⟩, by omega, by omega⟩, by omega, by omega⟩

theorem row_le (hW : W.Ok B) {N : Num} {v : ℕ} (h : Site W I N q v) (t : ℕ) : (row W I q t).length ≤ W.n := by
  have g := row_pts (I := I) (q := q) hW t
  have h2 := h.place.labels; have h3 := h.box
  have : (row W I q t).length ≤ ((Finset.Ioc (0 : ℤ) W.n)).card := by
    rw [← List.length_map (f := Prod.snd), ← List.toFinset_card_of_nodup g.keys]
    refine Finset.card_le_card fun y hy => ?_
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hy)
    have := (g.inside c hc).2
    exact Finset.mem_Ioc.2 ⟨by omega, by omega⟩
  simpa using this

end

/-! ### The step -/

theorem StayGood.le {F : Fixed} {l : RangeLIS.Curve.Little.Lay} {a b : ℤ} {z : Box} {Λ : ℤ} {Z : List Point} {κ κ' n : ℕ} (h : StayGood F l a b z Λ Z κ n) (hK : κ ≤ κ') : StayGood F l a b z Λ Z κ' n :=
  ⟨h.1, h.2.wider hK le_rfl⟩

theorem Env.less {B b b' : ℕ} {p : Par} {st : Stage} {k : ℕ × ℕ} {κ₀ K K₁ K' : ℕ} {A : Maker} {Z : Spec A} {W : Truth} {I : Place} {q : Plot} {v : ℕ} (h : Env B b p st k κ₀ K K₁ K' A Z W I q v) (hb : b' ≤ b) : Env B b' p st k κ₀ K K₁ K' A Z W I q v := by
  refine ⟨?_, h.le, h.kids, h.truth, h.site, h.high, h.rank⟩
  have h := h.big
  have hL := one_le_bits p.n
  have le : (2 * bits p.n) ^ b' ≤ (2 * bits p.n) ^ b := Nat.pow_le_pow_right (by omega) hb
  have hK : 1 ≤ K₁ := (Nat.one_le_pow _ _ (by omega)).trans (h.read.1.trans h.read.2)
  have hp := h.par
  have hs := h.place
  have hn := hs.num
  exact ⟨⟨hp.one, le.trans hp.big, (Nat.mul_le_mul_right _ le).trans hp.last, fun i hi => (Nat.mul_le_mul_right _ le).trans (hp.step i hi), (Nat.mul_le_mul_right _ le).trans hp.first, hp.root, hp.grid, hp.near⟩, h.deep,
    ⟨⟨hn.same, hn.one, le.trans hn.bins, hn.roles, ⟨(Nat.mul_le_mul_right _ le).trans hn.wide.1, (Nat.mul_le_mul_right _ le).trans hn.wide.2.1, (Nat.mul_le_mul_right _ le).trans hn.wide.2.2⟩,
      (Nat.mul_le_mul_right _ le).trans hn.adopt, hn.high, hn.save, hn.low, hn.few⟩, hs.high, hs.low⟩, ⟨le.trans h.read.1, h.read.2⟩, (Nat.mul_le_mul le (Nat.pow_le_pow_right hK hb)).trans h.up⟩

/-- A price that depends on `n` alone is below `K'`, and below a power of the logarithm. -/
theorem Env.pays {B b : ℕ} {p : Par} {st : Stage} {k : ℕ × ℕ} {κ₀ K K₁ K' : ℕ} {A : Maker} {Z : Spec A} {W : Truth} {I : Place} {q : Plot} {v : ℕ} (h : Env B b p st k κ₀ K K₁ K' A Z W I q v) {f : ℕ → ℕ} (hf : f W.n * 1 ≤ (2 * bits W.n) ^ b * 1 ^ b) : f W.n ≤ K' := by
  have hK : 1 ≤ K₁ := (Nat.one_le_pow _ _ (by have := one_le_bits p.n; omega)).trans (h.big.read.1.trans h.big.read.2)
  have := h.big.up
  rw [← h.truth.2] at this
  have h2 : (2 * bits W.n) ^ b * 1 ^ b ≤ (2 * bits W.n) ^ b * K₁ ^ b := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hK b)
  omega

/-- **The retirement**: T3 for the points of the closing date, `≲ S + p`. -/
theorem close_ok {PF : Price} (hF : FixedGood PF) {B : ℕ} (hP : PicksOk B) : CloseOk B := by
  have m12 : Mild fun n K => lg (12 * n) := (Mild.lg_prod (Mild.lg_of_mild (Mild.const 12)) (Mild.lg_npow 1)).mono fun n K _ => by rw [pow_one]
  have mF : Mild fun n _ => PF.unit (12 * n) 0 := Mild.unit_at PF m12 (Mild.const 0)
  obtain ⟨e₁, h₁⟩ := hP
  obtain ⟨b₁, h₁⟩ := h₁ e₁ le_rfl
  obtain ⟨e₂, h₂⟩ := id mF
  refine ⟨e₂, fun e he => ?_⟩
  have mQ : Mild fun n _ => Sample.draws B n := by unfold Sample.draws; exact (Mild.const _).mul (Mild.pow ⟨1, fun n K hK => by rw [pow_one, pow_one]; nlinarith [Nat.zero_le (bits n), Nat.mul_le_mul_left (bits n) hK]⟩ 5)
  have mB : Mild fun n _ => (2 * bits n) ^ e := ⟨e, fun n K hK => Nat.le_mul_of_pos_right _ (Nat.pow_pos hK)⟩
  obtain ⟨b₂, h₃⟩ : Mild fun n _ => 3 * ((2 * bits n) ^ e + (PF.unit (12 * n) 0 + 2) * Sample.draws B n + 1) := (Mild.const 3).mul (((mB.add ((mF.add (Mild.const 2)).mul mQ))).add (Mild.const 1))
  refine ⟨max b₁ b₂, fun p st k κ₀ K K₁ K' A Z W I q v E c hc => ?_⟩
  have hW := E.truth.1
  have site := E.site
  obtain ⟨len, pick⟩ := h₁ p st k κ₀ K K₁ K' A Z W I q v (E.less (le_max_left _ _))
  have hS : 1 ≤ st.N.S := by rw [E.big.place.num.same.1]; exact E.big.par.one.1
  obtain ⟨m2, m0⟩ := site.count hW hS
  have small : PF.unit (12 * W.n) 0 ≤ (2 * bits W.n) ^ e := by
    have := h₂ W.n 1 le_rfl
    rw [one_pow, mul_one] at this
    exact this.trans (Nat.pow_le_pow_right (by have := one_le_bits W.n; omega) he)
  have pays := (E.less (le_max_right _ _)).pays (f := fun n => 3 * ((2 * bits n) ^ e + (PF.unit (12 * n) 0 + 2) * Sample.draws B n + 1)) (by rw [mul_one]; exact h₃ W.n 1 le_rfl)
  obtain ⟨s1, s2, -⟩ := hc.same
  have eI : c.fx.I = I := by rw [s1, site.fix]
  obtain ⟨pt1, pt2⟩ := hc.points v site.dates.2.1 le_rfl
  have g := closeT_good (n := W.n) (N := 12 * W.n) hF (c := c) (by rw [eI, s2]; exact site.sized hW) v (by rw [eI, s2, pt1]; exact row_pts hW v) (by rw [pt1]; exact (row_le hW site v).trans (by omega)) (slope q.fx)
    fun l hl => by rw [eI, s2]; exact (hc.each l hl).lay
  dsimp only at g ⊢
  rw [eI, s2, pt1] at g
  obtain ⟨-, g2, g3⟩ := g
  refine ⟨rfl, g2.imp fun l F h => h.le small, ?_⟩
  have pt2' : (ptsT c v).cost ≤ (2 * bits W.n) ^ e * ((row W I q v).length + 1) := pt2
  have few : ∀ l ∈ c.lays, l.lay.ps.size ≤ q.p := fun l hl => by
    have hm : l.lay.ps.toList ∈ picks q := by rw [← hc.lays]; exact List.mem_map.2 ⟨l, hl, rfl⟩
    obtain ⟨⟨-, -, st⟩, mem, -⟩ := pick _ hm
    have nd : l.lay.ps.toList.Nodup := st.imp fun h e => by rw [e] at h; exact absurd h.1 (lt_irrefl _)
    rw [← Array.length_toList, ← List.toFinset_card_of_nodup nd]
    exact (Finset.card_le_card fun x hx => mem x (List.mem_toFinset.1 hx)).trans m0
  have cnt : c.lays.length = Sample.draws B W.n := by rw [← hW.layers, ← len, ← hc.lays, List.length_map]
  have sum : (c.lays.map fun l => (row W I q v).length + l.lay.ps.size + 1).sum ≤ Sample.draws B W.n * (3 * q.p + 1) := by
    have := List.sum_le_card_nsmul (c.lays.map fun l => (row W I q v).length + l.lay.ps.size + 1) (3 * q.p + 1) fun x hx => by
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
      have := few l hl; omega
    rwa [List.length_map, cnt, smul_eq_mul] at this
  have c1 : (2 * bits W.n) ^ e * ((row W I q v).length + 1) ≤ (2 * bits W.n) ^ e * (3 * q.p + 1) := Nat.mul_le_mul_left _ (by omega)
  have c2 := Nat.mul_le_mul_left (PF.unit (12 * W.n) 0 + 2) sum
  calc (closeT v c).cost ≤ ((2 * bits W.n) ^ e + (PF.unit (12 * W.n) 0 + 2) * Sample.draws B W.n + 1) * (3 * q.p + 1) := by
        have r : ((2 * bits W.n) ^ e + (PF.unit (12 * W.n) 0 + 2) * Sample.draws B W.n + 1) * (3 * q.p + 1) = (2 * bits W.n) ^ e * (3 * q.p + 1) + (PF.unit (12 * W.n) 0 + 2) * (Sample.draws B W.n * (3 * q.p + 1)) + (3 * q.p + 1) := by ring
        rw [r]; omega
    _ ≤ (3 * ((2 * bits W.n) ^ e + (PF.unit (12 * W.n) 0 + 2) * Sample.draws B W.n + 1)) * (st.N.S + q.p) := by
        generalize (2 * bits W.n) ^ e + (PF.unit (12 * W.n) 0 + 2) * Sample.draws B W.n + 1 = X
        exact (Nat.mul_le_mul_left X (by omega : 3 * q.p + 1 ≤ 3 * (st.N.S + q.p))).trans (le_of_eq (by ring))
    _ ≤ K' * (st.N.S + q.p) := Nat.mul_le_mul_right _ pays

end RangeLIS.Curve.Ind.Tall
