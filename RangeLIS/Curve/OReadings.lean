import RangeLIS.Curve.OAcrossGood

/-!
# `values`, `grab`, `kept`, and how often the reference is new

**Paper:** `lem:low-step`.

`Stand.values_`: the opening of `t` and the difference since then.  `Stand.grab_`: the private opening, `≲ P_A = save p / S`.
`Stand.kept_`: the last opening until `t`; at most `H ≲ P_C` events since then.  `Stand.fresh`: two openings are `H` events apart, and `S V y ≲ S H` pays the longest chain.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Low

open Steps
open RangeLIS.Curve.Ind
open RangeLIS.BelowHalf.Meet (Shape Mat)
open RangeLIS.PaperText.Below (bits)

variable {A : Maker} {Y : Spec A} {W : Truth} {I : Ind.Place} {N : Ind.Num} {C : Box} {p u now : ℕ} {Z : List PaperText.Below.Pt} {M' : Ind.Num} {κ₀ K κ nn : ℕ} {D : ℕ} {x : Cross A} {O : List Begin} {kl : Bool → List (Kid A)} {rs : Bool → ℕ → Script A}

/-- `P_A` of the low cell. -/
def ac (N : Ind.Num) (p : ℕ) : ℕ := N.save * p / N.S

/-- **The artificial exit is the score.** -/
theorem Stand.exit (h : Stand Y W I N C p u now Z M' κ₀ K κ nn D x O kl rs) {e : Entry} {t κ' : ℕ} (hr : e.Reads (full C.r₁ C.c₁ C.r₁ C.c₂) (fwdF W I C (rowG W I N C p Z false) (rowC W I N C p Z false) t (rowG W I N C p Z false)) κ') :
    e.Reads (full C.r₁ C.c₁ C.c₁ C.c₂) (I.score W t) κ' := fun i k f => by
  have q := feas_full.1 f
  have od := h.env.order
  obtain ⟨a, b⟩ := hr i k (feas_full'.2 ⟨q.1, by omega, q.2.2⟩)
  refine ⟨a.trans ?_, b⟩
  have ok : (at_ W I C (rowG W I N C p Z false) (rowC W I N C p Z false) t t).Ok := h.env.ok le_rfl
  have := Low.exact ok false (i := i) (j := k) q.1 q.2.1
  rw [at_T (d := false) h.env.one h.env.run le_rfl h.env.cuts] at this
  exact this

theorem Stand.values_ (h : Stand Y W I N C p u now Z M' κ₀ K κ nn D x O kl rs) {t : ℕ} (h1 : u ≤ t) (h2 : t ≤ D) (L : List (ℤ × ℤ)) (hL : ∀ y ∈ L, (full C.r₁ C.c₁ C.c₁ C.c₂).Feas y.1 y.2) (ord : OrderedPts L) :
    (x.valuesT t L).val = L.map (fun y => I.score W t y.1 y.2) ∧ (x.valuesT t L).cost ≤ readU nn K κ * (1 + L.length) + readU nn K κ * pc N p := by
  obtain ⟨j, hj, j1, j2, j3, j4, j5⟩ := h.at h1 h2
  obtain ⟨o1, o2⟩ := h.live.inv.book.rep.get h.big.2.2.1 (k := j) (by have := h.live.inv.book.rep.len; omega)
  rw [List.getElem?_eq_getElem hj] at o1
  obtain ⟨ρ, a, b⟩ := h.part hj le_rfl j3 j5 h2
  have ev : (x.valuesT t L).val = (lowPointsT (famReadT O[j].exit) (x.partT j O[j].date t).val L).val := by
    unfold Cross.valuesT; simp only [val_bind, j1, o1]
  have ec : (x.valuesT t L).cost = (x.atT t).cost + ((x.opens.get j).cost + ((x.partT j O[j].date t).cost + (lowPointsT (famReadT O[j].exit) (x.partT j O[j].date t).val L).cost)) := by
    unfold Cross.valuesT; simp only [val_bind, cost_bind, j1, o1]
  have E := h.env
  have T0 : (at_ W I C (rowG W I N C p Z false) (rowC W I N C p Z false) O[j].date t).T false = I.score W O[j].date := at_T (d := false) E.one E.run j3 E.cuts
  have T1 : (at_ W I C (rowG W I N C p Z false) (rowC W I N C p Z false) O[j].date t).T true = I.score W t := at_T (d := true) E.one E.run j3 E.cuts
  have pg := h.live.inv.pages _ (List.getElem_mem hj)
  obtain ⟨r1, r2⟩ := lowPointsGood (at_ W I C (rowG W I N C p Z false) (rowC W I N C p Z false) O[j].date t) (famReadT O[j].exit) (x.partT j O[j].date t).val (κ + lowScreenGood.1.unit nn 0) _ ρ
    (by rw [T0]; exact fun i k f => ⟨(h.exit pg.exit i k f).1, (h.exit pg.exit i k f).2.trans (by omega)⟩) (by rw [T0, T1]; exact a.up (by omega) le_rfl le_rfl) L hL ord
  refine ⟨by rw [ev, r1, T1], ?_⟩
  rw [ec]
  have b' : ρ + (x.partT j O[j].date t).cost ≤ partV nn K κ * pc N p := b
  have hQ : readU nn K κ = 100 * (partV nn K κ + lifeGood.1.unit nn (lowScreenGood.1.unit nn 0 + periodGood.1.unit nn 0) + lowScreenGood.1.unit nn 0 + ap nn + tp nn + (K + 6 + κ) * (K + 1) + κ + 1) := rfl
  have c1 : partV nn K κ * pc N p ≤ readU nn K κ * pc N p := Nat.mul_le_mul_right _ (by omega)
  have c2 : (2 * (κ + lowScreenGood.1.unit nn 0) + 3 + ap nn + tp nn) * (1 + L.length) ≤ readU nn K κ * (1 + L.length) := Nat.mul_le_mul_right _ (by omega)
  have c3 : ap nn + tp nn ≤ (ap nn + tp nn) * (1 + L.length) := Nat.le_mul_of_pos_right _ (by omega)
  have c4 : (2 * (κ + lowScreenGood.1.unit nn 0) + 3 + ap nn + tp nn) * (1 + L.length) = (2 * (κ + lowScreenGood.1.unit nn 0) + 3) * (L.length + 1) + (ap nn + tp nn) * (1 + L.length) := by ring
  omega

/-- The constant of the private opening. -/
noncomputable def grabU (nn K : ℕ) : ℕ := 8 * (openGood.1.unit nn K + tp nn + 1) * (K + 1) * (600 * K ^ 4)

theorem Stand.grab_ (h : Stand Y W I N C p u now Z M' κ₀ K κ nn D x O kl rs) {t : ℕ} (h1 : u ≤ t) (h2 : t ≤ D) :
    (x.grabT t).cost ≤ grabU nn K * ac N p ∧ (famReadT (x.grabT t).val).Reads (full C.r₁ C.c₁ C.c₁ C.c₂) (I.score W t) κ := by
  have hS := h.fit.S
  obtain ⟨-, a, b⟩ := view_spec h.live.inv h.env h.hK ⟨hS.1, by omega, h.fit.one.2.2.2⟩ h.upto ⟨h.big.1, by have := h.big.2.1; omega, h.big.2.2.2⟩ h.kap h1 h2
  constructor
  · have e : (x.grabT t).cost = (x.viewT t).cost + 0 := rfl
    have r := h.cell.rows_price (K := K) h.fit h.hK
    have sp : N.S ≤ N.save * p := by
      have l := h.cell.large
      have : N.S ≤ N.S ^ 2 := Nat.le_self_pow (by norm_num) _
      exact (this.trans l.le).trans (Nat.le_mul_of_pos_left _ h.fit.pos)
    generalize rowQ W I C (rowC W I N C p Z false) (rowC W I N C p Z true) u now N.S M'.save K (rowG W I N C p Z false) (rowG W I N C p Z true) + (1 + rowG W I N C p Z false + rowG W I N C p Z true) * (vb N p W.n + 1) = R at r b
    have q : R ≤ 2 * (300 * K ^ 4) * (N.save * p / N.S) := mul_div_two (show 0 < N.S by omega) sp r
    rw [e, Nat.add_zero]
    calc (x.viewT t).cost ≤ 8 * (openGood.1.unit nn K + tp nn + 1) * (K + 1) * R := b
      _ ≤ 8 * (openGood.1.unit nn K + tp nn + 1) * (K + 1) * (2 * (300 * K ^ 4) * (N.save * p / N.S)) := Nat.mul_le_mul_left _ q
      _ = _ := by unfold grabU ac; ring
  · exact h.exit a.exit

theorem Stand.kept_ (h : Stand Y W I N C p u now Z M' κ₀ K κ nn D x O kl rs) {t : ℕ} (h1 : u ≤ t) (h2 : t ≤ D) : let v := (x.lastT t).val
    (u ≤ v ∧ v ≤ t) ∧ ((span I C u).own W v t).length ≤ 16 * pc N p ∧ (x.lastT t).cost ≤ ap nn + tp nn ∧ (x.keptT v).Reads (full C.r₁ C.c₁ C.c₁ C.c₂) (I.score W v) (ap nn + tp nn + κ) := by
  intro v
  obtain ⟨j, hj, a1, a2, a3, a4, a5, a6⟩ := last_spec h.live h.big.2.2.1 h1
  obtain ⟨j', hj', b1, -, b3, b4, b5⟩ := h.at h1 h2
  obtain rfl : j' = j := b1.symm.trans a1
  have ev : v = O[j'].date := a5
  have uj := (h.live.inv.past _ (List.getElem_mem hj)).1
  have s2 : 0 < N.S ^ 2 := Nat.pow_pos (by have := h.fit.S.2; omega)
  rw [ev]
  refine ⟨⟨uj, a3⟩, (h.within hj a3 b5 h2).trans ?_, a6, fun i k f => ?_⟩
  · show period N p ≤ 2 * 8 * (N.lo * p / N.S ^ 2)
    refine mul_div_two s2 (h.cell.large.le.trans (Nat.le_mul_of_pos_left _ h.lo_pos)) (h.period_up.2.trans ?_)
    have : N.D ≤ 4 * N.lo := (Nat.le_mul_of_pos_left _ (by omega)).trans h.lo.rows
    calc 2 * (N.D * p) ≤ 2 * (4 * N.lo * p) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ this)
      _ = _ := by ring
  · obtain ⟨p1, p2⟩ := atT_spec h.live.inv.book h.big.2.2.1 hj (le_refl O[j'].date) fun i hi l => h.live.inv.book.lt _ _ l
    obtain ⟨o1, o2⟩ := h.live.inv.book.rep.get h.big.2.2.1 (k := j') (by have := h.live.inv.book.rep.len; omega)
    rw [List.getElem?_eq_getElem hj] at o1
    obtain ⟨r1, r2⟩ := h.exit (h.live.inv.pages _ (List.getElem_mem hj)).exit i k f
    have e1 : (x.keptT O[j'].date i k).val = (famReadT O[j'].exit i k).val := by unfold Cross.keptT; simp only [val_bind, p1, o1]
    have e2 : (x.keptT O[j'].date i k).cost = (x.atT O[j'].date).cost + ((x.opens.get j').cost + (famReadT O[j'].exit i k).cost) := by unfold Cross.keptT; simp only [val_bind, cost_bind, p1, o1]
    exact ⟨e1.trans r1, by rw [e2]; omega⟩

/-- **A new reference is `H` events after the old one, and they pay the longest chain.** -/
theorem Stand.fresh (h : Stand Y W I N C p u now Z M' κ₀ K κ nn D x O kl rs) {t t' : ℕ} (h1 : u ≤ t) (h2 : t ≤ t') (_ : t' ≤ D) : let v := (x.lastT t).val; let v' := (x.lastT t').val
    v < v' → (I.score W v' C.r₁ C.c₂).toNat + 1 ≤ 21 * N.S * ((span I C u).own W v v').length := by
  intro v v' lt
  obtain ⟨i, hi, -, -, a3, a4, a5, -⟩ := last_spec h.live h.big.2.2.1 h1
  obtain ⟨j, hj, -, -, b3, b4, b5, -⟩ := last_spec h.live h.big.2.2.1 (h1.trans h2)
  have ev : v = O[i].date := a5
  have ev' : v' = O[j].date := b5
  rw [ev, ev'] at lt ⊢
  have ij : i < j := by
    rcases Nat.lt_or_ge i j with l | l
    · exact l
    · rcases Nat.eq_or_lt_of_le l with e | l
      · subst e; omega
      · have := h.live.inv.book.lt hj hi l; omega
  have hi' : i + 1 < O.length := by omega
  have g1 := (h.live.gaps i hi').1
  have l1 : O[i].date ≤ O[i + 1].date := (h.live.inv.book.lt _ _ (Nat.lt_succ_self i)).le
  have l2 : O[i + 1].date ≤ O[j].date := by
    rcases Nat.lt_or_ge (i + 1) j with l | l
    · exact (h.live.inv.book.lt _ _ l).le
    · have : i + 1 = j := by omega
      subst this; exact le_rfl
  have ge : period N p ≤ ((span I C u).own W O[i].date O[j].date).length := by rw [Ind.Place.own_split l1 l2, List.length_append, g1]; omega
  have pj := h.live.inv.past _ (List.getElem_mem hj)
  have top := h.env.low O[j].date pj.1 (pj.2.trans h.upto)
  have vb1 := h.cell.vb_le h.fit
  have hS := h.fit.S.2
  have f := h.fit.save
  have vd : N.V ≤ 4 * N.D := by
    have : N.V ≤ N.L * N.V := Nat.le_mul_of_pos_left _ h.fit.one.2.1
    omega
  have num : vb N p W.n ≤ 20 * N.S * period N p := by
    refine Nat.le_of_mul_le_mul_right (vb1.trans ?_) (show 0 < N.S by omega)
    calc 5 * (N.V * p) ≤ 5 * (4 * N.D * p) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ vd)
      _ = 20 * (N.D * p) := by ring
      _ ≤ 20 * (period N p * N.S ^ 2) := Nat.mul_le_mul_left _ (period_le (by omega))
      _ = _ := by ring
  have one : 1 ≤ N.S * period N p := Nat.mul_pos (by omega) h.period_up.1
  have fin : 21 * N.S * period N p ≤ 21 * N.S * ((span I C u).own W O[i].date O[j].date).length := Nat.mul_le_mul_left _ ge
  have e1 : 21 * N.S * period N p = 20 * N.S * period N p + N.S * period N p := by ring
  have : (I.score W O[j].date C.r₁ C.c₂).toNat ≤ vb N p W.n := by omega
  omega

end RangeLIS.Curve.Low
