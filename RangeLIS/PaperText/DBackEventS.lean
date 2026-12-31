import RangeLIS.PaperText.DBackEvent

/-! # "Every single assignment: copies in the background", 11: one event on the stored state

`eventW_spec`, as `eventT_spec` (`CTimeEventS.lean`): if all stored objects are right before the event, and the point sets of the true history are covered, those of the unfinished copies included,
then all stored objects are right after it, **and the event takes at most `eventPrice` steps**: no build is paid within one event. -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText Steps Background DynLIS.CubeOuter.Slow

variable {c : Par} {Q τ b1 lam β B g : ℕ} {b2 : ℕ → ℕ → ℕ} {χ : Fin Q → ℕ} {Sc : Scores c.S c.M c.Y τ b1 b2} {Dc : Dict c.Y τ}

theorem skEventW_cop (c : Par) (s : SkelW) (h : ℕ) (v : Option ℤ) :
    (c.skEventW s h v).cop = Function.update s.cop (c.blockOf h) (if (c.newSet s.toSkel h v :: s.job (c.blockOf h)).length - 1 = qq c.S then c.newSet s.toSkel h v :: s.job (c.blockOf h)
      else c.newSet s.toSkel h v :: s.cop (c.blockOf h)) ∧
    (c.skEventW s h v).job = Function.update s.job (c.blockOf h) (if (c.newSet s.toSkel h v :: s.job (c.blockOf h)).length - 1 = qq c.S then [c.newSet s.toSkel h v]
      else c.newSet s.toSkel h v :: s.job (c.blockOf h)) := by
  unfold Par.skEventW; dsimp only; split_ifs <;> exact ⟨rfl, rfl⟩

/-- **One event on the stored state.** -/
theorem eventW_spec (hS : 2 ≤ c.S) (hl : 1 ≤ lam) (hlam : c.Y + 1 ≤ 2 ^ lam) (hB1 : b1 ≤ B) (hB : ∀ D r, IsScale c.S c.M D → 2 * c.S ≤ D → r * D ≤ c.M → b2 D r ≤ B)
    (hg : IsBudget c Q lam τ B β g) (Jb : RowBuilder c Q Sc Dc lam β) {s : SkelW} (hs : SkInvW c s) {h : ℕ} {v : Option ℤ} {up : Bool} (hlg : Legal c.n c.U s.A h v up)
    (hcov : ∀ p ∈ (c.skEventW s h v).pairs, Covered c.S c.M c.Y p.1 χ p.2) {T : WSt c Q Sc Dc} (hT : RepW c χ Sc Dc lam g s T) :
    RepW c χ Sc Dc lam g (c.skEventW s h v) (eventW Jb χ (4 * c.S * Q + c.S + 2) g h v up T).val ∧ (eventW Jb χ (4 * c.S * Q + c.S + 2) g h v up T).cost ≤ eventPrice c g := by
  have hS1 : 1 ≤ c.S := by omega
  obtain ⟨k1, k2, k3, k4⟩ := Par.blockOf_spec c hS1 hlg.1 hlg.2.1
  obtain ⟨-, i2, -, i4, i5, i6⟩ := skEventW_inv hS hs hlg
  obtain ⟨p1, p2, p3⟩ := hlg.profs hS1 hs.small
  have hC : Change c up (c.blockOf h) s.A (Function.update s.A h v) := ⟨hs.small, hlg.small hs.small, (hlg.blocks hS1).1, p1, p2, p3⟩
  have hcov' : ∀ p ∈ s.pairs, Covered c.S c.M c.Y p.1 χ p.2 := fun p hp => hcov p (i2 hp)
  have gC : GoodHist c.S c.M c.Y χ (c.newSet s.toSkel h v :: s.cop (c.blockOf h)) := i5.good hcov
  have gJ : GoodHist c.S c.M c.Y χ (c.newSet s.toSkel h v :: s.job (c.blockOf h)) := i6.good hcov
  have hpt := hlg.evPt hS1
  dsimp only at hpt
  obtain ⟨⟨a1, a2, a3, a4, a5⟩, rws, jbs, rw0, jb0⟩ := hT
  change Cells c s.A T.A at a1; change T.tl.size = _ at a2; change T.cp.size = _ at a3; change ∀ j ≤ c.n', Dc.rep (c.tails s.A j) T.tl[j]! at a4
  change ∀ j, 1 ≤ j → j ≤ c.n' → Stored c χ Sc Dc lam (s.cop j) (cnt (c.tails s.A (j-1))) T.cp[j]! at a5
  have eA : T.A[h]! = s.A h := a1.2 h hlg.1 hlg.2.1
  have same : ∀ j < c.blockOf h, c.tails (Function.update s.A h v) j = c.tails s.A j := fun j hj => tailsOf_congr fun z _ => p1 j hj z
  obtain ⟨esc, esj⟩ := skEventW_cop c s h v
  have f1 := fun {z} (hz : z ≤ c.Y) => fo_tails hS1 hs.small k1 hz
  have f2 := fun {z} (hz : z ≤ c.Y) => fo_tails hS1 hC.small' k1 hz
  have cells' : Cells c (Function.update s.A h v) (T.A.setIfInBounds h v) := by
    refine ⟨by rw [Array.size_setIfInBounds, a1.1], fun j j1 j2 => ?_⟩
    rw [get_set _ _ _ _ (by rw [a1.1]; have := hlg.2.1; omega)]
    by_cases e : j = h
    · subst e; rw [ite_eq_left rfl, Function.update_self]
    · rw [ite_eq_right e, Function.update_of_ne e]; exact a1.2 j j1 j2
  obtain ⟨q1, q2⟩ := row_put (rw0 _ k1 k2) hS1 k1 k3 k4 hlg.2.1 v
  have rowo : ∀ j, 1 ≤ j → j ≤ c.n' → j ≠ c.blockOf h → RowOk c (Function.update s.A h v) j T.rw[j]! := fun j j1 j2 j3 => row_same (rw0 j j1 j2) fun i h1 h2 => Function.update_of_ne (fun e => by
    subst e
    rcases Nat.lt_or_gt_of_ne j3 with h3 | h3
    · have := Nat.mul_le_mul_right c.M (show j ≤ c.blockOf i - 1 by omega); omega
    · have := Nat.mul_le_mul_right c.M (show c.blockOf i ≤ j - 1 by omega); omega) _ _
  have hyo := hs.young _ k1 k2
  have hdC := (hs.cop _ k1 k2).head; have hdJ := (hs.job _ k1 k2).head
  have gC0 := (hs.cop _ k1 k2).good hcov'; have gJ0 := (hs.job _ k1 k2).good hcov'
  have cons : ∀ {H : Hist}, H.head? = some (blk c.M (pts c.n c.U s.A) (c.blockOf h)) → ∃ r, H = blk c.M (pts c.n c.U s.A) (c.blockOf h) :: r := fun {H} g1 => by
    rcases hq : H with _ | ⟨x, r⟩
    · rw [hq] at g1; simp at g1
    · rw [hq] at g1; exact ⟨r, by rw [Option.some.inj g1]⟩
  obtain ⟨r, hr⟩ := cons hdC; obtain ⟨r', hr'⟩ := cons hdJ
  have st := a5 _ k1 k2; have jo := jb0 _ k1 k2
  have hco := fun k (h1 : c.blockOf h < k) (h2 : k ≤ c.n') => And.intro (hs.cop k (by omega) h2).head ((hs.cop k (by omega) h2).good hcov')
  have hjo := fun k (h1 : c.blockOf h < k) (h2 : k ≤ c.n') => And.intro (hs.job k (by omega) h2).head ((hs.job k (by omega) h2).good hcov')
  have eN : c.newSet s.toSkel h v = blk c.M (pts c.n c.U (Function.update s.A h v)) (c.blockOf h) := rfl
  have pr := cnt_tails hS1 hs.small (c.blockOf h - 1)
  unfold eventW
  simp only [val_bind, cost_bind, cost_tick, val_writeA, cost_writeA, val_pure, cost_pure, add_zero]
  rw [eA]
  rw [← eN] at hpt f2
  have ek := same (c.blockOf h - 1) (by omega)
  have trk : Dc.rep (c.tails (Function.update s.A h v) (c.blockOf h - 1)) T.tl[c.blockOf h - 1]! := by rw [ek]; exact a4 _ (by omega)
  rw [hr] at st gC gC0 esc; rw [hr'] at jo gJ gJ0 esj hyo esc
  generalize evPt c h (if up then v else s.A h) = p at *
  have inn := innerW_spec (B := B) (β := β) hS hl hlam hB1 hB hg Jb (χ := χ) hC.small' q1 k1 k2 trk (p := p) (up := up) eN (by rw [ek]) gC0 gC gJ0 gJ
    ⟨rfl, _, rfl, by rw [← ek]; exact trk, pr.1, hpt⟩ st jo hyo
  dsimp only at inn
  generalize (putS v T.rw[c.blockOf h]! (h - ((c.blockOf h - 1) * c.M + 1))) = row at *
  generalize innerW Jb χ (4 * c.S * Q + c.S + 2) g (c.blockOf h) row.val T.tl[c.blockOf h - 1]! p up T.cp[c.blockOf h]! T.jb[c.blockOf h]! = E at *
  obtain ⟨l1, l2, l3, l4, l5⟩ := inn
  have ksz : c.blockOf h < T.cp.size := by rw [a3]; omega
  have ksz' : c.blockOf h < T.jb.size := by rw [jbs]; omega
  obtain ⟨y1, y2, y3, y4, y5, y6, y7⟩ := loopW_spec (B := B) (β := β) (Sc := Sc) (Dc := Dc) (χ := χ) hS hC (cop := s.cop) (job := s.job) hco hjo hl hlam hB1 hB hg (c.n' + 1) (c.blockOf h) E.val.2.1 T.tl
    (T.cp.setIfInBounds (c.blockOf h) E.val.1) (T.jb.setIfInBounds (c.blockOf h) E.val.2.2) le_rfl k2 (by omega) a2 (by rw [Array.size_setIfInBounds, a3]) (by rw [Array.size_setIfInBounds, jbs])
    (fun j hj => by rw [same j hj]; exact a4 j (by omega)) (fun j _ hj => a4 j hj) (fun j j1 j2 => by omega)
    (fun j j1 j2 => by rw [get_set _ _ _ _ ksz, get_set _ _ _ _ ksz', ite_eq_right (by omega), ite_eq_right (by omega)]; exact ⟨a5 j (by omega) j2, jb0 j (by omega) j2⟩) l1 (fun z hz => by
      rw [l2 z hz]
      have e1 := f1 hz; have e2 := f2 hz
      rw [ek] at e2
      rw [e1, e2]; exact_mod_cast Iff.rfl)
  generalize loopW c Sc Dc (4 * c.S * Q + c.S + 2) g up (c.n' + 1) (c.blockOf h) E.val.2.1 T.tl (T.cp.setIfInBounds (c.blockOf h) E.val.1) (T.jb.setIfInBounds (c.blockOf h) E.val.2.2) = O at *
  have all : ∀ j, 1 ≤ j → j ≤ c.n' → Stored c χ Sc Dc lam ((c.skEventW s h v).cop j) (cnt (c.tails (Function.update s.A h v) (j-1))) O.val.2.1[j]! ∧
      JobInv c χ Sc Dc lam g ((c.skEventW s h v).job j) (cnt (c.tails (Function.update s.A h v) (j-1))) O.val.2.2[j]! := fun j j1 j2 => by
    rw [esc, esj]
    rcases lt_trichotomy j (c.blockOf h) with h1 | h1 | h1
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), (y6 j (by omega)).1, (y6 j (by omega)).2, get_set _ _ _ _ ksz, get_set _ _ _ _ ksz', ite_eq_right (by omega),
        ite_eq_right (by omega), same (j-1) (by omega)]
      exact ⟨a5 j j1 j2, jb0 j j1 j2⟩
    · rw [h1, Function.update_self, Function.update_self, (y6 _ le_rfl).1, (y6 _ le_rfl).2, get_set _ _ _ _ ksz, get_set _ _ _ _ ksz', ite_eq_left rfl, ite_eq_left rfl, ek]
      exact ⟨l3, l4⟩
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact y5 j h1 j2
  refine ⟨⟨⟨by rw [i4]; exact cells', y1, y2, fun j hj => by rw [i4]; exact y4 j hj, fun j j1 j2 => by rw [i4]; exact (all j j1 j2).1⟩, by rw [Array.size_setIfInBounds, rws], y3, fun j j1 j2 => ?_,
    fun j j1 j2 => by rw [i4]; exact (all j j1 j2).2⟩, ?_⟩
  · rw [i4, get_set _ _ _ _ (by rw [rws]; omega)]
    split_ifs with e
    · rw [e]; exact q1
    · exact rowo j j1 j2 e
  · have cst : (c.n' + 1 - c.blockOf h) * (3 * g + 7) ≤ c.n' * (3 * g + 7) := Nat.mul_le_mul_right _ (by omega)
    unfold eventPrice; omega

end RangeLIS.PaperText.Cube
