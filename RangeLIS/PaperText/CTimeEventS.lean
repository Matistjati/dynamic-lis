import RangeLIS.PaperText.CTimeEvent

/-! # Time, 29: one event on the stored state: the invariant, and the steps

`eventT_spec`: if all stored objects are right before the event, and the point sets of the true history are covered, then all stored objects are right after it, and the steps are the
price of a local event, `n'+1` times the price of an external one, and `β` if the block is built again. -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText Steps

variable {c : Par} {Q τ b1 lam β B : ℕ} {b2 : ℕ → ℕ → ℕ} {χ : Fin Q → ℕ}

/-- The price of a local event, for `M = S²` and the cap `4SQ+S+2`. -/
def locPrice (Q S M lam τ B : ℕ) : ℕ := 12200 * ((Q + 1) * (Nat.log 2 M + 1) * (lam ^ 2 * (lam + 2 * τ)) * (B + (4 * S * Q + S + 2) + S + S + 2)) + 2 * τ + 3

theorem IsCopy.congrV {S M Y : ℕ} {Sc : Scores S M Y τ b1 b2} {V V' : View Q} {ag : ℕ} {K0 K0' : Finset ℕ} {G : Cp Q Sc} (e : V = V') (e0 : K0 = K0')
    {P0 P K f} (e1 : V = ⟨S, M, Y, P0, χ, P, K, f⟩) {P0' P' K' f'} (e2 : V' = ⟨S, M, Y, P0', χ, P', K', f'⟩)
    (h : IsCopy (⟨S, M, Y, P0, χ, P, K, f⟩ : View Q) Sc ag K0 lam G) : IsCopy (⟨S, M, Y, P0', χ, P', K', f'⟩ : View Q) Sc ag K0' lam G := by
  have : (⟨S, M, Y, P0, χ, P, K, f⟩ : View Q) = ⟨S, M, Y, P0', χ, P', K', f'⟩ := by rw [← e1, ← e2, e]
  simp only [View.mk.injEq, true_and] at this
  obtain ⟨rfl, rfl, rfl, rfl⟩ := this
  subst e0; exact h

/-- **The local event of `Event`**: the new slot and the interval. -/
theorem local_slot {Sc : Scores c.S c.M c.Y τ b1 b2} {Dc : Dict c.Y τ} (hS : 2 ≤ c.S) {P P' : Finset (ℕ × ℕ)} {r : Hist} {p : ℕ × ℕ} {up : Bool} {f : ℕ → ℕ} (hf : IsProf c.Y f)
    (g1 : GoodHist c.S c.M c.Y χ (P :: r)) (g0 : GoodHist c.S c.M c.Y χ (P' :: P :: r)) (h : if up then p ∉ P ∧ P' = insert p P else p ∉ P' ∧ P = insert p P')
    (hl : 1 ≤ lam) (hlam : c.Y + 1 ≤ 2 ^ lam) (hB1 : b1 ≤ B) (hB : ∀ D r, IsScale c.S c.M D → 2 * c.S ≤ D → r * D ≤ c.M → b2 D r ≤ B)
    {s : Slot Q Sc Dc} (hs : Stored c χ Sc Dc lam (P :: r) f s) {rf : ℕ → Steps ℤ} (hrf : ∀ x ≤ c.Y, (rf x).val = (f x : ℤ) ∧ (rf x).cost ≤ τ) :
    let R := localS Sc rf (4 * c.S * Q + c.S + 2) p (!(Dc.mem s.ks p.2).val) up s.G
    Stored c χ Sc Dc lam (P' :: P :: r) f ⟨R.val.1, (Dc.ins s.ks p.2).val, s.age + 1⟩ ∧
    (∀ a b, R.val.2 = some (a, b) → a ≤ b ∧ b ≤ c.Y) ∧ (∀ z ≤ c.Y, InI R.val.2 z ↔ fo c.M P' f z ≠ fo c.M P f z) ∧
    (Dc.mem s.ks p.2).cost + R.cost + (Dc.ins s.ks p.2).cost + 3 ≤ locPrice Q c.S c.M lam τ B := by
  intro R
  have hp2 : p.2 ≤ c.Y + 1 := by
    cases up with
    | true => rw [ite_eq_left rfl] at h; exact Nat.le_succ_of_le ((g0.pts P' (by simp)).key p (by rw [h.2]; exact mem_insert_self _ _)).2
    | false => rw [ite_eq_right Bool.false_ne_true] at h; exact Nat.le_succ_of_le ((g1.pts P (by simp)).key p (by rw [h.2]; exact mem_insert_self _ _)).2
  obtain ⟨m1, m2⟩ := Dc.mem_ok hs.ks p.2 hp2
  obtain ⟨i1, i2⟩ := Dc.ins_ok hs.ks p.2 hp2
  have ok := event_ok (new := !(Dc.mem s.ks p.2).val) hS hf g1 g0 h (by rw [Bool.not_eq_true', ← m1, Bool.not_eq_true])
  obtain ⟨w1, w2, w3, w4⟩ := localS_spec (C := viewOf c.S c.M c.Y χ (P :: r) P f) (B := B) ok hs.copy (rf := rf) hrf (show (P :: r).length - 1 < c.S by have := g0.age; simp only [List.length_cons] at this ⊢; omega) hl hlam hB1 hB
  have eMS : c.M / c.S = c.S := by unfold Par.M; rw [pow_two]; exact Nat.mul_div_cancel _ (by omega)
  refine ⟨⟨?_, ?_, ?_⟩, w2, w3, ?_⟩
  · exact IsCopy.congrV (V := ((viewOf c.S c.M c.Y χ (P :: r) P f).key p.2).pts P') (V' := viewOf c.S c.M c.Y χ (P' :: P :: r) P' f) (view_next h) rfl rfl rfl w1
  · change Dc.rep (Hist.keys (P' :: P :: r)) _; rw [← keys_cons h]; exact i1
  · change s.age + 1 = _; rw [hs.age]; simp
  · change R.cost ≤ 12200 * ((Q + 1) * (Nat.log 2 c.M + 1) * (lam ^ 2 * (lam + 2 * τ)) * (B + (4 * c.S * Q + c.S + 2) + c.M / c.S + c.S + 2)) at w4
    rw [eMS] at w4; unfold locPrice; omega

variable {Sc : Scores c.S c.M c.Y τ b1 b2} {Dc : Dict c.Y τ}

/-- **One event on the stored state.** -/
theorem eventT_spec (Bd : Builder c Q Sc Dc lam β) (hS : 2 ≤ c.S) (hl : 1 ≤ lam) (hlam : c.Y + 1 ≤ 2 ^ lam) (hB1 : b1 ≤ B)
    (hB : ∀ D r, IsScale c.S c.M D → 2 * c.S ≤ D → r * D ≤ c.M → b2 D r ≤ B) {s : Skel} (hs : SkInv c s) {h : ℕ} {v : Option ℤ} {up : Bool} (hlg : Legal c.n c.U s.A h v up)
    (hcov : ∀ p ∈ (c.skEvent s h v).pairs, Covered c.S c.M c.Y p.1 χ p.2) {T : TSt c Q Sc Dc} (hT : RepT c χ Sc Dc lam s T) :
    RepT c χ Sc Dc lam (c.skEvent s h v) (eventT Sc Dc Bd χ (4 * c.S * Q + c.S + 2) h v up T).val ∧
    (eventT Sc Dc Bd χ (4 * c.S * Q + c.S + 2) h v up T).cost ≤ locPrice Q c.S c.M lam τ B + (c.n' * extPrice Q c.M lam τ + 1) +
      (if (c.newSet s h v :: s.cop (c.blockOf h)).length - 1 = c.S / 2 then β + 1 else 0) := by
  have hS1 : 1 ≤ c.S := by omega
  obtain ⟨k1, k2, -, -⟩ := Par.blockOf_spec c hS1 hlg.1 hlg.2.1
  obtain ⟨i1, i2, -, i4, i5, i6⟩ := skEvent_inv hS hs hlg
  obtain ⟨p1, p2, p3⟩ := hlg.profs hS1 hs.small
  have hC : Change c up (c.blockOf h) s.A (Function.update s.A h v) := ⟨hs.small, hlg.small hs.small, (hlg.blocks hS1).1, p1, p2, p3⟩
  have g0 : GoodHist c.S c.M c.Y χ (c.newSet s h v :: s.cop (c.blockOf h)) := good_of (by simp) i5 fun P hP => hcov _ (i6 P hP)
  have good : ∀ k, 1 ≤ k → k ≤ c.n' → (s.cop k).head? = some (Cube.blk c.M (pts c.n c.U s.A) k) ∧ GoodHist c.S c.M c.Y χ (s.cop k) := fun k h1 h2 => by
    have := hs.cop k h1 h2
    exact ⟨this.1, good_of (fun e => by rw [e] at this; simp at this) this.2.1 fun P hP => hcov _ (i2 (this.2.2.2 P hP))⟩
  obtain ⟨g1, g1'⟩ := good _ k1 k2
  have hpt := hlg.evPt hS1
  dsimp only at hpt
  have eA : T.A[h]! = s.A h := hT.cells.2 h hlg.1 hlg.2.1
  have st := hT.cp _ k1 k2
  have same : ∀ j < c.blockOf h, c.tails (Function.update s.A h v) j = c.tails s.A j := fun j hj => tailsOf_congr fun z _ => p1 j hj z
  have esk : (c.skEvent s h v).cop = Function.update s.cop (c.blockOf h)
      (if (c.newSet s h v :: s.cop (c.blockOf h)).length - 1 = c.S / 2 then [c.newSet s h v] else c.newSet s h v :: s.cop (c.blockOf h)) := by
    unfold Par.skEvent; dsimp only; split_ifs <;> rfl
  have f1 := fun {z} (hz : z ≤ c.Y) => fo_tails hS1 hs.small k1 hz
  have f2 := fun {z} (hz : z ≤ c.Y) => fo_tails hS1 hC.small' k1 hz
  have eN : c.newSet s h v = blk c.M (pts c.n c.U (Function.update s.A h v)) (c.blockOf h) := rfl
  have cells' : Cells c (Function.update s.A h v) (T.A.setIfInBounds h v) := by
    refine ⟨by rw [Array.size_setIfInBounds, hT.cells.1], fun j j1 j2 => ?_⟩
    rw [get_set _ _ _ _ (by rw [hT.cells.1]; have := hlg.2.1; omega)]
    by_cases e : j = h
    · subst e; rw [ite_eq_left rfl, Function.update_self]
    · rw [ite_eq_right e, Function.update_of_ne e]; exact hT.cells.2 j j1 j2
  rw [← eN] at hpt f2
  have hage := st.age
  unfold eventT
  simp only [val_bind, cost_bind, cost_tick, val_writeA, cost_writeA]
  rw [eA]
  generalize evPt c h (if up then v else s.A h) = p at *
  generalize c.newSet s h v = P' at *
  generalize Function.update s.A h v = A' at *
  generalize c.blockOf h = k at *
  have trk : Dc.rep (c.tails s.A (k-1)) T.tl[k-1]! := hT.tl _ (by omega)
  obtain ⟨r, hr⟩ : ∃ r, s.cop k = Cube.blk c.M (pts c.n c.U s.A) k :: r := by
    rcases hq : s.cop k with _ | ⟨x, r⟩
    · rw [hq] at g1; simp at g1
    · rw [hq] at g1; exact ⟨r, by rw [Option.some.inj g1]⟩
  have ls := local_slot (B := B) (p := p) (up := up) (P' := P') (r := r) hS (cnt_tails hS1 hs.small (k-1)).1 (by rw [← hr]; exact g1') (by rw [← hr]; exact g0) hpt hl hlam hB1 hB
    (s := T.cp[k]!) (by rw [← hr]; exact st) (rf := Dc.rank T.tl[k-1]!) (fun z hz => Dc.rank_ok trk z hz)
  dsimp only at ls
  rw [← hr] at ls
  generalize localS Sc (Dc.rank T.tl[k-1]!) (4 * c.S * Q + c.S + 2) p (!(Dc.mem T.cp[k]!.ks p.2).val) up T.cp[k]!.G = R at *
  generalize Dc.mem T.cp[k]!.ks p.2 = me at *
  generalize Dc.ins T.cp[k]!.ks p.2 = ins at *
  obtain ⟨l1, l2, l3, l4⟩ := ls
  have ksz : k < T.cp.size := by rw [hT.cps]; omega
  obtain ⟨y1, y2, y3, y4, y5, y6⟩ := loopT_spec (Sc := Sc) (Dc := Dc) (χ := χ) hS hC (cop := s.cop) (fun j h1 h2 => good j (by omega) h2) hl hlam (c.n' + 1) k R.val.2 T.tl
    (T.cp.setIfInBounds k ⟨R.val.1, ins.val, T.cp[k]!.age + 1⟩) le_rfl k2 (by omega) hT.tls (by rw [Array.size_setIfInBounds, hT.cps])
    (fun j hj => by rw [same j hj]; exact hT.tl j (by omega)) (fun j _ hj => hT.tl j hj) (fun j j1 j2 => by omega)
    (fun j j1 j2 => by rw [get_set _ _ _ _ ksz, ite_eq_right (by omega)]; exact hT.cp j (by omega) j2) l2 (fun z hz => by
      rw [l3 z hz]
      have e1 := f1 hz; have e2 := f2 hz
      rw [same (k-1) (by omega)] at e2
      rw [e1, e2]; exact_mod_cast Iff.rfl)
  generalize loopT c Sc Dc up (c.n' + 1) k R.val.2 T.tl (T.cp.setIfInBounds k ⟨R.val.1, ins.val, T.cp[k]!.age + 1⟩) = O at *
  have cst : (c.n' + 1 - k) * extPrice Q c.M lam τ ≤ c.n' * extPrice Q c.M lam τ := Nat.mul_le_mul_right _ (by omega)
  have lt : ∀ j, 1 ≤ j → j < k → Stored c χ Sc Dc lam (s.cop j) (cnt (c.tails A' (j-1))) O.val.2[j]! := fun j j1 j2 => by
    rw [y5 j (by omega), get_set _ _ _ _ ksz, ite_eq_right (by omega), same (j-1) (by omega)]; exact hT.cp j j1 (by omega)
  have hlen : (P' :: s.cop k).length - 1 = T.cp[k]!.age + 1 := by
    have : 1 ≤ (s.cop k).length := by rw [hr]; simp
    rw [hage, List.length_cons]; omega
  rw [hlen]
  rw [hlen] at esk
  by_cases hr' : T.cp[k]!.age + 1 = c.S / 2
  · simp only [ite_eq_left hr', val_bind, cost_bind, val_writeA, cost_writeA, val_pure, cost_pure]
    rw [ite_eq_left hr'] at esk
    obtain ⟨b1', b2', b3'⟩ := Bd.ok (χ := χ) (k := k) hC.small' cells' k1 k2 (y3 (k-1) (by omega))
    rw [← eN] at b1' b2'
    generalize Bd.build χ (T.A.setIfInBounds h v) k O.val.1[k-1]! = W at *
    refine ⟨⟨by rw [i4]; exact cells', y1, by rw [Array.size_setIfInBounds, y2], fun j hj => by rw [i4]; exact y3 j hj, fun j j1 j2 => ?_⟩, by omega⟩
    rw [i4, esk, get_set _ _ _ _ (by rw [y2]; omega)]
    rcases lt_trichotomy j k with h1 | rfl | h1
    · rw [ite_eq_right (by omega), Function.update_of_ne (by omega)]; exact lt j j1 h1
    · rw [ite_eq_left rfl, Function.update_self]; exact ⟨b1', b2', rfl⟩
    · rw [ite_eq_right (by omega), Function.update_of_ne (by omega)]; exact y4 j h1 j2
  · simp only [ite_eq_right hr', val_pure, cost_pure]
    rw [ite_eq_right hr'] at esk
    refine ⟨⟨by rw [i4]; exact cells', y1, y2, fun j hj => by rw [i4]; exact y3 j hj, fun j j1 j2 => ?_⟩, by omega⟩
    rw [i4, esk]
    rcases lt_trichotomy j k with h1 | rfl | h1
    · rw [Function.update_of_ne (by omega)]; exact lt j j1 h1
    · rw [Function.update_self, y5 j le_rfl, get_set _ _ _ _ ksz, ite_eq_left rfl, same (j-1) (by omega)]; exact l1
    · rw [Function.update_of_ne (by omega)]; exact y4 j h1 j2

end RangeLIS.PaperText.Cube
