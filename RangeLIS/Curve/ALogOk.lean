import RangeLIS.Curve.ALogKit

/-!
# D2 and T4 for the logs alone: `log_ok`

**Paper:** `def:group`, `lem:regions`.

The programs of ADefs.lean satisfy the contract `Comp.LogOk`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Logs

open Steps
open RangeLIS.PaperText.Below (Ev bits)
open WaveLIS (Point)
open Little (listOf_sorted mem_listOf)

variable {W : Truth} {I : Place} {B now S K K' m : ℕ} {N : Num}

/-- A region of the logs is one of the contract. -/
theorem planOk_of (hW : W.Ok B) (h : I.D₀ ≤ now) (hm : m ≤ I.loc W now) {P : Plan} (F : Fresh N.S ⟨N, W.seed, bits W.n, I⟩ (qW W I) (vW W I now) m P) (nd : AtNode I.d I.e P.dom) : Comp.PlanOk W I N now m (I.date W m) P where
  node := nd
  recs := by rw [F.p, recs_of h hm]
  size := F.size
  list := by
    have w := F.dom.2
    have w1 : I.d ≤ P.dom.r₁ := w.1.1
    have w2 : P.dom.c₂ ≤ I.e := w.2.2
    rw [F.pts]
    exact ⟨fun c => by rw [mem_ptsOf, mem_sub ⟨w1, w2⟩, mem_pop]; unfold qW; rw [mem_listOf], ptsOf_sorted (listOf_sorted hW I (I.date W m))⟩

theorem good_mono {G : History} {w w' : ℕ} (h : G.Good w) (hw : w ≤ w') : G.Good w' where
  start := h.start
  born := h.born
  turn := h.turn
  cut s g hg := let c := h.cut s g hg; ⟨c.proper, c.sub, c.one, fun y => (c.few y).trans hw⟩
  names := h.names
  terms := h.terms
  event := h.event

/-- **D2 and T4 for the logs alone.** -/
theorem log_ok (B : ℕ) : Comp.LogOk B logTool := by
  obtain ⟨b, hb⟩ := nums B
  refine ⟨b, fun p st κ₀ K K' W I now Z mk hB hW hn hI h0 hnow hZ => ?_⟩
  obtain ⟨Λ, u⟩ := hb p st κ₀ K K' W I now hB hW hn hI h0 hnow
  obtain rfl : Z = qW W I 0 := sorted_ext hZ.2 (listOf_sorted hW I _) fun c => by rw [hZ.1]; unfold qW; rw [mem_listOf, Place.date_birth, mem_pop]
  intro fx vs X P S
  have L : Live (12 * W.n) (I.loc W now) fx (qW W I) (vW W I now) := live_of hW hI h0 st.N
  have hv : ∀ s < I.loc W now, vs[s]? = some (vW W I now s) := fun s hs => (step_at hW h0 hs).1
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9⟩ := price_up u.rate.eight u.one u.up
  have h8 := u.rate.eight
  have b7 : 1 ≤ bits W.n ^ 6 := Nat.one_le_pow _ _ (by have := seven_le_bits W.n; omega)
  have uS : 512 * bits W.n ^ 6 ≤ S := u.bins.2
  have hS : 1 ≤ S ∧ fx.N.S = S := ⟨by omega, rfl⟩
  set Qs := S / (256 * fx.b ^ 6) with hq
  have M0 : 0 < 256 * fx.b ^ 6 := by show 0 < 256 * bits W.n ^ 6; omega
  have hQ : 1 ≤ Qs := (Nat.one_le_div_iff M0).2 (by show 256 * bits W.n ^ 6 ≤ S; omega)
  have hQS : Qs ≤ S := Nat.div_le_self _ _
  have Y1 : S ≤ K' * S := Nat.le_mul_of_pos_left _ (by omega)
  -- the price of the new logs
  have put : ∀ {y s : ℕ}, 1 ≤ y → s ≤ 3 * Λ * y → 40 * (Λ * K) * s + 1 ≤ K' * y := fun {y s} hy hs => by
    calc 40 * (Λ * K) * s + 1 ≤ 40 * (Λ * K) * (3 * Λ * y) + y := Nat.add_le_add (Nat.mul_le_mul_left _ hs) hy
      _ = (120 * (Λ ^ 2 * K) + 1) * y := by ring
      _ ≤ K' * y := Nat.mul_le_mul_right _ (by omega)
  have c0 := start_cost L hS u.rate
  have eP0 : P 0 = (startT fx (qW W I 0)).val.2 := rfl
  have wait0 : (startT fx (qW W I 0)).val.1.wait = (startT fx (qW W I 0)).val.2 := by rw [(start_spec L hS.2).2.2.1]
  refine ⟨⟨fun q hq => ?_, ?_⟩, fun m hm nm => ?_⟩
  · rw [eP0] at hq
    have F := fresh_start L hS.2 q hq
    have pp := (start_spec L hS.2).2.1.parts
    rw [(start_spec L hS.2).2.2.1] at hq
    have := planOk_of hW h0 (Nat.zero_le _) F (parts_node pp .root _ (List.mem_map_of_mem hq))
    rwa [Place.date_birth] at this
  · exact c0.1.trans (Nat.mul_le_mul_right _ (by omega))
  obtain ⟨J, z, d⟩ := play (mk := mk) L hS hQ hq hv m hm nm
  have eH := hist_eq hW h0 hm J
  intro G
  have eG : G = hist I (vW W I now) (X m) (fun s => clip I (I.score W (I.date W s))) m := eH
  have GV : ∀ s ≤ m, G.V s = LogSt.V (X m) s := fun s hs => by rw [eG]; show LogSt.V (X m) (min s m) = _; rw [min_eq_left hs]
  refine ⟨⟨⟨?_, ?_⟩, ⟨Qs, ?_, ?_, ?_⟩, fun g => ?_⟩, fun m' hm' s hs => ?_, fun D h1 h2 hD M hMV hMG => kit_good hW hI h0 hm J hS.1 u h1 h2 hD hMV hMG, fun y => ?_, fun e => ?_, fun v hvm => ?_⟩
  · rw [eG]
    refine good_mono (w := K) (hist_good J (E := upTo mk m) (fun i hi => ?_) ?_ fun s hs => ?_) p5
    · rw [z] at hi; rw [d i hi]; exact List.getElem_mem hi
    · have t := nm.terms
      change ((upTo mk m).flatMap Gen.terms).map Term.name = List.range ((upTo mk m).flatMap Gen.terms).length at t
      rw [t]; exact List.nodup_range
    · have hs' : s < I.loc W now := by omega
      obtain ⟨_, _, _, _, t⟩ := step_at hW h0 hs'
      have k := event_mask (I := I) (listOf_sorted hW I _) (listOf_sorted hW I _) t
      obtain ⟨a1, _, a3⟩ := Place.date_spec (I := I) (W := W) h0 hs'.le
      obtain ⟨b1, _, b3⟩ := Place.date_spec (I := I) (W := W) h0 (show s + 1 ≤ I.loc W now from hs')
      rw [clip_list hW a1, clip_list hW b1, a3, b3]; exact k
  · rw [eG]; exact u.rate.levels.trans (by omega)
  · rw [eG]; exact hist_ruled J hS.1 hQ fun s => (recs_of h0 ((min_le_right s m).trans hm)).symm
  · show Qs * (256 * bits W.n ^ 6) ≤ S; exact Nat.div_mul_le_self _ _
  · have a : S < (256 * fx.b ^ 6) * (Qs + 1) := Nat.lt_mul_div_succ S M0
    have a' : (256 * fx.b ^ 6) * (Qs + 1) ≤ (256 * fx.b ^ 6) * (2 * Qs) := Nat.mul_le_mul_left _ (by omega)
    have a2 : (256 * fx.b ^ 6) * (2 * Qs) = (512 * fx.b ^ 6) * Qs := by ring
    have a3 : (512 * fx.b ^ 6) * Qs ≤ K' * Qs := Nat.mul_le_mul_right _ u.bins.1
    omega
  · rw [GV m le_rfl]; exact play_new L hS hQ hq hv hm nm g
  · have nm' := named_mono nm hm'
    obtain ⟨J', _, _⟩ := play (mk := mk) L hS hQ hq hv m' (hm'.trans hm) nm'
    have e' := hist_eq hW h0 (hm'.trans hm) J'
    rw [GV s (hs.trans hm')]
    refine Eq.trans ?_ (play_old L hS hQ hq hv hm' hm nm s hs)
    have := congrArg (fun G => G.V s) e'
    refine Eq.trans this ?_
    show LogSt.V _ (min s m') = _; rw [min_eq_left hs]
  · obtain ⟨e1, e2⟩ := sees_ok J y
    have lv : Nat.clog 2 (fx.I.e - fx.I.d + 1).toNat + 1 ≤ Λ := u.rate.levels
    rw [GV m le_rfl]
    exact ⟨e1, e2.trans (by omega)⟩
  · have f := nm.fits 0 (Nat.zero_le _)
    have F := fresh_start L hS.2
    have e1 : (startT fx (qW W I 0)).val.1.fx = fx := by rw [(start_spec L hS.2).2.2.1]
    refine (put_cost L (Nat.zero_le _) u.rate hS.1 u.one e1 (by rw [wait0]; exact F) (E := mk 0) (by rw [wait0]; exact f.imp fun _ _ x => ⟨x.1.1, x.2.2⟩)).trans (put (by omega) c0.2)
  · by_cases hm' : m < I.loc W now
    swap
    · have : vs[m]? = none := List.getElem?_eq_none (by rw [show vs.length = _ from dated_len h0]; exact not_lt.1 hm')
      rw [this] at hvm; cases hvm
    rw [hv m hm'] at hvm
    obtain rfl := Option.some.inj hvm
    intro o
    have eo : o = (eventT fx (vW W I now m).1 (vW W I now m).2 (X m)).val.2 := out_at (hv m hm')
    have O := out_spec L hm' J hS.2
    have eP : P (m + 1) = _ := plans_at L hS.2 hm' (hv m hm') J
    have ed : (vW W I now m).1 = I.date W (m + 1) := (step_at hW h0 hm').2.1
    have er := recs_of (W := W) h0 (show m + 1 ≤ I.loc W now from hm')
    have c := event_cost L hm' J hS hQS u.rate
    have fr := fresh_step L hm' J hS.2
    rw [← er, GV m le_rfl, eo]
    set Y := ((eventT fx (vW W I now m).1 (vW W I now m).2 (X m)).val.2.2.map fun x => S + held (recOf (qW W I) (vW W I now) (m + 1)) x.1.dom).sum with hY
    refine ⟨O.1, O.2.1, fun q hq => ?_, ?_, fun nm' => ⟨?_, ?_⟩⟩
    · rw [eP] at hq
      rw [ed]; exact planOk_of hW h0 hm' (fr q hq) (O.2.2.2 q hq)
    · refine c.1.trans (Nat.add_le_add ?_ (Nat.mul_le_mul_right _ (by omega)))
      exact le_trans (by omega : 5 * Λ ^ 3 ≤ K') (Nat.le_mul_of_pos_right _ hS.1)
    · have f := nm'.fits (m + 1) le_rfl
      rw [eP] at f
      have e1 : (eventT fx (vW W I now m).1 (vW W I now m).2 (X m)).val.1.fx = fx := by rw [(event_val J).1]; exact J.fix.1
      refine (put_cost L hm' u.rate hS.1 u.one e1 fr (E := mk (m + 1)) (f.imp fun _ _ x => ⟨x.1.1, x.2.2⟩)).trans ?_
      by_cases y0 : 1 ≤ Y
      · exact (put y0 c.2).trans (Nat.le_add_left _ _)
      · have y1 : Y = 0 := by omega
        have c2 := c.2
        have c3 := c2.trans (le_of_eq (show 3 * Λ * Y = 0 by rw [y1, Nat.mul_zero]))
        rw [Nat.le_zero.1 c3, Nat.mul_zero, Nat.zero_add]
        exact (hS.1.trans Y1).trans (Nat.le_add_right _ _)
    · have b := born_of nm' le_rfl
      rw [eP, show ((List.range (m + 1)).flatMap mk).length = _ from z.symm] at b
      have k := shut_iff L hm' J hS hQ b
      obtain ⟨J', _, _⟩ := play (mk := mk) L hS hQ hq hv (m + 1) hm' nm'
      have e' := congrArg (fun G => G.V (m + 1)) (hist_eq hW h0 hm' J')
      have e2 : (Comp.logG (logTool.kit (X (m + 1))) W I (vW W I now m).1).V (m + 1) = LogSt.V (X (m + 1)) (m + 1) := by
        rw [ed]; refine Eq.trans e' ?_
        show LogSt.V _ (min (m + 1) (m + 1)) = _; rw [min_self]
      rw [e2, show X (m + 1) = _ from at_succ (hv m hm')]
      exact k

end RangeLIS.Curve.Ind.Logs
