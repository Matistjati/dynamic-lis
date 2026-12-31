module

public import RangeLIS.CubeBlock.LegsEdit

/-!
# From the first strip to the last

`headS_ok`: the first strip gets the point or loses it, and the sweep gives the spans at its upper cut. `enter_ok`: a point past the first strip
is looked for in the later ones, and its change passes the rest. `strips_ok`: both cases together.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock.K8

open WaveLIS CubeOuter RangeLIS Steps K3
open DirectLIS (Grid)

variable {γ τ σ δ : Type} {A : Parts γ τ σ δ} {K : Kit A} {E : Env γ}
variable {Zb lo hi : Grid} {P Q : ℤ → ℤ} {h : ℕ} {z : Point}

/-- Not more moves than rows. -/
theorem moves_width {X Y : ℤ} (U : UnitStmt) {Z Z' : Grid} (hP : IsCut X Y P) (hQ : IsCut X Y Q) (hu : Under X Y P Q) (hZ : InGrid X Y Z)
    (hZ' : InGrid X Y Z') {mv : List (ℤ × ℤ × ℤ)} (hm : IsMoves X Y P Q Z Z' mv) : mv.length ≤ (X + Y).toNat := by
  have nd := moves_rows U hP hQ hu hZ hZ' hm
  have sub : (mv.map Prod.fst).toFinset ⊆ Finset.Ico (-X) Y := fun x hx => by
    obtain ⟨m, hm', rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hx)
    exact Finset.mem_Ico.2 ((hm.2 m.1 m.2.1 m.2.2).1 hm').1
  have := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup nd, List.length_map, Int.card_Ico] at this
  omega

theorem headS_ok (e : EnvOk K E Zb) (st : Step E.X E.Y lo hi z) (up : Bool) (hQ : IsCut E.X E.Y Q) (hu : Under E.X E.Y (low E.X E.Y E.src) Q)
    (pP : Past (low E.X E.Y E.src) z) (pQ : ¬ Past Q z) {s : τ}
    (inv : K.iT E.n (rc E.n) E.X E.Y (low E.X E.Y E.src) Q s (between (low E.X E.Y E.src) Q (old up lo hi)))
    (hh : lis ((between (low E.X E.Y E.src) Q (old up lo hi)).map Prod.snd) ≤ h) :
    K.iT E.n (rc E.n) E.X E.Y (low E.X E.Y E.src) Q (headS A E up z s).val.1 (between (low E.X E.Y E.src) Q (old up hi lo)) ∧
      lis ((between (low E.X E.Y E.src) Q (old up hi lo)).map Prod.snd) ≤ h + 1 ∧
      List.Forall₂ (SpanAt E.X E.Y Q lo hi) E.src (headS A E up z s).val.2 ∧
      (headS A E up z s).cost ≤ K.yc E.n * (h + E.src.length + 1) := by
  have hV := low_cut e.hX e.hY E.src
  have sb := between_step (P := low E.X E.Y E.src) (Q := Q) st pP pQ
  have fl := flip_step sb up
  rw [← between_old, ← between_old] at fl
  obtain ⟨t1, t2, t3, t4⟩ := ((K.strip E.n (rc E.n) E.X E.Y _ Q e.hX e.hY e.hn hV hQ hu).2 s _ inv).2 _ z fl.1 fl.2 pP pQ
  obtain ⟨m1, m2, m3, m4⟩ := few K.unitS K.toggleS st hV hQ hu pP pQ up t2 t3 hh
  have m1' : IsMoves E.X E.Y (low E.X E.Y E.src) Q lo hi ((A.strip.toggle s z).val.2.1.map (if up then id else swap)) := by
    unfold IsMoves at m1 ⊢; rwa [mat_between, mat_between] at m1
  have hs : ∀ p ∈ E.src, vertex (low E.X E.Y E.src) (p.2 - p.1) = p ∧ IsV E.X E.Y (p.2 - p.1) := fun p hp =>
    ⟨e.low p hp, by have := e.box p hp; unfold IsV; omega⟩
  have hd := head_ok K.stripS K.unitS K.readS K.toggleS st hV hQ hu pP pQ e.anti hs (by have := e.hX; have := e.hY; omega) m1'
  have w := moves_width K.unitS hV hQ hu st.lo_grid st.grid m1'
  have ms := msort_cost (fun a b : ℤ × ℤ × ℤ => decide (a.1 ≤ b.1)) ((A.strip.toggle s z).val.2.1.map (if up then id else swap)).length (lg E.n) _
    (w.trans (by have := lt_two_pow_lg E.n; have := e.hn; omega))
  have len := msort_length (fun a b : ℤ × ℤ × ℤ => decide (a.1 ≤ b.1)) ((A.strip.toggle s z).val.2.1.map (if up then id else swap)).length
    ((A.strip.toggle s z).val.2.1.map (if up then id else swap))
  have sw := sweep_cost _ E.src (msort (fun a b : ℤ × ℤ × ℤ => decide (a.1 ≤ b.1)) ((A.strip.toggle s z).val.2.1.map (if up then id else swap)).length
    ((A.strip.toggle s z).val.2.1.map (if up then id else swap))).1 none le_rfl
  refine ⟨t1, m4, hd, ?_⟩
  have c1 := t4.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hh 2))
  rw [len] at sw
  simp only [List.length_map] at ms sw
  simp only [headS, cost_bind, cost_tick, cost_pure, cost_mapL, cost_lenL, val_mapL, val_lenL, cost_ofPair, val_ofPair, List.length_map]
  have c2 := ms.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 m2)) 1)
  have total : ∀ {a b c m : ℕ}, a ≤ K.pT.unit E.n (rc E.n) * (h + 2) → b ≤ 4 * (2 * h + 6) * lg E.n + 1 → c ≤ E.src.length + m + 1 →
      m ≤ 2 * h + 6 → 1 + (a + (m + 1 + (m + 1 + (b + (c + 0))))) ≤ K.yc E.n * (h + E.src.length + 1) := fun {a b c m} ha hb hc hm => by
    unfold Kit.yc Kit.pc
    generalize K.pT.unit E.n (rc E.n) = u1 at *
    generalize K.pS.unit E.n (K.ec E.n) = u2 at *
    generalize K.pW.unit E.n (K.kp E.n) = u3 at *
    nlinarith [Nat.zero_le (u1 * h), Nat.zero_le (u2 * h), Nat.zero_le (u3 * h), Nat.zero_le (u1 * E.src.length), Nat.zero_le (u2 * E.src.length),
      Nat.zero_le (u3 * E.src.length), Nat.zero_le (lg E.n * h), Nat.zero_le (lg E.n * E.src.length)]
  exact total c1 c2 sw m2

theorem not_past_top {X Y : ℤ} (hz : 1 ≤ z.1 ∧ z.1 ≤ X ∧ 1 ≤ z.2 ∧ z.2 ≤ Y) : ¬ Past (above X Y []) z := fun p => by
  obtain ⟨w, hw, _⟩ := (K2.past_above hz).1 p
  simp at hw

theorem enter_ok (e : EnvOk K E Zb) (st : Step E.X E.Y lo hi z) (up : Bool) : ∀ (gs : List (Stage τ σ δ)) (P : ℤ → ℤ),
    Chain K E Zb (old up lo hi) h P gs → Past P z →
    Chain K E Zb (old up hi lo) (h + 1) P (enterS A E up z gs).val.1 ∧ (enterS A E up z gs).val.1.length = gs.length ∧
      List.Forall₂ (SpanAt E.X E.Y (above E.X E.Y []) lo hi) E.src (enterS A E up z gs).val.2 ∧
      (enterS A E up z gs).cost ≤ (K.xc E.n + rc E.n + 2) * (E.src.length + 1) * gs.length + K.yc E.n * (h + E.src.length + 1) + 1 := by
  intro gs
  have box := st.grid.box z st.mem
  induction gs with
  | nil => intro P c pP; rw [show P = _ from c] at pP; exact absurd pP (not_past_top box)
  | cons g gs ih =>
    intro P ⟨Q, s, c⟩ pP
    obtain ⟨Z₀, w⟩ := s.walls
    have rq := s.hi (z.2 - z.1)
    simp only [enterS, val_bind, cost_bind, cost_tick, val_ite, cost_ite, val_pure, cost_pure, List.length_cons, rq.1]
    by_cases pQ : Past Q z
    · have r := ih Q c pQ
      rw [ite_eq_left (show Q (z.2 - z.1) < z.1 from pQ), ite_eq_left (show Q (z.2 - z.1) < z.1 from pQ)]
      refine ⟨⟨Q, (s.wait st pP pQ up).mono (Nat.le_succ h), r.1⟩, by simp only [List.length_cons]; rw [r.2.1], r.2.2.1, ?_⟩
      have := r.2.2.2
      have := rq.2
      nlinarith [Nat.zero_le (K.xc E.n), Nat.zero_le (rc E.n), Nat.zero_le ((K.xc E.n + rc E.n + 2) * E.src.length)]
    · have x := edit_ok e st pP pQ up s
      have r := carry_ok e st up gs Q _ c pQ x.2.1
      rw [ite_eq_right (show ¬ Q (z.2 - z.1) < z.1 from pQ), ite_eq_right (show ¬ Q (z.2 - z.1) < z.1 from pQ)]
      refine ⟨⟨Q, x.1, r.1.mono (Nat.le_succ h)⟩, by simp only [List.length_cons]; rw [r.2.1], r.2.2.1, ?_⟩
      have := x.2.2
      have := r.2.2.2
      have := rq.2
      have : (K.xc E.n + 1) * (E.src.length + 1) * gs.length ≤ (K.xc E.n + rc E.n + 2) * (E.src.length + 1) * gs.length := by gcongr <;> omega
      have : rc E.n + 2 ≤ (K.xc E.n + rc E.n + 2) * (E.src.length + 1) := by nlinarith [Nat.zero_le (K.xc E.n), Nat.zero_le (rc E.n)]
      rw [Nat.mul_succ]
      omega

variable (K) in
/-- The strips are right for the grid `Z`. -/
def StripsOk (E : Env γ) (Zb Z : Grid) (h : ℕ) (a : Cut) (s : τ) (gs : List (Stage τ σ δ)) : Prop :=
  ∃ Q, IsCut E.X E.Y Q ∧ Under E.X E.Y (low E.X E.Y E.src) Q ∧ Reads Q (cutS E.X E.Y a) (rc E.n) ∧
    K.iT E.n (rc E.n) E.X E.Y (low E.X E.Y E.src) Q s (between (low E.X E.Y E.src) Q Z) ∧
    lis ((between (low E.X E.Y E.src) Q Z).map Prod.snd) ≤ h ∧ Chain K E Zb Z h Q gs

theorem strips_ok {L : Leg γ τ σ δ} (e : EnvOk K L.env Zb) (st : Step L.env.X L.env.Y lo hi z) (up : Bool)
    (pz : Past (low L.env.X L.env.Y L.env.src) z) (s : StripsOk K L.env Zb (old up lo hi) h L.hi L.strip L.rest) :
    StripsOk K L.env Zb (old up hi lo) (h + 1) L.hi (stripsS A up z L).val.1 (stripsS A up z L).val.2.1 ∧
      (stripsS A up z L).val.2.1.length = L.rest.length ∧
      List.Forall₂ (SpanAt L.env.X L.env.Y (above L.env.X L.env.Y []) lo hi) L.env.src (stripsS A up z L).val.2.2 ∧
      (stripsS A up z L).cost ≤ (K.xc L.env.n + rc L.env.n + 2) * (L.env.src.length + 1) * L.rest.length +
        K.yc L.env.n * (h + L.env.src.length + 1) + rc L.env.n + 2 := by
  obtain ⟨Q, hQ, hu, rq, inv, hh, ch⟩ := s
  have rq' := rq (z.2 - z.1)
  simp only [stripsS, val_bind, cost_bind, cost_tick, val_ite, cost_ite, val_pure, cost_pure, rq'.1]
  by_cases pQ : Past Q z
  · have r := enter_ok e st up L.rest Q ch pQ
    have same := between_same (P := low L.env.X L.env.Y L.env.src) (Q := Q) st fun a => a.2 pQ
    have same' : between (low L.env.X L.env.Y L.env.src) Q (old up lo hi) = between (low L.env.X L.env.Y L.env.src) Q (old up hi lo) := by
      cases up
      exacts [same.symm, same]
    rw [ite_eq_left (show Q (z.2 - z.1) < z.1 from pQ), ite_eq_left (show Q (z.2 - z.1) < z.1 from pQ)]
    refine ⟨⟨Q, hQ, hu, rq, same' ▸ inv, same' ▸ hh.trans (Nat.le_succ h), r.1⟩, r.2.1, r.2.2.1, ?_⟩
    have := r.2.2.2
    have := rq'.2
    omega
  · have x := headS_ok e st up hQ hu pz pQ inv hh
    have r := carry_ok e st up L.rest Q _ ch pQ x.2.2.1
    rw [ite_eq_right (show ¬ Q (z.2 - z.1) < z.1 from pQ), ite_eq_right (show ¬ Q (z.2 - z.1) < z.1 from pQ)]
    refine ⟨⟨Q, hQ, hu, rq, x.1, x.2.1, r.1.mono (Nat.le_succ h)⟩, r.2.1, r.2.2.1, ?_⟩
    have := x.2.2.2
    have := r.2.2.2
    have := rq'.2
    have : (K.xc L.env.n + 1) * (L.env.src.length + 1) * L.rest.length ≤
        (K.xc L.env.n + rc L.env.n + 2) * (L.env.src.length + 1) * L.rest.length := by
      gcongr <;> omega
    omega

end DynLIS.CubeBlock.K8
