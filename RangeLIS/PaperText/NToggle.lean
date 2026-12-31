import RangeLIS.PaperText.NLegs
import RangeLIS.CubeBlock.Legs

/-! # `Legs(c, ±)` of Section 8 of paper 1, 2: the whole event

`enterT_ok`, `stripsT_ok`: "By induction over the strips, the sets `H_i` and the functions `d_ν(i,·)` are right" (lem:layer). `toggleT_ok`: after `Legs(c, ±)` the structure is right for the new
points, the reported intervals are those on which `b_i` changes, and the event costs `Õ((r+1)(g+1) + h)` steps for `r` sources, `g` strips and the length `h` of a strip.
The statements and most of the steps are those of `CubeBlock/LegsEnter.lean`, `CubeBlock/LegsToggle.lean` for the library's program; the strip of the point is new. -/

set_option linter.style.longLine false

namespace RangeLIS.PaperText.Cube.Layer

open RangeLIS RangeLIS.Steps WaveLIS DirectLIS DynLIS.CubeOuter DynLIS.CubeBlock DynLIS.CubeBlock.K8 DynLIS.CubeBlock.K3

variable {γ τ σ δ : Type} {A : Parts γ τ σ δ} {K : Kit A} {E : Env γ}
variable {Zb Z lo hi : Grid} {P Q : ℤ → ℤ} {h : ℕ} {z : Point} {L : Leg γ τ σ δ}

theorem enterT_ok (e : EnvOk K E Zb) (st : Step E.X E.Y lo hi z) (up : Bool) : ∀ (gs : List (Stage τ σ δ)) (P : ℤ → ℤ),
    Chain K E Zb (old up lo hi) h P gs → Past P z →
    Chain K E Zb (old up hi lo) (h + 1) P (enterT A E up z gs).val.1 ∧ (enterT A E up z gs).val.1.length = gs.length ∧
      List.Forall₂ (SpanAt E.X E.Y (above E.X E.Y []) lo hi) E.src (enterT A E up z gs).val.2 ∧
      (enterT A E up z gs).cost ≤ (K.xc E.n + rc E.n + 2) * (E.src.length + 1) * gs.length + stripC K E.n * (h + E.src.length + 1) + 1 := by
  intro gs
  have box := st.grid.box z st.mem
  induction gs with
  | nil => intro P c pP; rw [show P = _ from c] at pP; exact absurd pP (not_past_top box)
  | cons g gs ih =>
    intro P ⟨Q, s, c⟩ pP
    obtain ⟨Z₀, w⟩ := s.walls
    have rq := s.hi (z.2 - z.1)
    simp only [enterT, val_bind, cost_bind, cost_tick, val_ite, cost_ite, val_pure, cost_pure, List.length_cons, rq.1]
    by_cases pQ : Past Q z
    · have r := ih Q c pQ
      rw [ite_eq_left (show Q (z.2 - z.1) < z.1 from pQ), ite_eq_left (show Q (z.2 - z.1) < z.1 from pQ)]
      refine ⟨⟨Q, (s.wait st pP pQ up).mono (Nat.le_succ h), r.1⟩, by simp only [List.length_cons]; rw [r.2.1], r.2.2.1, ?_⟩
      have := r.2.2.2
      have := rq.2
      nlinarith [Nat.zero_le (K.xc E.n), Nat.zero_le (rc E.n), Nat.zero_le ((K.xc E.n + rc E.n + 2) * E.src.length)]
    · have x := laterT_ok e st pP pQ up s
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

theorem stripsT_ok {L : Leg γ τ σ δ} (e : EnvOk K L.env Zb) (st : Step L.env.X L.env.Y lo hi z) (up : Bool)
    (pz : Past (low L.env.X L.env.Y L.env.src) z) (s : StripsOk K L.env Zb (old up lo hi) h L.hi L.strip L.rest) :
    StripsOk K L.env Zb (old up hi lo) (h + 1) L.hi (stripsT A up z L).val.1 (stripsT A up z L).val.2.1 ∧
      (stripsT A up z L).val.2.1.length = L.rest.length ∧
      List.Forall₂ (SpanAt L.env.X L.env.Y (above L.env.X L.env.Y []) lo hi) L.env.src (stripsT A up z L).val.2.2 ∧
      (stripsT A up z L).cost ≤ (K.xc L.env.n + rc L.env.n + 2) * (L.env.src.length + 1) * L.rest.length +
        stripC K L.env.n * (h + L.env.src.length + 1) + rc L.env.n + 2 := by
  obtain ⟨Q, hQ, hu, rq, inv, hh, ch⟩ := s
  have rq' := rq (z.2 - z.1)
  simp only [stripsT, val_bind, cost_bind, cost_tick, val_ite, cost_ite, val_pure, cost_pure, rq'.1]
  by_cases pQ : Past Q z
  · have r := enterT_ok e st up L.rest Q ch pQ
    have same := between_same (P := low L.env.X L.env.Y L.env.src) (Q := Q) st fun a => a.2 pQ
    have same' : between (low L.env.X L.env.Y L.env.src) Q (old up lo hi) = between (low L.env.X L.env.Y L.env.src) Q (old up hi lo) := by
      cases up
      exacts [same.symm, same]
    rw [ite_eq_left (show Q (z.2 - z.1) < z.1 from pQ), ite_eq_left (show Q (z.2 - z.1) < z.1 from pQ)]
    refine ⟨⟨Q, hQ, hu, rq, same' ▸ inv, same' ▸ hh.trans (Nat.le_succ h), r.1⟩, r.2.1, r.2.2.1, ?_⟩
    have := r.2.2.2
    have := rq'.2
    omega
  · have x := firstT_ok e st up hQ hu pz pQ rq inv hh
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

/-- The work of an event, per point of length and per source and strip. -/
def sideC (K : Kit A) (n : ℕ) : ℕ := K.xc n + rc n + stripC K n + 10 * K.pD.unit (n + 1) 0 + 20

theorem toggleT_ok (up : Bool) (s : LegOk K Zb (old up lo hi) h L) (st : Step L.env.X L.env.Y lo hi z) (pz : Past (low L.env.X L.env.Y L.env.src) z) :
    LegOk K Zb (old up hi lo) (h + 1) (toggleT A L z).val.1 ∧ (toggleT A L z).val.1.env = L.env ∧
      (toggleT A L z).val.1.rest.length = L.rest.length ∧ (toggleT A L z).val.2.length = L.env.src.length ∧
      (∀ (i : ℕ) p (o : Span), L.env.src[i]? = some p → (toggleT A L z).val.2[i]? = some o → ∀ j, p.2 ≤ j → j ≤ L.env.Y →
        score hi p (L.env.X, j) = score lo p (L.env.X, j) + if ∃ I ∈ o, I.1 ≤ j ∧ j ≤ I.2 then 1 else 0) ∧
      (toggleT A L z).cost ≤ sideC K L.env.n * ((L.env.src.length + 1) * (L.rest.length + 1) + h) := by
  have e := s.env
  have b := st.grid.box z st.mem
  have := e.hn
  have := e.hX
  have := e.hY
  have nw := isNew_ok (z := z) s.live (by omega) (by omega)
  have nv : (isNewS A L.live z).val = up := by
    have := nw.1
    cases up with
    | true => exact this.2 st.lo_not
    | false => exact Bool.eq_false_iff.2 fun c => this.1 c st.mem
  have lv := ((K.dom (L.env.n + 1)).2 _ _ s.live).1 z.1 z.2 (if up then 1 else -1) (by unfold Fit; omega) (by unfold Fit; omega)
  obtain ⟨r1, r2, r3, r4⟩ := stripsT_ok e st up pz s.strips
  have lg := log_ok e up s.log r3
  have len := r3.length_eq
  simp only [toggleT, val_bind, val_pure, cost_bind, cost_tick, cost_pure, val_mapL, cost_mapL, nv]
  refine ⟨⟨e, (old_grid st up).2, fun w hw => ?_, count_step st up ▸ lv.1, r1, lg.1⟩, trivial, r2, by rw [List.length_map, ← len], ?_, ?_⟩
  · cases up with
    | true => exact (em (w = z)).elim (· ▸ pz) fun ne => s.past w (st.eq ▸ (List.mem_erase_of_ne ne).2 hw)
    | false => exact s.past w (List.erase_subset (st.eq ▸ hw))
  · intro i p o hp ho j h1 h2
    rw [List.getElem?_map, Option.map_eq_some_iff] at ho
    obtain ⟨q, hq, rfl⟩ := ho
    have sp := List.forall₂_iff_get.1 r3
    obtain ⟨i1, e1⟩ := List.getElem?_eq_some_iff.1 hp
    obtain ⟨i2, e2⟩ := List.getElem?_eq_some_iff.1 hq
    have g := (sp.2 i i1 i2).2
    simp only [List.get_eq_getElem, e1, e2] at g
    have bp := e.box p (mem_of_get hp)
    have tv := top_vertex (X := L.env.X) (Y := L.env.Y) (j := j) e.hX (by omega) h2
    have := g (j - L.env.X) (by unfold IsV; omega) (by rw [tv]; exact ⟨bp.2.1, h1⟩)
    rw [tv] at this
    rw [this]
    congr 1
    refine if_congr ?_ rfl rfl
    cases q with
    | none => simp [toKeys]
    | some I => simp only [toKeys, Option.mem_some_iff, exists_eq_left']; omega
  · have c1 := nw.2
    have c2 := lv.2
    have c3 := lg.2
    rw [← len]
    unfold sideC
    generalize K.pD.unit (L.env.n + 1) 0 = u at *
    generalize L.env.src.length = k at *
    generalize L.rest.length = m at *
    have c4 : 1 + (1 + 4 * u + (u + (((K.xc L.env.n + rc L.env.n + 2) * (k + 1) * m + stripC K L.env.n * (h + k + 1) + rc L.env.n + 2) +
        (((1 + 4 * u + 1) * k + 1) + (k + 1 + 0))))) ≤
        (K.xc L.env.n + rc L.env.n + stripC K L.env.n + 10 * u + 20) * ((k + 1) * (m + 1) + h) := by
      generalize K.xc L.env.n = a1
      generalize rc L.env.n = a2
      generalize stripC K L.env.n = a3
      have q1 : (a1 + a2 + a3 + 10 * u + 20) * ((k + 1) * (m + 1) + h) = (a1 + a2 + 2) * (k + 1) * m + (a3 + 10 * u + 18) * (k + 1) * m +
        (a1 + a2 + a3 + 10 * u + 20) * (k + 1) + (a1 + a2 + a3 + 10 * u + 20) * h := by ring
      have q2 : (a1 + a2 + a3 + 10 * u + 20) * (k + 1) = a3 * (k + 1) + a1 * (k + 1) + a2 * k + a2 + 10 * (u * k) + 10 * u + 20 * k + 20 := by ring
      have q3 : (a1 + a2 + a3 + 10 * u + 20) * h = a3 * h + (a1 + a2 + 10 * u + 20) * h := by ring
      have q4 : a3 * (h + k + 1) = a3 * h + a3 * (k + 1) := by ring
      have q5 : (1 + 4 * u + 1) * k = 2 * k + 4 * (u * k) := by ring
      rw [q1, q2, q3, q4, q5]
      omega
    refine le_trans ?_ c4
    exact Nat.add_le_add_left (Nat.add_le_add c1 (Nat.add_le_add c2 (Nat.add_le_add r4 (Nat.add_le_add_right c3 _)))) _

end RangeLIS.PaperText.Cube.Layer
