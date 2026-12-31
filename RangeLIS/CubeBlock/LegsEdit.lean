module

public import RangeLIS.CubeBlock.LegsCross

/-!
# The strip of the point

* `before`: a point past a cut changes no score to a vertex of the cut. So the selector and the scores of its own strip stay coherent, and the
  stages before it keep their contents (`StageOk.wait`).
* `edit_ok`: a later strip gets the point or loses it. The moves come from the strip; for a deletion the wave gets them reversed. At most
  `2h + 6` moves and cells at the box, where `h` bounds the height before (`few`).
* `headS_ok`: the first strip, by the sweep of `LegsHead.lean`.
* `enter_ok`: from the first stage to the last, for a point past the first strip.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock.K8

open WaveLIS CubeOuter RangeLIS Steps K3
open DirectLIS (Grid)

variable {γ τ σ δ : Type} {A : Parts γ τ σ δ} {K : Kit A} {E : Env γ}
variable {Zb Zs lo hi cur new : Grid} {P Q : ℤ → ℤ} {h : ℕ} {g : Stage τ σ δ} {z p : Point} {o : Span}

/-- The work per point of height and per source at the strip of the point. -/
def Kit.yc (K : Kit A) (n : ℕ) : ℕ := 40 * (K.pT.unit n (rc n) + K.pS.unit n (K.ec n) + K.pc n + lg n + 1)

theorem before {X Y : ℤ} (st : Step X Y lo hi z) (hP : IsCut X Y P) (pP : Past P z) {w : ℤ} (hw : IsV X Y w) (p : Point) :
    score hi p (vertex P w) = score lo p (vertex P w) := by
  have a := score_erase_le st.grid.sorted z p (vertex P w)
  rw [← st.eq] at a
  by_contra ne
  have d := (changed_dom st.grid.sorted (z := z) (p := p) (q := vertex P w) (by unfold Changed; rw [← st.eq]; omega)).2
  have b := st.grid.box z st.mem
  unfold Past at pP
  unfold IsV at hw
  rw [Prod.le_def] at d
  simp only [vertex] at d
  rcases le_total (z.2 - z.1) w with c | c
  · have := K2.cut_mono hP (by omega) c hw.2; omega
  · have := K2.cut_mono hP hw.1 c (by omega); omega

theorem before_old {X Y : ℤ} (st : Step X Y lo hi z) (hP : IsCut X Y P) (pP : Past P z) (up : Bool) {w : ℤ} (hw : IsV X Y w) (p : Point) :
    score (old up hi lo) p (vertex P w) = score (old up lo hi) p (vertex P w) := by
  have := before st hP pP hw p
  cases up
  · exact this.symm
  · exact this

theorem old_grid {X Y : ℤ} (st : Step X Y lo hi z) (up : Bool) : InGrid X Y (old up lo hi) ∧ InGrid X Y (old up hi lo) := by
  cases up
  exacts [⟨st.grid, st.lo_grid⟩, ⟨st.lo_grid, st.grid⟩]

theorem StageOk.mono {W : ℕ → Grid} {h' : ℕ} (s : StageOk K E Zb P Q Zs h W g) (hh : h ≤ h') : StageOk K E Zb P Q Zs h' W g :=
  ⟨s.lo, s.hi, s.strip, s.sel, s.high.trans hh⟩

theorem Chain.mono {Z : Grid} {h' : ℕ} (hh : h ≤ h') : ∀ {gs : List (Stage τ σ δ)} {P : ℤ → ℤ}, Chain K E Zb Z h P gs → Chain K E Zb Z h' P gs
  | [], _, c => c
  | _ :: _, _, ⟨Q, s, c⟩ => ⟨Q, s.mono hh, Chain.mono hh c⟩

/-- A strip that the point lies beyond. -/
theorem StageOk.wait (st : Step E.X E.Y lo hi z) (pP : Past P z) (pQ : Past Q z) (up : Bool)
    (s : StageOk K E Zb P Q (between P Q (old up lo hi)) h (fun _ => old up lo hi) g) :
    StageOk K E Zb P Q (between P Q (old up hi lo)) h (fun _ => old up hi lo) g := by
  obtain ⟨Z₀, w⟩ := s.walls
  have same : between P Q (old up lo hi) = between P Q (old up hi lo) := by
    have := between_same (P := P) (Q := Q) st fun a => a.2 pQ
    cases up
    exacts [this.symm, this]
  rw [← same]
  exact s.change fun i _ => ⟨(old_grid st up).2, same.symm, fun p _ x hx _ => before_old st w.cutP pP up hx p⟩

theorem flip_step {X Y : ℤ} (st : Step X Y lo hi z) (up : Bool) : Flip (old up lo hi) (old up hi lo) z ∧
    InGrid X Y (if z ∈ old up lo hi then old up lo hi else old up hi lo) := by
  cases up with
  | false => exact ⟨Or.inr ⟨st.mem, st.eq⟩, by simp only [old, Bool.false_eq_true, ↓reduceIte, st.mem]; exact st.grid⟩
  | true => exact ⟨Or.inl ⟨st.lo_not, st.mem, st.eq⟩, by simp only [old, ↓reduceIte, st.lo_not]; exact st.grid⟩

theorem between_old (P Q : ℤ → ℤ) (up : Bool) (lo hi : Grid) : between P Q (old up lo hi) = old up (between P Q lo) (between P Q hi) := by
  cases up <;> rfl

/-- What the strip returns, as moves from `lo` to `hi`. -/
theorem few {X Y : ℤ} (U : UnitStmt) (G : ToggleStmt) (st : Step X Y lo hi z) (hP : IsCut X Y P) (hQ : IsCut X Y Q) (hu : Under X Y P Q)
    (pP : Past P z) (pQ : ¬ Past Q z) (up : Bool) {mv : List (ℤ × ℤ × ℤ)} {box : Cells}
    (hm : IsMoves X Y P Q (between P Q (old up lo hi)) (between P Q (old up hi lo)) mv)
    (hb : IsBox X Y P Q (between P Q (old up hi lo)) z box) (hh : lis ((between P Q (old up lo hi)).map Prod.snd) ≤ h) :
    IsMoves X Y P Q (between P Q lo) (between P Q hi) (mv.map (if up then id else swap)) ∧ mv.length ≤ 2 * h + 6 ∧ box.length ≤ 2 * h + 6 ∧
      lis ((between P Q (old up hi lo)).map Prod.snd) ≤ h + 1 := by
  have sb := between_step (P := P) (Q := Q) st pP pQ
  have ht := sb.height
  rw [between_old] at hm hb hh ⊢
  have dir : IsMoves X Y P Q (between P Q lo) (between P Q hi) (mv.map (if up then id else swap)) := by
    rw [between_old] at hm
    cases up with
    | false => exact moves_swap hm
    | true => simpa [old] using hm
  have c1 := moves_length U G sb hP hQ hu pP pQ dir
  have c2 := box_length U G sb hP hQ hu pP pQ (by cases up; exacts [Or.inl rfl, Or.inr rfl]) hb
  rw [between_between] at c1 c2
  rw [List.length_map] at c1
  refine ⟨dir, ?_⟩
  cases up <;> simp only [old, Bool.false_eq_true, ↓reduceIte] at hh ⊢ <;> omega

theorem spans_of {X Y : ℤ} {C : ℤ → ℤ} {src : List Point} {os : List Span} (len : os.length = src.length)
    (gs : ∀ (i : ℕ) p (o : Span), src[i]? = some p → os[i]? = some o → Gains X Y C lo hi p o) :
    List.Forall₂ (SpanAt X Y C lo hi) src (os.map (clip X Y)) := by
  rw [List.forall₂_map_right_iff, List.forall₂_iff_get]
  exact ⟨len.symm, fun i h1 h2 => clip_span (gs i _ _ (List.getElem?_eq_getElem h1) (List.getElem?_eq_getElem h2))⟩

theorem edit_ok (e : EnvOk K E Zb) (st : Step E.X E.Y lo hi z) (pP : Past P z) (pQ : ¬ Past Q z) (up : Bool)
    (s : StageOk K E Zb P Q (between P Q (old up lo hi)) h (fun _ => old up lo hi) g) :
    StageOk K E Zb P Q (between P Q (old up hi lo)) (h + 1) (fun _ => old up hi lo) (editS A E up z g).val.1 ∧
      List.Forall₂ (SpanAt E.X E.Y Q lo hi) E.src (editS A E up z g).val.2 ∧
      (editS A E up z g).cost ≤ K.yc E.n * (h + E.src.length + 1) := by
  obtain ⟨F, Z₀, w, d, sl, fr⟩ := s.sel
  have sb := between_step (P := P) (Q := Q) st pP pQ
  have fl := flip_step sb up
  rw [← between_old, ← between_old] at fl
  have tg := ((K.strip E.n (rc E.n) E.X E.Y P Q e.hX e.hY e.hn w.cutP w.cutQ w.under).2 g.strip _ s.strip).2 _ z fl.1 fl.2 pP pQ
  obtain ⟨t1, t2, t3, t4⟩ := tg
  obtain ⟨m1, m2, m3, m4⟩ := few K.unitS K.toggleS st w.cutP w.cutQ w.under pP pQ up t2 t3 s.high
  have fr' : ∀ i < E.src.length, (shelf E Zb P Q Z₀ (between P Q (old up hi lo)) F).From i (old up hi lo) := fun i hi' =>
    ⟨(old_grid st up).2, rfl, fun p hp x hx le => ((fr i hi').2.2 p hp x hx le).trans (before_old st w.cutP pP up hx p).symm⟩
  have g1 := good e w fr
  have g2 := good e w fr'
  have s1 := see e w s.lo s.hi s.strip d
  have s2 := see e w s.lo s.hi t1 d
  have sel := (K.sel E.n (K.ec E.n) _ _ g2 s2).2.2.2 g.sel _ z _ _ sl g1 ⟨_, fr⟩ ⟨_, fr'⟩ rfl fl.1 t2 t3
  have rq : Reads Q (cutS E.X E.Y g.hi) (K.kp E.n) := fun i => ⟨(s.hi i).1, (s.hi i).2.trans (by unfold Kit.kp; omega)⟩
  have c1 : (A.strip.toggle g.strip z).cost ≤ K.pT.unit E.n (rc E.n) * (h + 2) := t4.trans (Nat.mul_le_mul_left _ (by have := s.high; omega))
  have c2 := sel.2.trans (Nat.mul_le_mul_left _ (show _ ≤ 4 * h + E.src.length + 13 by change _ + E.src.length + 1 ≤ _; omega))
  have total : ∀ {a b c d m : ℕ}, a ≤ K.pT.unit E.n (rc E.n) * (h + 2) → b ≤ K.pS.unit E.n (K.ec E.n) * (4 * h + E.src.length + 13) →
      c ≤ K.pW.unit E.n (K.kp E.n) * (m + E.src.length + 1) → d = E.src.length → m ≤ 2 * h + 6 →
      1 + (a + (b + (m + 1 + (c + (d + 1 + 0))))) ≤ K.yc E.n * (h + E.src.length + 1) := fun {a b c d m} ha hb hc hd hm => by
    have hc := hc.trans (Nat.mul_le_mul_left _ (show _ ≤ 2 * h + E.src.length + 7 by omega))
    unfold Kit.yc Kit.pc
    generalize K.pT.unit E.n (rc E.n) = u1 at *
    generalize K.pS.unit E.n (K.ec E.n) = u2 at *
    generalize K.pW.unit E.n (K.kp E.n) = u3 at *
    nlinarith [Nat.zero_le (u1 * h), Nat.zero_le (u2 * h), Nat.zero_le (u3 * h), Nat.zero_le (u1 * E.src.length), Nat.zero_le (u2 * E.src.length),
      Nat.zero_le (u3 * E.src.length), Nat.zero_le (lg E.n * h), Nat.zero_le (lg E.n * E.src.length)]
  cases up with
  | true =>
    simp only [↓reduceIte, List.map_id] at m1
    have ed := (K.wave E.n (K.kp E.n) _ ((⟨g.lo, g.hi, (A.strip.toggle g.strip z).val.1, _, g.log⟩ : Stage τ σ δ).probe A E)
      (cutS E.X E.Y g.hi) lo hi z g2 rq st.mem st.eq).2 _ fr' pP pQ m1 fun i t a b hi' ht => by
        have := (K.sel E.n (K.ec E.n) _ _ g2 s2).2.1 _ i t a b sel.1 hi' ht
        exact ⟨this.1, this.2.trans (by unfold Kit.kp; omega)⟩
    refine ⟨⟨s.lo, s.hi, t1, ⟨F, Z₀, w, d, sel.1, fr'⟩, m4⟩, spans_of ed.1 ed.2.1, ?_⟩
    have t := total c1 c2 ed.2.2 ed.1 m2
    simp only [editS, ↓reduceIte, cost_bind, cost_tick, cost_pure, cost_mapL]
    refine le_trans ?_ t
    exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.le_add_left _ _) _) _) _
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at m1
    have ed := (K.wave E.n (K.kp E.n) _ (g.probe A E) (cutS E.X E.Y g.hi) lo hi z g1 rq st.mem st.eq).2 _ fr pP pQ m1 fun i t a b hi' ht => by
        have := (K.sel E.n (K.ec E.n) _ _ g1 s1).2.1 _ i t a b sl hi' ht
        exact ⟨this.1, this.2.trans (by unfold Kit.kp; omega)⟩
    refine ⟨⟨s.lo, s.hi, t1, ⟨F, Z₀, w, d, sel.1, fr'⟩, m4⟩, spans_of ed.1 ed.2.1, ?_⟩
    have e3 := ed.2.2
    rw [List.length_map] at e3
    simp only [editS, Bool.false_eq_true, ↓reduceIte, cost_bind, cost_tick, cost_pure, cost_mapL, val_mapL]
    exact total c1 c2 e3 ed.1 m2

end DynLIS.CubeBlock.K8
