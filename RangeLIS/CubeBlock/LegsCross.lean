module

public import RangeLIS.CubeBlock.LegsStage

/-!
# One change passes the later strips

The point `z` lies before the lower cut `P` of a stage, and for each source the vertices of `P` that gain are known (`SpanAt`).
* `none_pass`: if no vertex of `P` gains then no vertex of `Q` does (`SplitStmt`: every score to `Q` is a best sum over all vertices of `P`).
* `passes_ok`: the spans at the upper cut, by `WaveGood.pass`; clipping changes nothing on the diagonals.
* `lifts_ok`: the changes of all sources in one stage.
* `cross_ok`, `carry_ok`: one stage, all stages. An insertion changes first and then asks, a deletion the other way round.
`Chain Z P gs`: the stages `gs` are right for the grid `Z`, the first starts at the cut `P`, and the last ends at `above X Y []`.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock.K8

open WaveLIS CubeOuter RangeLIS Steps K3
open DirectLIS (Grid)

variable {γ τ σ δ : Type} {A : Parts γ τ σ δ} {K : Kit A} {E : Env γ}
variable {Zb Zs lo hi cur new : Grid} {P Q : ℤ → ℤ} {h : ℕ} {g : Stage τ σ δ} {z p : Point} {o : Span}

/-- The cost of a probe or of a reading of a cut. -/
def Kit.kp (K : Kit A) (n : ℕ) : ℕ := K.pS.unit n (K.ec n) + rc n

/-- One source passes one strip. -/
def Kit.pc (K : Kit A) (n : ℕ) : ℕ := K.pW.unit n (K.kp n)

/-- Everything for one source in one stage. -/
def Kit.xc (K : Kit A) (n : ℕ) : ℕ := K.lc n + K.pc n + 6

theorem clip_span {X Y : ℤ} {C : ℤ → ℤ} (h : Gains X Y C lo hi p o) : SpanAt X Y C lo hi p (clip X Y o) := by
  cases o with
  | none => exact ⟨by simp [clip], h⟩
  | some I =>
    simp only [clip]
    split_ifs with c
    · refine ⟨fun J hJ => ?_, fun t ht le => (h t ht le).trans ?_⟩
      · obtain rfl : (max I.1 (-X), min I.2 Y) = J := by simpa using hJ
        unfold IsV; dsimp only; omega
      · unfold IsV at ht
        congr 1
        refine if_congr ?_ rfl rfl
        simp only [Option.mem_some_iff, exists_eq_left']
        omega
    · refine ⟨by simp, fun t ht le => (h t ht le).trans ?_⟩
      unfold IsV at ht
      congr 1
      refine if_congr ?_ rfl rfl
      simp only [Option.mem_some_iff, exists_eq_left', Option.not_mem_none, false_and, exists_false, iff_false]
      omega

section

variable (e : EnvOk K E Zb) (st : Step E.X E.Y lo hi z) (hP : IsCut E.X E.Y P) (hQ : IsCut E.X E.Y Q) (hu : Under E.X E.Y P Q)
  (hb : Under E.X E.Y (low E.X E.Y E.src) P) (hz : ¬ Past P z)

include e st hP hQ hu hb hz

theorem none_pass (hp : p ∈ E.src) (h0 : Gains E.X E.Y P lo hi p none) : Gains E.X E.Y Q lo hi p none := by
  intro t ht le
  have hV := low_cut e.hX e.hY E.src
  have l := e.low p hp
  have b := e.box p hp
  have hs : IsV E.X E.Y (p.2 - p.1) := by unfold IsV; omega
  have hQ' : Under E.X E.Y (low E.X E.Y E.src) Q := fun s hs => (hb s hs).trans (hu s hs)
  have le' : vertex (low E.X E.Y E.src) (p.2 - p.1) ≤ vertex Q t := l.symm ▸ le
  have full : ∀ Z, InGrid E.X E.Y Z → score Z p (vertex Q t) = mat (low E.X E.Y E.src) Q Z (p.2 - p.1) t := fun Z hZ => by
    rw [K2.mat_of_le le', ← K.stripS _ _ _ _ Z _ t hZ hV hQ hs ht le', l]
  have first : ∀ w, IsV E.X E.Y w → mat (low E.X E.Y E.src) P hi (p.2 - p.1) w = mat (low E.X E.Y E.src) P lo (p.2 - p.1) w := fun w hw => by
    by_cases f : vertex (low E.X E.Y E.src) (p.2 - p.1) ≤ vertex P w
    · rw [K2.mat_of_le f, K2.mat_of_le f, ← K.stripS _ _ _ _ hi _ w st.grid hV hP hs hw f, ← K.stripS _ _ _ _ lo _ w st.lo_grid hV hP hs hw f, l]
      simpa using h0 w hw (l ▸ f)
    · unfold mat ext; rw [ite_eq_right f, ite_eq_right f]
  have second : mat P Q hi = mat P Q lo := by
    rw [← mat_between P Q hi, ← mat_between P Q lo, between_same st fun a => hz a.1]
  obtain ⟨m1, w, hw, m2⟩ := K.splitS _ _ _ P Q hi (p.2 - p.1) t st.grid hV hP hQ hb hu hs ht
  obtain ⟨m3, w', hw', m4⟩ := K.splitS _ _ _ P Q lo (p.2 - p.1) t st.lo_grid hV hP hQ hb hu hs ht
  have a := m1 w' hw'
  have b := m3 w hw
  rw [first _ hw, second] at m2
  rw [first _ hw', second] at a
  rw [full hi st.grid, full lo st.lo_grid]
  simp only [Option.not_mem_none, false_and, exists_false, ↓reduceIte, add_zero]
  omega

end

theorem StageOk.walls (s : StageOk K E Zb P Q Zs h (fun _ => cur) g) : ∃ Z₀, Walls E P Q Z₀ := let ⟨_, Z₀, w, _⟩ := s.sel; ⟨Z₀, w⟩

theorem passes_ok (e : EnvOk K E Zb) (st : Step E.X E.Y lo hi z) (hz : ¬ Past P z) (s : StageOk K E Zb P Q Zs h (fun _ => hi) g) :
    ∀ (ps : List Point) (o : List Span) (pre : List Point), E.src = pre ++ ps → List.Forall₂ (SpanAt E.X E.Y P lo hi) ps o →
      List.Forall₂ (SpanAt E.X E.Y Q lo hi) ps (passesS A E g pre.length ps o).val ∧
        (passesS A E g pre.length ps o).cost ≤ (K.pc E.n + 1) * ps.length + 1 := by
  intro ps o pre eq r
  obtain ⟨F, Z₀, w, d, sl, fr⟩ := s.sel
  have gd := good e w fr
  have sees := see e w s.lo s.hi s.strip d
  have rq : Reads Q (cutS E.X E.Y g.hi) (K.kp E.n) := fun i => ⟨(s.hi i).1, (s.hi i).2.trans (by unfold Kit.kp; omega)⟩
  induction r generalizing pre with
  | nil => simp [passesS]
  | @cons p o ps os hp _ ih =>
    have get : E.src[pre.length]? = some p := by simp [eq]
    have next := ih (pre ++ [p]) (by simp [eq])
    simp only [List.length_append, List.length_singleton] at next
    rw [List.length_cons, Nat.mul_succ]
    cases o with
    | none =>
      simp only [passesS, val_bind, cost_bind, cost_tick, val_pure, cost_pure]
      exact ⟨.cons ⟨by simp, none_pass e st w.cutP w.cutQ w.under w.below hz (mem_of_get get) hp.2⟩ next.1, by omega⟩
    | some I =>
      obtain ⟨a, b, c⟩ := hp.1 I rfl
      have out := (K.wave E.n (K.kp E.n) _ (fun _ => g.probe A E pre.length) (cutS E.X E.Y g.hi) lo hi z gd rq st.mem st.eq).1
        pre.length p I.1 I.2 get (fr _ (lt_of_get get)) c a b hz hp.2 fun t a b ht => by
          have := (K.sel E.n (K.ec E.n) _ _ gd sees).2.1 g.sel pre.length t a b sl (lt_of_get get) ht
          exact ⟨this.1, this.2.trans (by unfold Kit.kp; omega)⟩
      simp only [passesS, val_bind, cost_bind, cost_tick, val_pure, cost_pure]
      have c2 := out.2
      refine ⟨.cons (clip_span out.1) next.1, ?_⟩
      change (A.wave.pass E.n E.X E.Y (g.probe A E pre.length) p (cutS E.X E.Y g.hi) I.1 I.2).cost ≤ K.pc E.n at c2
      omega

/-- All sources of one stage. -/
theorem lifts_ok (e : EnvOk K E Zb) (hc : InGrid E.X E.Y cur) (hn : InGrid E.X E.Y new) (h1 : between P Q cur = Zs)
    (h2 : between P Q new = Zs) (v : ℤ) (s : StageOk K E Zb P Q Zs h (fun _ => cur) g) {os : List Span}
    (sp : List.Forall₂ (fun p o => (∀ I ∈ o, IsV E.X E.Y I.1 ∧ IsV E.X E.Y I.2 ∧ I.1 ≤ I.2) ∧ ∀ t, IsV E.X E.Y t → p ≤ vertex P t →
      score new p (vertex P t) = score cur p (vertex P t) + if ∃ I ∈ o, I.1 ≤ t ∧ t ≤ I.2 then v else 0) E.src os) :
    StageOk K E Zb P Q Zs h (fun _ => new) (eachS (liftS A E v) g 0 os).val ∧
      (eachS (liftS A E v) g 0 os).cost ≤ (K.lc E.n + 1) * E.src.length + 1 := by
  let W := fun (k j : ℕ) => if j < k then new else cur
  have both : ∀ k j, InGrid E.X E.Y (W k j) ∧ between P Q (W k j) = Zs := fun k j => by
    by_cases c : j < k
    · rw [show W k j = new from ite_eq_left c]; exact ⟨hn, h2⟩
    · rw [show W k j = cur from ite_eq_right c]; exact ⟨hc, h1⟩
  have old : ∀ k j, j ≠ k → W (k + 1) j = W k j := fun k j n => if_congr (by omega) rfl rfl
  have at1 : ∀ k, W (k + 1) k = new := fun k => ite_eq_left (by omega)
  have at0 : ∀ k, W k k = cur := fun k => ite_eq_right (by omega)
  have main := eachS_ok (liftS A E v) (fun k g => StageOk K E Zb P Q Zs h (W k) g) (K.lc E.n) _ E.src
    (fun k g p hp r s => s.change fun j hj => ⟨(both _ _).1, (both _ _).2, fun q hq w hw le => by
      by_cases jk : j = k
      · subst jk
        obtain rfl : p = q := by rw [hp] at hq; exact Option.some.inj hq
        rw [at1, at0]; simpa using r.2 w hw le
      · rw [old k j jk]⟩)
    (fun k g p I hp r s => by
      obtain ⟨a, b, c⟩ := r.1 I rfl
      refine lift_ok e s (lt_of_get hp) a b c (fun j _ n => old k j n) (both _ _).1 (both _ _).2 fun q hq w hw le => ?_
      obtain rfl : p = q := by rw [hp] at hq; exact Option.some.inj hq
      rw [at1, at0]; simpa using r.2 w hw le)
    E.src os [] g rfl sp (s.change fun j _ => ⟨(both _ _).1, (both _ _).2, fun _ _ _ _ _ => rfl⟩)
  refine ⟨main.1.change fun j hj => ⟨hn, h2, fun p _ w _ _ => ?_⟩, main.2⟩
  rw [show W E.src.length j = new from ite_eq_left hj]

/-- The grid before and after. -/
def old (up : Bool) (lo hi : Grid) : Grid := if up then lo else hi

theorem cross_ok (e : EnvOk K E Zb) (st : Step E.X E.Y lo hi z) (hz : ¬ Past P z) (up : Bool) {os : List Span}
    (s : StageOk K E Zb P Q (between P Q (old up lo hi)) h (fun _ => old up lo hi) g) (sp : List.Forall₂ (SpanAt E.X E.Y P lo hi) E.src os) :
    StageOk K E Zb P Q (between P Q (old up hi lo)) h (fun _ => old up hi lo) (crossS A E up g os).val.1 ∧
      List.Forall₂ (SpanAt E.X E.Y Q lo hi) E.src (crossS A E up g os).val.2 ∧
      (crossS A E up g os).cost ≤ K.xc E.n * (E.src.length + 1) := by
  have same := between_same (P := P) (Q := Q) st fun a => hz a.1
  have cost : 1 + ((K.lc E.n + 1) * E.src.length + 1) + ((K.pc E.n + 1) * E.src.length + 1) ≤ K.xc E.n * (E.src.length + 1) := by
    unfold Kit.xc; nlinarith [Nat.zero_le (K.lc E.n), Nat.zero_le (K.pc E.n)]
  cases up with
  | true =>
    simp only [old, ↓reduceIte] at s ⊢
    have l := lifts_ok e st.lo_grid st.grid rfl same.symm 1 s (sp.imp fun p o r => r)
    have q := passes_ok e st hz l.1 E.src os [] rfl sp
    simp only [crossS, ↓reduceIte, val_bind, cost_bind, cost_tick, val_pure, cost_pure]
    exact ⟨same ▸ l.1, q.1, by have := l.2; have := q.2; simp only [List.length_nil] at this; omega⟩
  | false =>
    simp only [old, Bool.false_eq_true, ↓reduceIte] at s ⊢
    have q := passes_ok e st hz s E.src os [] rfl sp
    have l := lifts_ok e st.grid st.lo_grid rfl same (-1) s (sp.imp fun p o r => ⟨r.1, fun t ht le => by
      have := r.2 t ht le; split_ifs at this ⊢ <;> omega⟩)
    simp only [crossS, Bool.false_eq_true, ↓reduceIte, val_bind, cost_bind, cost_tick, val_pure, cost_pure]
    exact ⟨same ▸ l.1, q.1, by have := l.2; have := q.2; simp only [List.length_nil] at this; omega⟩

/-! ### All later stages -/

variable (K E) in
/-- The stages from the cut `P` on. -/
def Chain (Zb Z : Grid) (h : ℕ) : (ℤ → ℤ) → List (Stage τ σ δ) → Prop
  | P, [] => P = above E.X E.Y []
  | P, g :: gs => ∃ Q, StageOk K E Zb P Q (between P Q Z) h (fun _ => Z) g ∧ Chain Zb Z h Q gs

theorem past_under {X Y : ℤ} (hu : Under X Y P Q) (hz : 1 ≤ z.1 ∧ z.1 ≤ X ∧ 1 ≤ z.2 ∧ z.2 ≤ Y) (hp : ¬ Past P z) : ¬ Past Q z := fun q =>
  hp (lt_of_le_of_lt (hu _ (by unfold IsV; omega)) q)

theorem carry_ok (e : EnvOk K E Zb) (st : Step E.X E.Y lo hi z) (up : Bool) : ∀ (gs : List (Stage τ σ δ)) (P : ℤ → ℤ) (os : List Span),
    Chain K E Zb (old up lo hi) h P gs → ¬ Past P z → List.Forall₂ (SpanAt E.X E.Y P lo hi) E.src os →
    Chain K E Zb (old up hi lo) h P (carryS A E up gs os).val.1 ∧ (carryS A E up gs os).val.1.length = gs.length ∧
      List.Forall₂ (SpanAt E.X E.Y (above E.X E.Y []) lo hi) E.src (carryS A E up gs os).val.2 ∧
      (carryS A E up gs os).cost ≤ (K.xc E.n + 1) * (E.src.length + 1) * gs.length + 1 := by
  intro gs
  induction gs with
  | nil => intro P os c _ sp; exact ⟨c, rfl, by simpa [carryS, show P = _ from c] using sp, by simp [carryS]⟩
  | cons g gs ih =>
    intro P os ⟨Q, s, c⟩ hz sp
    obtain ⟨Z₀, w⟩ := s.walls
    have x := cross_ok e st hz up s sp
    have r := ih Q _ c (past_under w.under (st.grid.box z st.mem) hz) x.2.1
    simp only [carryS, val_bind, cost_bind, cost_tick, val_pure, cost_pure, List.length_cons]
    refine ⟨⟨Q, x.1, r.1⟩, by rw [r.2.1], r.2.2.1, ?_⟩
    have := x.2.2
    have := r.2.2.2
    nlinarith

end DynLIS.CubeBlock.K8
