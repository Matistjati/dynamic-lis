import RangeLIS.PaperText.NSearchCost

/-! # `Legs(c, ±)` of Section 8 of paper 1, 1: the programs

The state is the one of the library (`K8.Leg`): the staircases by their turns, the matrix of each strip, the selector of each strip but the first, and for each `ν` the changes of
`d_ν(i,·)` since the build. New is the first part of the procedure, the strip `ν₀` of the point:

* "change the matrix of strip `ν₀` (lem:strip); this gives `r₀(t)` and `r₁(t)`; if `ν₀ ≥ 2`: repair the selector of strip `ν₀`";
* "for each `i` with `p_i < c`: `H_i :=` the `t` at which `d_ν₀(i,t)` changes, by (A); for all other `i`: `H_i := ∅`" (`editT`).

`firstT` is the case `ν₀ = 1`, `laterT` the case `ν₀ ≥ 2`. "The searches (A) and (B) below ask only about the state `up`. If `c` appears, they use the matrix, the weights and the selector
after the repair in the procedure, and if `c` disappears, those before it."

The lines for `ν = ν₀+1, …, g` are `K8.carryS`: for each `i` with `H_i ≠ ∅` the change on `H_i` is added to `d_{ν-1}(i,·)`, the selector of strip `ν` is repaired for `i`, and the new `H_i`
is found by (B). -/

set_option linter.style.longLine false

namespace RangeLIS.PaperText.Cube.Layer

open RangeLIS RangeLIS.Steps WaveLIS DirectLIS DynLIS.CubeOuter DynLIS.CubeBlock DynLIS.CubeBlock.K8

variable {γ τ σ δ : Type} (A : Parts γ τ σ δ) (E : Env γ)

/-- The point lies in strip 1, below the staircase `hi`. The rows are the single rows `s_i`. -/
def firstT (up : Bool) (z : Point) (hi : Cut) (s : τ) : Steps (τ × List Span) := do
  tick
  let t ← A.strip.toggle s z
  if up then
    let o ← editT E.X E.Y z (fun _ => oneT (A.strip.read t.1)) E.src (cutS E.X E.Y hi) t.2.1
    return (t.1, o)
  else
    let mv ← mapL swap t.2.1
    let o ← editT E.X E.Y z (fun _ => oneT (A.strip.read s)) E.src (cutS E.X E.Y hi) mv
    return (t.1, o)

/-- The point lies in the strip of the stage `g`, a strip `ν₀ ≥ 2`. -/
def laterT (up : Bool) (z : Point) (g : Stage τ σ δ) : Steps (Stage τ σ δ × List Span) := do
  tick
  let t ← A.strip.toggle g.strip z
  let g' := { g with strip := t.1 }
  let s ← A.sel.strip (g'.eyes A E) g.sel z t.2.1 t.2.2
  let g' := { g' with sel := s }
  if up then
    let o ← editT E.X E.Y z (fun i _ => g'.probe A E i) E.src (cutS E.X E.Y g.hi) t.2.1
    return (g', o)
  else
    let mv ← mapL swap t.2.1
    let o ← editT E.X E.Y z (fun i _ => g.probe A E i) E.src (cutS E.X E.Y g.hi) mv
    return (g', o)

/-- The point is past the lower staircase of the first stage. "For `ν < ν₀` nothing changes." -/
def enterT (up : Bool) (z : Point) : List (Stage τ σ δ) → Steps (List (Stage τ σ δ) × List Span)
  | [] => do
    tick
    return ([], [])
  | g :: gs => do
    tick
    let x ← cutS E.X E.Y g.hi (z.2 - z.1)
    if x < z.1 then
      let r ← enterT up z gs
      return (g :: r.1, r.2)
    else
      let e ← laterT A E up z g
      let r ← carryS A E up gs e.2
      return (e.1 :: r.1, r.2)

/-- The strip of the point and all later ones. -/
def stripsT (up : Bool) (z : Point) (L : Leg γ τ σ δ) : Steps (τ × List (Stage τ σ δ) × List Span) := do
  tick
  let x ← cutS L.env.X L.env.Y L.hi (z.2 - z.1)
  if x < z.1 then
    let r ← enterT A L.env up z L.rest
    return (L.strip, r)
  else
    let e ← firstT A L.env up z L.hi L.strip
    let r ← carryS A L.env up L.rest e.2
    return (e.1, r)

/-- **`Legs(c, ±)`.** The structure finds itself whether the point appears (`isNewS`). -/
def toggleT (L : Leg γ τ σ δ) (z : Point) : Steps (Leg γ τ σ δ × List Span) := do
  tick
  let up ← isNewS A L.live z
  let v : ℤ := if up then 1 else -1
  let live ← A.dom.add L.live z.1 z.2 v
  let r ← stripsT A up z L
  let log ← K8.eachS (fun d i a b => boxS A d i a b v) L.log 0 r.2.2
  let out ← mapL (toKeys L.env.X) r.2.2
  return ({ L with live := live, strip := r.1, rest := r.2.1, log := log }, out)

/-! ### The strip of the point is right -/

variable {A E} {K : Kit A} {Zb lo hi : Grid} {P Q : ℤ → ℤ} {h : ℕ} {g : Stage τ σ δ} {z : Point}

/-- One question of (A). -/
def askC (K : Kit A) (n : ℕ) : ℕ := K.kp n + K.pT.unit n (rc n) + 1

/-- The search (A), for each source and each changed value of `π`. -/
def searchC (K : Kit A) (n : ℕ) : ℕ := 200 * lg n ^ 2 * (askC K n + 1)

/-- The work per point of height and per source at the strip of the point. -/
def stripC (K : Kit A) (n : ℕ) : ℕ := 40 * (K.pT.unit n (rc n) + K.pS.unit n (K.ec n) + searchC K n + lg n + 1)

theorem strip_total {n k a b c m : ℕ} (ha : a ≤ K.pT.unit n (rc n) * (h + 2)) (hb : b ≤ K.pS.unit n (K.ec n) * (4 * h + k + 13))
    (hc : c ≤ searchC K n * (m + k + 1)) (hm : m ≤ 2 * h + 6) : 1 + (a + (b + (m + 1 + c))) ≤ stripC K n * (h + k + 1) := by
  have hc := hc.trans (Nat.mul_le_mul_left _ (show _ ≤ 2 * h + k + 7 by omega))
  unfold stripC
  generalize K.pT.unit n (rc n) = u1 at *
  generalize K.pS.unit n (K.ec n) = u2 at *
  generalize searchC K n = u3 at *
  nlinarith [Nat.zero_le (u1 * h), Nat.zero_le (u2 * h), Nat.zero_le (u3 * h), Nat.zero_le (u1 * k), Nat.zero_le (u2 * k),
    Nat.zero_le (u3 * k), Nat.zero_le (lg n * h), Nat.zero_le (lg n * k)]

/-- The search (A) in a stage `g'` that is right for the state with the point. -/
theorem later_all (e : EnvOk K E Zb) {g' : Stage τ σ δ} {Z₀ : Grid} {F : ℤ → ℤ → ℤ} (w : Walls E P Q Z₀) (st : Step E.X E.Y lo hi z) (pP : Past P z) (pQ : ¬ Past Q z)
    (fr : ∀ i < E.src.length, (shelf E Zb P Q Z₀ (between P Q hi) F).From i hi) (se : (shelf E Zb P Q Z₀ (between P Q hi) F).See (g'.eyes A E) (K.ec E.n))
    (sl : K.iS g'.sel (shelf E Zb P Q Z₀ (between P Q hi) F)) (rh : Reads Q (cutS E.X E.Y g'.hi) (rc E.n)) {mv : List (ℤ × ℤ × ℤ)}
    (hm : IsMoves E.X E.Y P Q (between P Q lo) (between P Q hi) mv) :
    List.Forall₂ (SpanAt E.X E.Y Q lo hi) E.src (editT E.X E.Y z (fun i _ => g'.probe A E i) E.src (cutS E.X E.Y g'.hi) mv).val ∧
      (editT E.X E.Y z (fun i _ => g'.probe A E i) E.src (cutS E.X E.Y g'.hi) mv).cost ≤ searchC K E.n * (mv.length + E.src.length + 1) := by
  have g2 := good e w fr
  have pr : ∀ (i : ℕ) (t a b : ℤ), i < E.src.length → IsV E.X E.Y t → (shelf E Zb P Q Z₀ (between P Q hi) F).Best i t a b (g'.probe A E i t a b).val ∧
      (g'.probe A E i t a b).cost ≤ askC K E.n := fun i t a b hi' ht => by
    have := (K.sel E.n (K.ec E.n) _ _ g2 se).2.1 g'.sel i t a b sl hi' ht
    exact ⟨this.1, this.2.trans (by unfold askC Kit.kp; omega)⟩
  have rq : Reads Q (cutS E.X E.Y g'.hi) (askC K E.n) := fun i => ⟨(rh i).1, (rh i).2.trans (by unfold askC Kit.kp; omega)⟩
  have el := st.eq
  have each : ∀ (i : ℕ) (p : Point) (A' B' : K7.Runs), E.src[i]? = some p → p.1 < z.1 ∧ p.2 < z.2 → K7.Covers E.X E.Y A' (K7.First E.X E.Y (K7.Uses P Q hi z)) →
      K7.Covers E.X E.Y B' (K7.Last E.X E.Y (K7.Uses P Q hi z)) → SpanAt E.X E.Y Q (hi.erase z) hi p (searchT E.X E.Y (columnsT E.X E.Y z (cutS E.X E.Y g'.hi)).val.1
        (columnsT E.X E.Y z (cutS E.X E.Y g'.hi)).val.2 (g'.probe A E i) (K7.lookS E.Y A' B')).val := fun i p A' B' hp dm CA CB =>
    later_search (S := shelf E Zb P Q Z₀ (between P Q hi) F) K.stripS g2 st.mem hp (fr i (lt_of_get hp)) pP pQ dm (fun t => (rh t).1) CA CB
      fun t a b ht => (pr i t a b (lt_of_get hp) ht).1
  subst el
  exact editT_ok K.stripS K.unitS w.cutP w.cutQ w.under st.grid st.mem pQ e.hn rq hm (pr := fun i _ => g'.probe A E i) (src := E.src)
    (fun i p t a b hp ht => (pr i t a b (lt_of_get hp) ht).2) each

theorem laterT_ok (e : EnvOk K E Zb) (st : Step E.X E.Y lo hi z) (pP : Past P z) (pQ : ¬ Past Q z) (up : Bool)
    (s : StageOk K E Zb P Q (between P Q (old up lo hi)) h (fun _ => old up lo hi) g) :
    StageOk K E Zb P Q (between P Q (old up hi lo)) (h + 1) (fun _ => old up hi lo) (laterT A E up z g).val.1 ∧
      List.Forall₂ (SpanAt E.X E.Y Q lo hi) E.src (laterT A E up z g).val.2 ∧
      (laterT A E up z g).cost ≤ stripC K E.n * (h + E.src.length + 1) := by
  obtain ⟨F, Z₀, w, d, sl, fr⟩ := s.sel
  have sb := between_step (P := P) (Q := Q) st pP pQ
  have fl := flip_step sb up
  rw [← between_old, ← between_old] at fl
  obtain ⟨t1, t2, t3, t4⟩ := ((K.strip E.n (rc E.n) E.X E.Y P Q e.hX e.hY e.hn w.cutP w.cutQ w.under).2 g.strip _ s.strip).2 _ z fl.1 fl.2 pP pQ
  obtain ⟨m1, m2, m3, m4⟩ := few K.unitS K.toggleS st w.cutP w.cutQ w.under pP pQ up t2 t3 s.high
  have fr' : ∀ i < E.src.length, (shelf E Zb P Q Z₀ (between P Q (old up hi lo)) F).From i (old up hi lo) := fun i hi' =>
    ⟨(old_grid st up).2, rfl, fun p hp x hx le => ((fr i hi').2.2 p hp x hx le).trans (before_old st w.cutP pP up hx p).symm⟩
  have g1 := good e w fr
  have g2 := good e w fr'
  have s1 := see e w s.lo s.hi s.strip d
  have s2 := see e w s.lo s.hi t1 d
  have sel := (K.sel E.n (K.ec E.n) _ _ g2 s2).2.2.2 g.sel _ z _ _ sl g1 ⟨_, fr⟩ ⟨_, fr'⟩ rfl fl.1 t2 t3
  have c1 : (A.strip.toggle g.strip z).cost ≤ K.pT.unit E.n (rc E.n) * (h + 2) := t4.trans (Nat.mul_le_mul_left _ (by have := s.high; omega))
  have c2 := sel.2.trans (Nat.mul_le_mul_left _ (show _ ≤ 4 * h + E.src.length + 13 by change _ + E.src.length + 1 ≤ _; omega))
  cases up with
  | true =>
    simp only [↓reduceIte, List.map_id] at m1
    have ed := later_all (g' := ⟨g.lo, g.hi, (A.strip.toggle g.strip z).val.1, _, g.log⟩) e w st pP pQ fr' s2 sel.1 s.hi m1
    refine ⟨⟨s.lo, s.hi, t1, ⟨F, Z₀, w, d, sel.1, fr'⟩, m4⟩, ed.1, ?_⟩
    have t := strip_total c1 c2 ed.2 m2
    simp only [laterT, ↓reduceIte, cost_bind, cost_tick, cost_pure, add_zero]
    refine le_trans ?_ t
    exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.le_add_left _ _) _) _) _
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at m1
    have ed := later_all (g' := g) e w st pP pQ fr s1 sl s.hi m1
    refine ⟨⟨s.lo, s.hi, t1, ⟨F, Z₀, w, d, sel.1, fr'⟩, m4⟩, ed.1, ?_⟩
    have e3 := ed.2
    rw [List.length_map] at e3
    simp only [laterT, Bool.false_eq_true, ↓reduceIte, cost_bind, cost_tick, cost_pure, cost_mapL, val_mapL, add_zero]
    exact strip_total c1 c2 e3 m2

theorem firstT_ok (e : EnvOk K E Zb) (st : Step E.X E.Y lo hi z) (up : Bool) (hQ : IsCut E.X E.Y Q) (hu : Under E.X E.Y (low E.X E.Y E.src) Q)
    (pP : Past (low E.X E.Y E.src) z) (pQ : ¬ Past Q z) {s : τ} {a : Cut} (ra : Reads Q (cutS E.X E.Y a) (rc E.n))
    (inv : K.iT E.n (rc E.n) E.X E.Y (low E.X E.Y E.src) Q s (between (low E.X E.Y E.src) Q (old up lo hi)))
    (hh : DynLIS.lis ((between (low E.X E.Y E.src) Q (old up lo hi)).map Prod.snd) ≤ h) :
    K.iT E.n (rc E.n) E.X E.Y (low E.X E.Y E.src) Q (firstT A E up z a s).val.1 (between (low E.X E.Y E.src) Q (old up hi lo)) ∧
      DynLIS.lis ((between (low E.X E.Y E.src) Q (old up hi lo)).map Prod.snd) ≤ h + 1 ∧
      List.Forall₂ (SpanAt E.X E.Y Q lo hi) E.src (firstT A E up z a s).val.2 ∧
      (firstT A E up z a s).cost ≤ stripC K E.n * (h + E.src.length + 1) := by
  have hV := low_cut e.hX e.hY E.src
  have sb := between_step (P := low E.X E.Y E.src) (Q := Q) st pP pQ
  have fl := flip_step sb up
  rw [← between_old, ← between_old] at fl
  have G := (K.strip E.n (rc E.n) E.X E.Y _ Q e.hX e.hY e.hn hV hQ hu).2
  obtain ⟨t1, t2, t3, t4⟩ := (G s _ inv).2 _ z fl.1 fl.2 pP pQ
  obtain ⟨m1, m2, m3, m4⟩ := few K.unitS K.toggleS st hV hQ hu pP pQ up t2 t3 hh
  have on : ∀ p ∈ E.src, vertex (low E.X E.Y E.src) (p.2 - p.1) = p ∧ IsV E.X E.Y (p.2 - p.1) := fun p hp =>
    ⟨e.low p hp, by have := e.box p hp; unfold IsV; omega⟩
  have rq : Reads Q (cutS E.X E.Y a) (askC K E.n) := fun i => ⟨(ra i).1, (ra i).2.trans (by unfold askC Kit.kp; omega)⟩
  have c1 := t4.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hh 2))
  rw [st.eq] at m1
  -- the search with a strip that is right for the state with the point
  have search : ∀ (s' : τ) (mv : List (ℤ × ℤ × ℤ)), K.iT E.n (rc E.n) E.X E.Y (low E.X E.Y E.src) Q s' (between (low E.X E.Y E.src) Q hi) →
      IsMoves E.X E.Y (low E.X E.Y E.src) Q (between (low E.X E.Y E.src) Q (hi.erase z)) (between (low E.X E.Y E.src) Q hi) mv →
      List.Forall₂ (SpanAt E.X E.Y Q lo hi) E.src (editT E.X E.Y z (fun _ => oneT (A.strip.read s')) E.src (cutS E.X E.Y a) mv).val ∧
        (editT E.X E.Y z (fun _ => oneT (A.strip.read s')) E.src (cutS E.X E.Y a) mv).cost ≤ searchC K E.n * (mv.length + E.src.length + 1) :=
    fun s' mv is hm => by
      have rd := (G s' _ is).1
      have ed := editT_ok K.stripS K.unitS hV hQ hu st.grid st.mem pQ e.hn rq hm (pr := fun _ => oneT (A.strip.read s')) (src := E.src)
        (fun i p t a b hp ht => by
          have := (rd _ t (on p (mem_of_get hp)).2 ht).2
          simp only [oneT, cost_bind, cost_tick, cost_ite, cost_pure]
          unfold askC; split_ifs <;> omega)
        fun i p A' B' hp dm CA CB => first_search K.stripS hV hQ st.grid st.mem pQ (on p (mem_of_get hp)).1 (on p (mem_of_get hp)).2 dm (fun t => (ra t).1)
          CA CB fun t ht => by rw [(rd _ t (on p (mem_of_get hp)).2 ht).1, mat_between]
      rw [← st.eq] at ed
      exact ed
  cases up with
  | true =>
    simp only [↓reduceIte, List.map_id] at m1
    have ed := search _ _ t1 m1
    refine ⟨t1, m4, ed.1, ?_⟩
    simp only [firstT, ↓reduceIte, cost_bind, cost_tick, cost_pure, add_zero]
    refine le_trans ?_ (strip_total c1 (Nat.zero_le _) ed.2 m2)
    omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at m1
    have ed := search _ _ inv m1
    have e3 := ed.2
    rw [List.length_map] at e3
    refine ⟨t1, m4, ed.1, ?_⟩
    simp only [firstT, Bool.false_eq_true, ↓reduceIte, cost_bind, cost_tick, cost_pure, cost_mapL, val_mapL, add_zero]
    refine le_trans ?_ (strip_total c1 (Nat.zero_le _) e3 m2)
    omega

end RangeLIS.PaperText.Cube.Layer
