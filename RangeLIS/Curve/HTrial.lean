import RangeLIS.Curve.HTwo

/-!
# Letter H, proofs 4: preparing the trials of one block (H3)

**Paper:** `thm:ordered-maxima`, `lem:peak`.  `rise_part` belongs to `lem:peak`; `fall_part` belongs to `lem:peak`.

`Z = R_i - W_k` "first weakly increases and then weakly decreases, allowing an arbitrary jump between the two pieces" (`site_mono`, `rise_part`, `fall_part`), the pieces on which `θ = Z + Y` is monotone, and `m = max θ`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.High

open RangeLIS.Steps
open RangeLIS.BelowHalf.Meet (Rising Mat Top Wins)
open RangeLIS.BelowHalf.Store (Splits)

variable {ι σ : Type} {G : Group ι} {E : Reads ι σ} {I : ι → σ → (ℤ → ℤ) → Prop} {F : ℕ} {pr t : ℕ} {c : ι}

/-- The request has its terminal in the cell. -/
def Group.Req (G : Group ι) (c : ι) (i : ℤ) : Prop := (G.box c).a ≤ i ∧ i < (G.box c).e

theorem Group.Ok.req (h : G.Ok t) (hc : c ∈ G.vis) {i : ℤ} (hi : G.Req c i) : 0 ≤ i ∧ i < G.b ∧ (G.box c).z0 ≤ G.j i ∧ G.j i ≤ (G.box c).z1 := by
  obtain ⟨a, b, d, e⟩ := h.range c hc
  have h1 : 0 ≤ i := a.trans hi.1
  have h2 : i < G.b := by have := hi.2; omega
  exact ⟨h1, h2, (e i h1 h2).1 hi⟩

/-- `K_i` has increasing differences in the request and the pivot, on the requests of the cell. -/
theorem Group.Ok.W_rising (h : G.Ok t) (hc : c ∈ G.vis) : Rising (full (G.box c).a ((G.box c).e - 1) (G.box c).p0 (G.box c).p1) (G.W c) := by
  obtain ⟨r1, r2, r3, -⟩ := h.range c hc
  obtain ⟨x1, x2, x3⟩ := h.cellX c hc
  exact Rising.prod (Rising.mono h.fh r1 (by omega) x1 x3) (h.first c hc).2 x2

theorem Group.Ok.K_rising (h : G.Ok t) (hc : c ∈ G.vis) : Rising (full (G.box c).a ((G.box c).e - 1) (G.box c).p0 (G.box c).p1) (G.K c) := by
  refine Rising.add (h.W_rising hc) (rising_of fun s t' j k a1 a2 a3 a4 a5 a6 => ?_)
  obtain ⟨b1, b2, b3, b4⟩ := h.req hc (i := s) ⟨a1, by omega⟩
  obtain ⟨d1, d2, d3, d4⟩ := h.req hc (i := t') ⟨by omega, by omega⟩
  have := Rising.use (h.second c hc).2 a4 a5 a6 b3 (h.ends s t' b1 a2 d2) d4
  omega

/-! ### One maximum of the old search against the restricted one -/

section

variable {i k s0 s1 : ℤ} {y : ℤ → ℤ}

/-- the winning site of `W_k` does not decrease with the pivot -/
theorem site_mono (h : G.Ok t) (hc : c ∈ G.vis) (hy : ∀ p, (G.box c).p0 ≤ p → p ≤ (G.box c).p1 → First (G.box c).x0 (G.box c).x1 (fun x => G.fh k x + (G.leg c).A0 x p) (y p)) {p p' : ℤ} (h1 : (G.box c).p0 ≤ p) (h2 : p ≤ p') (h3 : p' ≤ (G.box c).p1) :
    y p ≤ y p' := by
  have R : Rising (full (G.box c).p0 (G.box c).p1 (G.box c).x0 (G.box c).x1) fun p x => G.fh k x + (G.leg c).A0 x p :=
    rising_of fun s t j k a1 a2 a3 a4 a5 a6 => by have := Rising.use (h.first c hc).2 a4 a5 a6 a1 a2 a3; omega
  exact first_mono R h1 h2 h3 (hy p h1 (h2.trans h3)) (hy p' (h1.trans h2) h3)

variable (h : G.Ok t) (hc : c ∈ G.vis) (hi : G.Req c i) (hk : G.Req c k) (hs0 : (G.box c).x0 ≤ s0) (hs : s0 ≤ s1) (hs1 : s1 ≤ (G.box c).x1)
  (hy : ∀ p, (G.box c).p0 ≤ p → p ≤ (G.box c).p1 → First (G.box c).x0 (G.box c).x1 (fun x => G.fh k x + (G.leg c).A0 x p) (y p))

include h hc hi hk hs0 hs hs1 hy

/-- The first part: "the difference is nondecreasing while `y(p) < s₀`" (`i ≤ k`), "while `y(p) ≤ s₁`" (`k < i`). -/
theorem rise_part {p p' : ℤ} (h1 : (G.box c).p0 ≤ p) (h2 : p ≤ p') (h3 : p' ≤ (G.box c).p1) (q : ¬if i ≤ k then s0 ≤ y p' else s1 < y p') : G.R c i s0 s1 p - G.W c k p ≤ G.R c i s0 s1 p' - G.W c k p' := by
  obtain ⟨x, x1, x2, e⟩ := mx_mem (f := fun x => G.fh i x + (G.leg c).A0 x p) hs
  have e' := (hy p' (h1.trans h2) h3).1.eq
  have b := (hy p' (h1.trans h2) h3).1.1
  have k1 := le_mx (f := fun x => G.fh i x + (G.leg c).A0 x p') x1 x2
  have k2 := le_mx (f := fun x => G.fh k x + (G.leg c).A0 x p) b.1 b.2
  have k3 := le_mx (f := fun x => G.fh k x + (G.leg c).A0 x p) (hs0.trans x1) (x2.trans hs1)
  unfold Group.R Group.W
  rcases le_total (y p') x with o | o
  · have := Rising.use (h.first c hc).2 b.1 o (x2.trans hs1) h1 h2 h3
    omega
  · split_ifs at q with g
    · omega
    · have k4 := le_mx (f := fun x => G.fh i x + (G.leg c).A0 x p') (x1.trans o) (by omega : y p' ≤ s1)
      obtain ⟨i1, i2, -⟩ := h.req hc hi
      obtain ⟨j1, j2, -⟩ := h.req hc hk
      obtain ⟨X1, -, X3⟩ := h.cellX c hc
      have := Rising.use h.fh j1 (by omega : k ≤ i) (by omega : i ≤ G.b - 1) (X1.trans (hs0.trans x1)) o (b.2.trans X3)
      omega

/-- The second part: "once `y(p) ≥ s₀` the difference is nonincreasing" (`i ≤ k`), "once `y(p) > s₁`" (`k < i`). -/
theorem fall_part {p p' : ℤ} (h1 : (G.box c).p0 ≤ p) (h2 : p ≤ p') (h3 : p' ≤ (G.box c).p1) (q : if i ≤ k then s0 ≤ y p else s1 < y p) : G.R c i s0 s1 p' - G.W c k p' ≤ G.R c i s0 s1 p - G.W c k p := by
  obtain ⟨x, x1, x2, e⟩ := mx_mem (f := fun x => G.fh i x + (G.leg c).A0 x p') hs
  have e' := (hy p h1 (h2.trans h3)).1.eq
  have b := (hy p h1 (h2.trans h3)).1.1
  have k1 := le_mx (f := fun x => G.fh i x + (G.leg c).A0 x p) x1 x2
  have k2 := le_mx (f := fun x => G.fh k x + (G.leg c).A0 x p') b.1 b.2
  have k3 := le_mx (f := fun x => G.fh k x + (G.leg c).A0 x p') (hs0.trans x1) (x2.trans hs1)
  unfold Group.R Group.W
  rcases le_total x (y p) with o | o
  · have := Rising.use (h.first c hc).2 (hs0.trans x1) o b.2 h1 h2 h3
    omega
  · split_ifs at q with g
    · have k4 := le_mx (f := fun x => G.fh i x + (G.leg c).A0 x p) q (o.trans x2)
      obtain ⟨i1, i2, -⟩ := h.req hc hi
      obtain ⟨j1, j2, -⟩ := h.req hc hk
      obtain ⟨X1, -, X3⟩ := h.cellX c hc
      have := Rising.use h.fh i1 g (by omega : k ≤ G.b - 1) (X1.trans b.1) o (by omega)
      omega
    · omega

end

/-! ### The pieces -/

/-- A job is right: the ranges, and the working optimizer with its known scalar has the weights `W_k` on `P`; outside it has them too and `k = i` (meeting case), or it loses strictly there at the terminal of `i`. -/
structure JobOk (G : Group ι) (I : ι → σ → (ℤ → ℤ) → Prop) (J : Job ι σ) : Prop where
  vis : J.ask.c ∈ G.vis
  req : G.Req J.ask.c J.ask.i
  name : G.Req J.ask.c J.k
  sites : (G.box J.ask.c).x0 ≤ J.ask.s0 ∧ J.ask.s0 ≤ J.ask.s1 ∧ J.ask.s1 ≤ (G.box J.ask.c).x1
  pivots : (G.box J.ask.c).p0 ≤ J.ask.lo ∧ J.ask.lo ≤ J.ask.hi ∧ J.ask.hi ≤ (G.box J.ask.c).p1
  ver : ∃ w, I J.ask.c J.s w ∧ (∀ p, J.ask.lo ≤ p → p ≤ J.ask.hi → w p + J.off = G.W J.ask.c J.k p) ∧
    ((J.k = J.ask.i ∧ ∀ p, (G.box J.ask.c).p0 ≤ p → p ≤ (G.box J.ask.c).p1 → w p + J.off = G.W J.ask.c J.k p) ∨ Excess (G.box J.ask.c) (G.leg J.ask.c).C0 w J.ask.lo J.ask.hi (G.j J.ask.i) (G.j J.ask.i) (-1))

/-- `θ(p) = C*_i(p) - W_k(p) + E_i(p)` -/
def Theta (G : Group ι) (J : Job ι σ) (p : ℤ) : ℤ := G.R J.ask.c J.ask.i J.ask.s0 J.ask.s1 p - G.W J.ask.c J.k p + G.Y J.ask.c J.ask.i J.ask.s0 J.ask.s1 p

/-- The known part. -/
def Known (G : Group ι) (J : Job ι σ) (p : ℤ) : ℤ := G.Y J.ask.c J.ask.i J.ask.s0 J.ask.s1 p

/-- The pieces of a job from `u` on: they carry the values of `Y`, and `R_i - W_k` is monotone on each. -/
def Pieces (G : Group ι) (J : Job ι σ) (u : ℤ) (l : List Piece) : Prop :=
  Splits (Known G J) J.ask.hi u l ∧ ∀ r ∈ l, Mono (fun p => G.R J.ask.c J.ask.i J.ask.s0 J.ask.s1 p - G.W J.ask.c J.k p) r.1 r.2.1

theorem theta_spec {J : Job ι σ} (hE : E.Good G I F pr) (hJ : JobOk G I J) (y : ℤ) {p : ℤ} (h1 : J.ask.lo ≤ p) (h2 : p ≤ J.ask.hi) :
    (theta E J y p).val = G.R J.ask.c J.ask.i J.ask.s0 J.ask.s1 p - G.W J.ask.c J.k p + y ∧ (theta E J y p).cost ≤ 2 * pr := by
  have q1 := hJ.pivots.1.trans h1
  have q2 := h2.trans hJ.pivots.2.2
  obtain ⟨a1, a2⟩ := hE.R _ hJ.vis _ hJ.req.1 hJ.req.2 _ _ hJ.sites.1 hJ.sites.2.1 hJ.sites.2.2 p q1 q2
  obtain ⟨b1, b2⟩ := hE.W _ hJ.vis _ hJ.name.1 hJ.name.2 p q1 q2
  unfold theta
  simp only [val_bind, cost_bind, val_pure, cost_pure, a1, b1]
  exact ⟨trivial, by omega⟩

theorem Pieces.cons {J : Job ι σ} {u : ℤ} {r : Piece} {l : List Piece} (h : Pieces G J u (r :: l)) :
    r.1 = u ∧ u ≤ r.2.1 ∧ r.2.1 ≤ J.ask.hi ∧ (∀ p, u ≤ p → p ≤ r.2.1 → Known G J p = r.2.2) ∧ Mono (Theta G J) u r.2.1 ∧ Pieces G J (r.2.1 + 1) l := by
  obtain ⟨⟨⟨a1, a2, a3⟩, a4, a5⟩, b⟩ := h
  refine ⟨a1, a2, a3, a4, ?_, a5, fun q hq => b q (List.mem_cons_of_mem _ hq)⟩
  have m := b r List.mem_cons_self
  rw [a1] at m
  have k : ∀ p, u ≤ p → p ≤ r.2.1 → Theta G J p = G.R J.ask.c J.ask.i J.ask.s0 J.ask.s1 p - G.W J.ask.c J.k p + r.2.2 := fun p p1 p2 => by rw [← a4 p p1 p2]; rfl
  refine m.imp (fun m i j i1 i2 i3 => ?_) fun m i j i1 i2 i3 => ?_
  all_goals
    rw [k i i1 (i2.trans i3), k j (i1.trans i2) i3]
    have := m i j i1 i2 i3
    dsimp only at this; omega

/-! ### `cutAt` -/

theorem cutAt_spec {f : ℤ → ℤ} {μ hi : ℤ} : ∀ (l : List Piece) (u : ℤ), Splits f hi u l →
    Splits f hi u (cutAt μ l).val ∧ (∀ r ∈ (cutAt μ l).val, u ≤ r.1 ∧ r.2.1 ≤ hi ∧ (r.2.1 < μ ∨ μ ≤ r.1)) ∧ (cutAt μ l).val.length ≤ 2 * l.length ∧ (cutAt μ l).cost = l.length + 1
  | [], u, h => ⟨h, by simp [cutAt], by simp [cutAt], by simp [cutAt]⟩
  | (u', v, y) :: l, u, h => by
    obtain ⟨⟨a1, a2, a3⟩, a4, a5⟩ := h
    dsimp only at a1 a2 a3 a4 a5
    subst a1
    obtain ⟨b1, b2, b3, b4⟩ := cutAt_spec l (v + 1) a5
    unfold cutAt
    simp only [val_bind, cost_bind, cost_tick, val_ite, cost_ite, val_pure, cost_pure]
    refine ⟨?_, ?_, ?_, ?_⟩
    · split_ifs with k
      · exact ⟨⟨rfl, by dsimp only; omega, by dsimp only; omega⟩, fun i i1 i2 => a4 i i1 (by dsimp only at i2; omega), ⟨by dsimp only; omega, by dsimp only; omega, a3⟩, fun i i1 i2 => a4 i (by dsimp only at i1; omega) i2, b1⟩
      · exact ⟨⟨rfl, a2, a3⟩, a4, b1⟩
    · split_ifs with k <;> intro r hr <;> simp only [List.mem_cons] at hr
      · rcases hr with rfl | rfl | hr
        · exact ⟨le_rfl, by dsimp only; omega, Or.inl (by dsimp only; omega)⟩
        · exact ⟨by dsimp only; omega, a3, Or.inr le_rfl⟩
        · obtain ⟨c1, c2, c3⟩ := b2 r hr
          exact ⟨by omega, c2, c3⟩
      · rcases hr with rfl | hr
        · exact ⟨le_rfl, a3, by dsimp only; omega⟩
        · obtain ⟨c1, c2, c3⟩ := b2 r hr
          exact ⟨by omega, c2, c3⟩
    · split_ifs <;> simp only [List.length_cons] <;> omega
    · split_ifs <;> simp only [List.length_cons] <;> omega

/-! ### The maximum of `θ` -/

theorem topEnd_spec {J : Job ι σ} (hE : E.Good G I F pr) (hJ : JobOk G I J) : ∀ (l : List Piece) (u : ℤ), J.ask.lo ≤ u → Pieces G J u l →
    (u ≤ J.ask.hi → ∃ m, (topEnd E J l).val = some m ∧ (∃ p, u ≤ p ∧ p ≤ J.ask.hi ∧ Theta G J p = m) ∧ ∀ p, u ≤ p → p ≤ J.ask.hi → Theta G J p ≤ m) ∧
      (J.ask.hi < u → (topEnd E J l).val = none) ∧ (topEnd E J l).cost ≤ l.length * (4 * pr + 1) + 1
  | [], u, hu, h => ⟨fun q => absurd h.1 (not_lt.2 q), fun _ => rfl, by simp [topEnd]⟩
  | (u', v, y) :: l, u, hu, h => by
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h.cons
    dsimp only at a1 a2 a3 a4 a5 a6
    subst a1
    obtain ⟨b1, b2, b3⟩ := topEnd_spec hE hJ l (v + 1) (by omega) a6
    obtain ⟨c1, c2⟩ := theta_spec hE hJ y hu (a2.trans a3)
    obtain ⟨d1, d2⟩ := theta_spec hE hJ y (hu.trans a2) a3
    have e1 : (theta E J y u').val = Theta G J u' := by rw [c1, ← a4 u' le_rfl a2]; rfl
    have e2 : (theta E J y v).val = Theta G J v := by rw [d1, ← a4 v a2 le_rfl]; rfl
    have here : ∀ p, u' ≤ p → p ≤ v → Theta G J p ≤ max (Theta G J u') (Theta G J v) := fun p p1 p2 => by
      rcases a5 with m | m
      · exact (m p v p1 p2 le_rfl).trans (le_max_right _ _)
      · exact (m u' p le_rfl p1 p2).trans (le_max_left _ _)
    have at' : ∃ p, u' ≤ p ∧ p ≤ v ∧ Theta G J p = max (Theta G J u') (Theta G J v) := by
      rcases le_total (Theta G J u') (Theta G J v) with o | o
      · exact ⟨v, a2, le_rfl, (max_eq_right o).symm⟩
      · exact ⟨u', le_rfl, a2, (max_eq_left o).symm⟩
    unfold topEnd
    simp only [val_bind, cost_bind, cost_tick, val_pure, cost_pure, e1, e2]
    refine ⟨fun _ => ?_, fun q => by omega, by
      have : (l.length + 1) * (4 * pr + 1) = l.length * (4 * pr + 1) + (4 * pr + 1) := by ring
      rw [List.length_cons, this]; omega⟩
    by_cases k : v + 1 ≤ J.ask.hi
    · obtain ⟨m, m1, ⟨p, p1, p2, p3⟩, m3⟩ := b1 k
      rw [m1]
      refine ⟨_, rfl, ?_, fun q q1 q2 => ?_⟩
      · obtain ⟨p', q1, q2, q3⟩ := at'
        rcases le_total m (max (Theta G J u') (Theta G J v)) with o | o
        · exact ⟨p', q1, q2.trans a3, by simp only [Option.elim_some]; rw [max_eq_left o, q3]⟩
        · exact ⟨p, by omega, p2, by simp only [Option.elim_some]; rw [max_eq_right o, p3]⟩
      · simp only [Option.elim_some]
        by_cases o : q ≤ v
        · exact (here q q1 o).trans (le_max_left _ _)
        · exact (m3 q (by omega) q2).trans (le_max_right _ _)
    · rw [b2 (by omega)]
      obtain ⟨p', q1, q2, q3⟩ := at'
      exact ⟨_, rfl, ⟨p', q1, q2.trans a3, q3⟩, fun q q1 q2 => here q q1 (by omega)⟩

/-! ### A prepared trial -/

/-- A prepared trial is right.  `μ` is the division of `Z`. -/
structure TrialOk (G : Group ι) (I : ι → σ → (ℤ → ℤ) → Prop) (T : Trial ι σ) : Prop where
  job : JobOk G I T.toJob
  cuts : Pieces G T.toJob T.ask.lo T.cuts
  hit : ∃ p, T.ask.lo ≤ p ∧ p ≤ T.ask.hi ∧ Theta G T.toJob p = T.m
  le : ∀ p, T.ask.lo ≤ p → p ≤ T.ask.hi → Theta G T.toJob p ≤ T.m
  one : ∃ μ, T.ask.lo ≤ μ ∧ μ ≤ T.ask.hi + 1 ∧ (∀ p, T.ask.lo ≤ p → p + 1 < μ → Theta G T.toJob p - Theta G T.toJob (p + 1) ≤ (Known G T.toJob (p + 1) - Known G T.toJob p).natAbs) ∧
    ∀ p, μ ≤ p → p < T.ask.hi → Theta G T.toJob (p + 1) - Theta G T.toJob p ≤ (Known G T.toJob (p + 1) - Known G T.toJob p).natAbs

theorem trial_spec {J : Job ι σ} {L : ℕ} {rs : List Piece} (hG : G.Ok t) (hE : E.Good G I F pr) (hJ : JobOk G I J) (hL : (G.box J.ask.c).p1 - (G.box J.ask.c).p0 + 2 ≤ 2 ^ L) (hr : Splits (Known G J) J.ask.hi J.ask.lo rs) :
    let T := trial E L J rs
    TrialOk G I T.val ∧ T.val.toJob = J ∧ T.val.lam = 1 ∧ T.val.cuts.length ≤ 2 * rs.length ∧ T.cost ≤ L * (pr + 1) + rs.length * (8 * pr + 3) + 3 := by
  obtain ⟨P1, P2, P3⟩ := hJ.pivots
  set q : ℤ → Steps Bool := fun p => do let x ← E.site J.ask.c J.k p; return if J.ask.i ≤ J.k then J.ask.s0 ≤ x else J.ask.s1 < x with hq
  have st := fun p (p1 : (G.box J.ask.c).p0 ≤ p) (p2 : p ≤ (G.box J.ask.c).p1) => hE.site _ hJ.vis _ hJ.name.1 hJ.name.2 p p1 p2
  have hy := fun p p1 p2 => (st p p1 p2).1
  have qv : ∀ p, (q p).val = true ↔ if J.ask.i ≤ J.k then J.ask.s0 ≤ (E.site J.ask.c J.k p).val else J.ask.s1 < (E.site J.ask.c J.k p).val := fun p => by
    simp only [hq, val_bind, val_pure]; split_ifs <;> simp
  have qm : ∀ p p', (G.box J.ask.c).p0 ≤ p → p ≤ p' → p' ≤ (G.box J.ask.c).p1 → (q p).val = true → (q p').val = true := fun p p' p1 p2 p3 => by
    rw [qv, qv]
    have := site_mono hG hJ.vis hy p1 p2 p3
    split_ifs <;> omega
  obtain ⟨⟨m1, m2⟩, m3, m4, m5⟩ := seek_spec (t := q) (κ := pr) L (lo := J.ask.lo) (hi := J.ask.hi + 1) (by omega) (by omega)
    (fun p p1 p2 => by simpa [hq] using (st p (P1.trans p1) (by omega)).2) fun p p' p1 p2 p3 => qm p p' (P1.trans p1) p2 (by omega)
  set μ := (seek q L J.ask.lo (J.ask.hi + 1)).val with hμ
  have up : ∀ p p', J.ask.lo ≤ p → p ≤ p' → p' < μ → G.R J.ask.c J.ask.i J.ask.s0 J.ask.s1 p - G.W J.ask.c J.k p ≤ G.R J.ask.c J.ask.i J.ask.s0 J.ask.s1 p' - G.W J.ask.c J.k p' := fun p p' p1 p2 p3 =>
    rise_part hG hJ.vis hJ.req hJ.name hJ.sites.1 hJ.sites.2.1 hJ.sites.2.2 hy (P1.trans p1) p2 (by omega) (by rw [← qv, m3 p' (p1.trans p2) p3]; simp)
  have dn : ∀ p p', μ ≤ p → p ≤ p' → p' ≤ J.ask.hi → G.R J.ask.c J.ask.i J.ask.s0 J.ask.s1 p' - G.W J.ask.c J.k p' ≤ G.R J.ask.c J.ask.i J.ask.s0 J.ask.s1 p - G.W J.ask.c J.k p := fun p p' p1 p2 p3 =>
    fall_part hG hJ.vis hJ.req hJ.name hJ.sites.1 hJ.sites.2.1 hJ.sites.2.2 hy (by omega) p2 (by omega) (by rw [← qv]; exact m4 p p1 (by omega))
  obtain ⟨c1, c2, c3, c4⟩ := cutAt_spec (μ := μ) rs J.ask.lo hr
  have pc : Pieces G J J.ask.lo (cutAt μ rs).val := ⟨c1, fun r hr => by
    obtain ⟨d1, d2, d3 | d3⟩ := c2 r hr
    · exact Or.inl fun i j i1 i2 i3 => up i j (d1.trans i1) i2 (by omega)
    · exact Or.inr fun i j i1 i2 i3 => dn i j (d3.trans i1) i2 (i3.trans d2)⟩
  obtain ⟨e1, -, e3⟩ := topEnd_spec hE hJ _ _ le_rfl pc
  obtain ⟨m, f1, f2, f3⟩ := e1 P2
  have val : (trial E L J rs).val = { J with cuts := (cutAt μ rs).val, m := m, lam := 1 } := by
    have : (trial E L J rs).val = { J with cuts := (cutAt μ rs).val, m := (topEnd E J (cutAt μ rs).val).val.getD 0, lam := 1 } := rfl
    rw [this, f1]; rfl
  have cost : (trial E L J rs).cost = (seek q L J.ask.lo (J.ask.hi + 1)).cost + ((cutAt μ rs).cost + (topEnd E J (cutAt μ rs).val).cost) := rfl
  dsimp only
  rw [val, cost]
  refine ⟨⟨hJ, pc, f2, f3, μ, m1, m2, fun p p1 p2 => ?_, fun p p1 p2 => ?_⟩, rfl, rfl, c3, ?_⟩
  · have := up p (p + 1) p1 (by omega) p2
    show Theta G J p - Theta G J (p + 1) ≤ ((Known G J (p + 1) - Known G J p).natAbs : ℤ)
    unfold Theta Known; omega
  · have := dn p (p + 1) p1 (by omega) (by exact p2)
    show Theta G J (p + 1) - Theta G J p ≤ ((Known G J (p + 1) - Known G J p).natAbs : ℤ)
    unfold Theta Known; omega
  · have : (cutAt μ rs).val.length * (4 * pr + 1) ≤ 2 * rs.length * (4 * pr + 1) := Nat.mul_le_mul_right _ c3
    have e : rs.length * (8 * pr + 3) = 2 * rs.length * (4 * pr + 1) + rs.length := by ring
    rw [c4, e]; omega

end RangeLIS.Curve.High
