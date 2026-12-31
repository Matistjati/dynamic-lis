import RangeLIS.Curve.HTrial

/-!
# Letter H, proofs 5: one trial (2): the clipped change `ξ`, its variation, the offer, the test

**Paper:** `thm:ordered-maxima`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.High

open RangeLIS.Steps
open RangeLIS.BelowHalf.Meet (Rising Mat Top Wins)
open RangeLIS.BelowHalf.Store (Splits)

variable {ι σ : Type} {G : Group ι} {E : Reads ι σ} {I : ι → σ → (ℤ → ℤ) → Prop} {F : ℕ} {pr t L : ℕ}

/-- `m - λ` -/
def Trial.base (T : Trial ι σ) : ℤ := T.m - T.lam

/-- `ξ(p) = max(θ(p), m - λ)` on `P` -/
def Xi (G : Group ι) (T : Trial ι σ) (p : ℤ) : ℤ := max (Theta G T.toJob p) T.base

theorem TrialOk.lam {T : Trial ι σ} (h : TrialOk G I T) (l : ℕ) : TrialOk G I { T with lam := l } := ⟨h.job, h.cuts, h.hit, h.le, h.one⟩

/-- What is added in `lift` from `u` on, all jumps: into the piece, inside, and out of `P`. -/
def Moves (f : ℤ → ℤ) (base cur u hi : ℤ) : ℕ := if u ≤ hi then (f u - cur).natAbs + vary f u hi + (base - f hi).natAbs else (base - cur).natAbs

/-- The price of one unit. -/
def unitK (L pr : ℕ) : ℕ := L * (2 * pr + 2) + pr + 2

theorem lift_spec {T : Trial ι σ} (hE : E.Good G I F pr) (hT : TrialOk G I T) (hL : (G.box T.ask.c).p1 - (G.box T.ask.c).p0 + 2 ≤ 2 ^ L) : ∀ (l : List Piece) (u cur : ℤ) {s : σ} {w : ℤ → ℤ}, T.ask.lo ≤ u → u ≤ T.ask.hi + 1 →
    Pieces G T.toJob u l → I T.ask.c s w →
    ∃ w', I T.ask.c (lift E G.box L T l cur s).val w' ∧ (∀ q, q ≤ (G.box T.ask.c).p1 → w' q = w q + if q < u then 0 else if q ≤ T.ask.hi then Xi G T q - cur else T.base - cur) ∧
      (lift E G.box L T l cur s).cost ≤ l.length * (4 * pr + 3) + Moves (Xi G T) T.base cur u T.ask.hi * unitK L pr + 2
  | [], u, cur, s, w, h1, h2, h, hs => by
    have hu : u = T.ask.hi + 1 := by have : T.ask.hi < u := h.1; omega
    obtain ⟨w', a1, a2, a3⟩ := jump_spec (hE.old _ hT.job.vis) hs (T.ask.hi + 1) (T.m - T.lam - cur)
    have e : (lift E G.box L T [] cur s) = (do tick; jump E G.box T.ask.c (T.ask.hi + 1) (T.m - T.lam - cur) s) := rfl
    rw [e]
    refine ⟨w', a1, fun q hq => ?_, ?_⟩
    · rw [a2 q hq, hu]
      split_ifs <;> first | rfl | omega
    · simp only [val_bind, cost_bind, cost_tick, List.length_nil, Moves, if_neg (by omega : ¬u ≤ T.ask.hi), Trial.base]
      have : (T.m - T.lam - cur).natAbs * (pr + 1) ≤ (T.m - T.lam - cur).natAbs * unitK L pr := Nat.mul_le_mul_left _ (by unfold unitK; omega)
      omega
  | (u', v, y) :: l, u, cur, s, w, h1, h2, h, hs => by
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h.cons
    dsimp only at b1 b2 b3 b4 b5 b6
    subst b1
    have hO := hE.old _ hT.job.vis
    have P3 := hT.job.pivots.2.2
    have P1 := hT.job.pivots.1
    have cl : ∀ p, u' ≤ p → p ≤ v → (clip E T y p).val = Xi G T p ∧ (clip E T y p).cost ≤ 2 * pr := fun p p1 p2 => by
      obtain ⟨c1, c2⟩ := theta_spec hE hT.job y (h1.trans p1) (p2.trans b3)
      unfold clip
      simp only [val_bind, cost_bind, val_pure, cost_pure, c1]
      exact ⟨by rw [← b4 p p1 p2]; rfl, by omega⟩
    have mono : Mono (Xi G T) u' v := b5.imp (fun m i j i1 i2 i3 => max_le_max_right _ (m i j i1 i2 i3)) fun m i j i1 i2 i3 => max_le_max_right _ (m i j i1 i2 i3)
    obtain ⟨w1, d1, d2, d3⟩ := jump_spec hO hs u' (Xi G T u' - cur)
    obtain ⟨w2, e1, e2, e3⟩ := slide_spec hO (r := clip E T y) L b2 (by omega) mono cl d1
    obtain ⟨w3, f1, f2, f3⟩ := lift_spec hE hT hL l (v + 1) (Xi G T v) (h1.trans (by omega)) (by omega) b6 e1
    have ca := cl u' le_rfl b2
    have cz := cl v b2 le_rfl
    have e : lift E G.box L T ((u', v, y) :: l) cur s = (do
      tick
      let a ← clip E T y u'
      let z ← clip E T y v
      let s ← jump E G.box T.ask.c u' (a - cur) s
      let s ← slide E G.box T.ask.c (clip E T y) (L + 1) u' v a z s
      lift E G.box L T l z s) := rfl
    rw [e]
    simp only [val_bind, cost_bind, cost_tick, ca.1, cz.1]
    refine ⟨w3, f1, fun q hq => ?_, ?_⟩
    · rw [f2 q hq, e2 q hq, d2 q hq]
      split_ifs <;> try omega
    · have mv : Moves (Xi G T) T.base cur u' T.ask.hi = (Xi G T u' - cur).natAbs + (Xi G T v - Xi G T u').natAbs + (Moves (Xi G T) T.base (Xi G T v) (v + 1) T.ask.hi) + (vary (Xi G T) u' v - (Xi G T v - Xi G T u').natAbs) := by
        have k0 := abs_le_vary (f := Xi G T) (lo := u') (hi := v) le_rfl b2 le_rfl
        unfold Moves
        rw [if_pos (b2.trans b3)]
        split_ifs with k
        · rw [vary_split (b2.trans (by omega : v ≤ v + 1)) k, vary_succ b2]; omega
        · have : v = T.ask.hi := by omega
          subst this; omega
      have g1 : (Xi G T u' - cur).natAbs * (pr + 1) ≤ (Xi G T u' - cur).natAbs * unitK L pr := Nat.mul_le_mul_left _ (by unfold unitK; omega)
      have g2 : (Xi G T v - Xi G T u').natAbs * (L * (2 * pr + 2) + pr + 2) = (Xi G T v - Xi G T u').natAbs * unitK L pr := rfl
      have g3 : ((Xi G T u' - cur).natAbs + (Xi G T v - Xi G T u').natAbs + (Moves (Xi G T) T.base (Xi G T v) (v + 1) T.ask.hi)) * unitK L pr ≤ Moves (Xi G T) T.base cur u' T.ask.hi * unitK L pr := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.add_mul] at g3
      rw [g2] at e3
      have : (l.length + 1) * (4 * pr + 3) = l.length * (4 * pr + 3) + (4 * pr + 3) := by ring
      rw [List.length_cons, this]
      have := ca.2; have := cz.2
      omega

/-- "The variation of `ξ` is `O(λ + var(C*_i - R_i + E_i))`": all jumps together. -/
theorem moves_le {T : Trial ι σ} (hT : TrialOk G I T) : Moves (Xi G T) T.base T.base T.ask.lo T.ask.hi ≤ 5 * T.lam + 4 * vary (Known G T.toJob) T.ask.lo T.ask.hi := by
  obtain ⟨P1, P2, P3⟩ := hT.job.pivots
  obtain ⟨μ, m1, m2, m3, m4⟩ := hT.one
  have box : ∀ p, T.ask.lo ≤ p → p ≤ T.ask.hi → T.base ≤ Xi G T p ∧ Xi G T p ≤ T.base + T.lam := fun p p1 p2 => by
    have := hT.le p p1 p2
    unfold Xi Trial.base; omega
  have b0 := box _ le_rfl P2
  have b1 := box _ P2 le_rfl
  have up : ∀ n, T.ask.lo ≤ n → n + 1 ≤ μ → n ≤ T.ask.hi → (vary (Xi G T) T.ask.lo n : ℤ) ≤ T.lam + 2 * vary (Known G T.toJob) T.ask.lo n := fun n n1 n2 n3 => by
    have := vary_up (f := Xi G T) (y := Known G T.toJob) n1 fun p p1 p2 => by
      have := m3 p p1 (by omega)
      unfold Xi; omega
    have := box n n1 n3
    omega
  have dn : ∀ n, μ ≤ n → T.ask.lo ≤ n → n ≤ T.ask.hi → (vary (Xi G T) n T.ask.hi : ℤ) ≤ T.lam + 2 * vary (Known G T.toJob) n T.ask.hi := fun n n1 n2 n3 => by
    have := vary_down (f := Xi G T) (y := Known G T.toJob) n3 fun p p1 p2 => by
      have := m4 p (by omega) p2
      unfold Xi; omega
    have := box n n2 n3
    omega
  have all : (vary (Xi G T) T.ask.lo T.ask.hi : ℤ) ≤ 3 * T.lam + 4 * vary (Known G T.toJob) T.ask.lo T.ask.hi := by
    by_cases k1 : μ = T.ask.lo
    · have := dn _ (by omega) le_rfl P2; omega
    · by_cases k2 : μ = T.ask.hi + 1
      · have := up _ P2 (by omega) le_rfl; omega
      · have q1 := up (μ - 1) (by omega) (by omega) (by omega)
        have q2 := dn μ le_rfl m1 (by omega)
        have q3 := box μ m1 (by omega)
        have q4 := box (μ - 1) (by omega) (by omega)
        have v1 := vary_mono (f := Known G T.toJob) (a := T.ask.lo) (b := T.ask.hi) (lo := T.ask.lo) (hi := μ - 1) le_rfl (by omega)
        have v2 := vary_mono (f := Known G T.toJob) (a := T.ask.lo) (b := T.ask.hi) (lo := μ) (hi := T.ask.hi) m1 le_rfl
        have e := vary_succ (f := Xi G T) (lo := T.ask.lo) (hi := μ - 1) (by omega)
        rw [sub_add_cancel] at e
        rw [vary_split (f := Xi G T) m1 (by omega), e]
        omega
  unfold Moves
  rw [if_pos P2]
  omega

theorem passes_spec {T : Trial ι σ} (hE : E.Good G I F pr) (hT : TrialOk G I T) (p : ℤ) : ∀ (l : List Piece) (u : ℤ), T.ask.lo ≤ u → Pieces G T.toJob u l →
    ((passes E T p l).val = true ↔ (u ≤ p ∧ p ≤ T.ask.hi) ∧ T.base ≤ Theta G T.toJob p) ∧ (passes E T p l).cost ≤ l.length + 1 + 2 * pr
  | [], u, h1, h => by
    have : T.ask.hi < u := h.1
    simp only [passes, val_bind, val_pure, cost_bind, cost_tick, cost_pure, List.length_nil]
    exact ⟨⟨fun q => by simp at q, fun q => by omega⟩, by omega⟩
  | (u', v, y) :: l, u, h1, h => by
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h.cons
    dsimp only at b1 b2 b3 b4 b5 b6
    subst b1
    unfold passes
    simp only [val_bind, cost_bind, cost_tick, val_ite, cost_ite, val_pure, cost_pure, List.length_cons]
    split_ifs with k
    · obtain ⟨c1, c2⟩ := theta_spec hE hT.job y (h1.trans k.1) (k.2.trans b3)
      refine ⟨?_, by omega⟩
      rw [c1, ← b4 p k.1 k.2, decide_eq_true_iff]
      exact ⟨fun q => ⟨⟨k.1, k.2.trans b3⟩, q⟩, fun q => q.2⟩
    · obtain ⟨c1, c2⟩ := passes_spec hE hT p l (v + 1) (by omega) b6
      rw [c1]
      exact ⟨⟨fun q => ⟨⟨by omega, q.1.2⟩, q.2⟩, fun q => ⟨⟨by omega, q.1.2⟩, q.2⟩⟩, by omega⟩

/-- `B(p) + C(p,j)`: the actual restricted score at a pivot. -/
def Real (G : Group ι) (J : Job ι σ) (p : ℤ) : ℤ := G.B J.ask.c J.ask.i J.ask.s0 J.ask.s1 p + (G.leg J.ask.c).C p (G.j J.ask.i)

/-- **One trial.**  The offer dominates every restricted score on `P`.  If the test succeeds the offer is the score at the returned pivot, the least pivot of `P` with this score.  If it fails the value used the floor: `W_k(p) + C⁰(p,j_i) + m - λ` at some pivot, in `P` or (only in the meeting case) anywhere. -/
theorem offer_spec {T : Trial ι σ} (hG : G.Ok t) (hE : E.Good G I F pr) (hT : TrialOk G I T) (hL : (G.box T.ask.c).p1 - (G.box T.ask.c).p0 + 2 ≤ 2 ^ L) :
    let o := offer E G.box L (G.j T.ask.i) T
    o.val.T = T ∧ (∀ p, T.ask.lo ≤ p → p ≤ T.ask.hi → Real G T.toJob p ≤ o.val.val) ∧
      (o.val.pass = true → (T.ask.lo ≤ o.val.p ∧ o.val.p ≤ T.ask.hi) ∧ o.val.val = Real G T.toJob o.val.p ∧ ∀ p, T.ask.lo ≤ p → p ≤ T.ask.hi → Real G T.toJob p = o.val.val → o.val.p ≤ p) ∧
      (o.val.pass = false → ∃ p, (G.box T.ask.c).p0 ≤ p ∧ p ≤ (G.box T.ask.c).p1 ∧ (T.k = T.ask.i ∨ T.ask.lo ≤ p ∧ p ≤ T.ask.hi) ∧ o.val.val = G.W T.ask.c T.k p + (G.leg T.ask.c).C0 p (G.j T.ask.i) + (T.m - T.lam)) ∧
      o.cost ≤ (T.cuts.length + 1) * (4 * pr + 4) + (5 * T.lam + 4 * vary (Known G T.toJob) T.ask.lo T.ask.hi) * unitK L pr := by
  obtain ⟨P1, P2, P3⟩ := hT.job.pivots
  obtain ⟨z1, z2, z3, z4⟩ := hG.req hT.job.vis hT.job.req
  obtain ⟨w, w1, w2, w3⟩ := hT.job.ver
  have hO := hE.old _ hT.job.vis
  obtain ⟨w', a1, a2, a3⟩ := lift_spec hE hT hL T.cuts T.ask.lo T.base le_rfl (by omega) hT.cuts w1
  set s' := (lift E G.box L T T.cuts T.base T.s).val with hs'
  obtain ⟨b1, b2, -, b4⟩ := ask_spec hO a1 (P1.trans (P2.trans P3)) z3 z4
  set r := ((E.old T.ask.c).ask s' (G.j T.ask.i)).val with hr
  obtain ⟨c1, c2⟩ := passes_spec hE hT r.2.1 T.cuts T.ask.lo le_rfl hT.cuts
  have eq : (offer E G.box L (G.j T.ask.i) T).val = ⟨T, r.1 + T.off + (T.m - T.lam), r.2.1, (passes E T r.2.1 T.cuts).val⟩ := rfl
  have cost : (offer E G.box L (G.j T.ask.i) T).cost = (lift E G.box L T T.cuts T.base T.s).cost + (((E.old T.ask.c).ask s' (G.j T.ask.i)).cost + (passes E T r.2.1 T.cuts).cost) := rfl
  -- the adjusted weights, inside and outside
  have inn : ∀ p, T.ask.lo ≤ p → p ≤ T.ask.hi → w' p + T.off + T.base = G.W T.ask.c T.k p + Xi G T p := fun p p1 p2 => by
    rw [a2 p (p2.trans P3), if_neg (by omega), if_pos p2, ← w2 p p1 p2]; ring
  have out : ∀ p, p ≤ (G.box T.ask.c).p1 → (p < T.ask.lo ∨ T.ask.hi < p) → w' p = w p := fun p p1 p2 => by
    rw [a2 p p1]; split_ifs <;> omega
  have re : ∀ p, Real G T.toJob p = G.W T.ask.c T.k p + Theta G T.toJob p + (G.leg T.ask.c).C0 p (G.j T.ask.i) := fun p => by
    unfold Real Theta Group.Y; ring
  have top := b2.1.eq
  rw [← b1] at top
  have dom : ∀ p, T.ask.lo ≤ p → p ≤ T.ask.hi → Real G T.toJob p ≤ w' p + (G.leg T.ask.c).C0 p (G.j T.ask.i) + T.off + T.base := fun p p1 p2 => by
    have := inn p p1 p2
    have : Theta G T.toJob p ≤ Xi G T p := le_max_left _ _
    rw [re]; omega
  dsimp only
  rw [eq, cost]
  refine ⟨rfl, fun p p1 p2 => ?_, fun ok => ?_, fun bad => ?_, ?_⟩
  · have := dom p p1 p2
    have := b2.1.2 p (P1.trans p1) (p2.trans P3)
    dsimp only at *; unfold Trial.base at *; omega
  · obtain ⟨d1, d2⟩ := c1.1 ok
    have e := inn _ d1.1 d1.2
    have x : Xi G T r.2.1 = Theta G T.toJob r.2.1 := max_eq_left d2
    have v : r.1 + T.off + (T.m - T.lam) = Real G T.toJob r.2.1 := by
      rw [re]; unfold Trial.base at *; omega
    refine ⟨d1, v, fun p p1 p2 h => ?_⟩
    dsimp only at h ⊢
    refine b2.2 p (best_iff.2 ⟨⟨P1.trans p1, p2.trans P3⟩, le_antisymm (le_mx (f := fun p => w' p + (G.leg T.ask.c).C0 p (G.j T.ask.i)) (P1.trans p1) (p2.trans P3)) ?_⟩)
    have := dom p p1 p2
    rw [← b1]; unfold Trial.base at *; omega
  · have nb := mt c1.2 (by rw [show (passes E T r.2.1 T.cuts).val = false from bad]; simp)
    dsimp only
    by_cases d : T.ask.lo ≤ r.2.1 ∧ r.2.1 ≤ T.ask.hi
    · refine ⟨r.2.1, b2.1.1.1, b2.1.1.2, Or.inr d, ?_⟩
      have e := inn _ d.1 d.2
      have x : Xi G T r.2.1 = T.base := max_eq_right (by by_contra k; exact nb ⟨d, (not_le.1 k).le⟩)
      unfold Trial.base at *; omega
    · have o := out _ b2.1.1.2 (by omega)
      rcases w3 with ⟨k, w3⟩ | ex
      · exact ⟨r.2.1, b2.1.1.1, b2.1.1.2, Or.inl k, by have := w3 _ b2.1.1.1 b2.1.1.2; omega⟩
      · exfalso
        obtain ⟨p', q1, q2, q3⟩ := ex _ le_rfl le_rfl _ b2.1.1.1 b2.1.1.2 (by omega)
        have := b2.1.2 p' (P1.trans q1) (q2.trans P3)
        have := inn p' q1 q2
        have := w2 p' q1 q2
        have : T.base ≤ Xi G T p' := le_max_right _ _
        dsimp only at *; omega
  · have := Nat.mul_le_mul_right (unitK L pr) (moves_le hT)
    rw [Nat.add_mul]
    have e : T.cuts.length * (4 * pr + 4) = T.cuts.length * (4 * pr + 3) + T.cuts.length := by ring
    rw [e]; omega

end RangeLIS.Curve.High
