import RangeLIS.PaperText.EAnswersFind

/-!
# `E*.lean`, part 36: during an epoch every answer is right, if all high rectangles are good while they are in use
-/

namespace RangeLIS.PaperText.Below
open Finset

namespace Whole

/-! ### Numbers -/

namespace Par
variable {g : Par}

/-- "which gives `E ≤ H` and `R⁴ ≤ S`", and what else is used: `1 ≤ S`, `R³ ≤ S`, `E ≤ S²`, `2G ≤ S`, `n ≤ R³H`. -/
theorem Ok.nums (h : g.Ok) : 1 ≤ g.S ∧ g.R ^ 3 ≤ g.S ∧ 1 ≤ g.E ∧ g.E ≤ g.H ∧ g.E ≤ g.S ^ 2 ∧ (1 ≤ g.G ∧ 2 * g.G ≤ g.S) ∧ 1 ≤ g.H ∧ g.n ≤ g.R ^ 3 * g.H := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have r3 : 1 ≤ g.R ^ 3 := Nat.one_le_pow _ _ (by omega)
  have g1 : 1 ≤ g.G := r3.trans h2
  have s1 : g.G ≤ g.S := Nat.le_mul_of_pos_left _ (by omega)
  have r2 : g.R ^ 2 ≤ g.G := (Nat.pow_le_pow_right (by omega) (by norm_num)).trans h2
  have rs : g.R ≤ g.S := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨g1.trans s1, h2.trans s1, Nat.mul_pos (by omega) (by omega), ?_, ?_, ⟨g1, Nat.mul_le_mul_right _ h1⟩, Nat.one_le_pow _ _ g1, ?_⟩
  · calc g.R * (g.R * g.G) = g.R ^ 2 * g.G := by ring
      _ ≤ g.G * g.G := Nat.mul_le_mul_right _ r2
      _ = g.G ^ 2 := by ring
  · calc g.R * g.S ≤ g.S * g.S := Nat.mul_le_mul_right _ rs
      _ = g.S ^ 2 := by ring
  · calc g.n ≤ g.R * (g.R * g.G) ^ 2 := h3
      _ = g.R ^ 3 * g.G ^ 2 := by ring
end Par

/-! ### The routes of a layer -/

theorem srcs_spec {L : Finset Pt} (h : Listed L) : Sources _ (srcs L) ∧ (Function.Injective fun i => (srcs L i).1) ∧ (∀ i, srcs L i ∈ L) ∧ ∀ p ∈ L, ∃ i, srcs L i = p := by
  unfold srcs; rw [dite_eq_left h]; exact h.choose_spec

/-- the conditions of lem:route for the route of a layer -/
theorem layerRoute_ok {g : Par} (hg : g.Ok) {xm xp : ℤ} {L : Finset Pt} (h : Listed L) (few : L.card ≤ g.S) (hx : xm ≤ xp)
    (box : ∀ p ∈ L, (0 ≤ p.1 ∧ p.1 ≤ g.X) ∧ xm ≤ p.2 ∧ p.2 ≤ xp) : (layerRoute g xm xp L).Ok := by
  obtain ⟨h1, h2, h3, h4⟩ := srcs_spec h
  refine ⟨hg.nums.1, few, hx, h1, fun i => (box _ (h3 i)).2, fun i => ?_⟩
  refine divide_path hg.nums.1 (Int.natCast_nonneg _) (fun t ht => ?_) (mem_image_of_mem _ (mem_univ i))
  obtain ⟨j, -, rfl⟩ := mem_image.1 ht
  exact (box _ (h3 j)).1

/-- a right route gives the right profiles -/
theorem profAt_right {g : Par} {xm xp : ℤ} {L : Finset Pt} (h : Listed L) {st : RouteSt L.card} (hr : (layerRoute g xm xp L).Right st) {p : Pt} (hp : p ∈ L) {s : ℤ}
    (h1 : p.2 ≤ s) (h2 : s ≤ xp) : profAt st p s = ch st.P p (g.X, s) := by
  have ex := (srcs_spec h).2.2.2 p hp
  unfold profAt
  rw [dite_eq_left ex]
  have e := ex.choose_spec
  have := (hr ex.choose).2 s (by change (srcs L ex.choose).2 ≤ s; rw [e]; exact h1) h2
  rw [this]
  change ((ch st.P (srcs L ex.choose) (g.X, s) : ℕ) : ℤ) = _
  rw [e]

/-! ### The state of an epoch -/

section
variable {g : Par} {Q : ℕ} {χ : Fin Q → ℕ} {P₀ : Finset Pt}

noncomputable def Epoch.run (st : Epoch g χ P₀) (es : List Ev) : Epoch g χ P₀ := es.foldl Epoch.step st

/-- Each structure of an epoch does its own work: after the events `es` it is in the state that its own procedure reaches. -/
theorem Epoch.run_parts : ∀ (es : List Ev) (st : Epoch g χ P₀), (st.run es).P = runEv st.P es ∧ (st.run es).age = st.age + es.length ∧
    (∀ α β, (st.run es).leaf α β = (st.leaf α β).run g α β es) ∧ (∀ α β, (st.run es).low α β = (lowData g P₀ α β).run χ (st.low α β) es) ∧
    (∀ η q, (st.run es).fwd η q = (routeO g χ P₀ η q).run χ (st.fwd η q) es) ∧ ∀ η q, (st.run es).bwd η q = (routeT g χ P₀ η q).run χ (st.bwd η q) (es.map (Ev.turn g.X g.n))
  | [], st => ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  | e :: es, st => by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := Epoch.run_parts es (st.step e)
    refine ⟨h1, ?_, h3, h4, h5, h6⟩
    rw [List.length_cons, show st.run (e :: es) = (st.step e).run es from rfl, h2]
    change st.age + 1 + es.length = _; omega
end

/-! ### One answer -/

section
variable {g : Par} {Q : ℕ} {χ : Fin Q → ℕ} {P : Finset Pt} {es p q r : List Ev}

theorem mem_layO {P₀ : Finset Pt} {η : Term} {i : Fin Q} {c : Pt} (h : c ∈ layO g χ P₀ η i) : c ∈ P₀ ∧ (0 < c.1 ∧ c.1 ≤ g.X) ∧ η.x₁ P₀ 0 g.X g.H < c.2 ∧ c.2 ≤ η.z₂ P₀ 0 g.X g.H := by
  have := mem_btw.1 (mem_layerAt h).1
  exact ⟨this.1, ⟨this.2.1.1, this.2.2.1⟩, this.2.1.2, this.2.2.2⟩

/-- **A query in a high rectangle is right**: both routes of each layer are right, and the best offer is the answer. -/
theorem high_right (hg : g.Ok) (hP : OneEach P) (hr : OkRun P es) (hG : GoodHist χ g.X g.n P es) (hG' : GoodHist χ g.X g.n (turn g.X g.n P) (es.map (Ev.turn g.X g.n)))
    (he : es = p ++ q ++ r) (hq : q.length ≤ g.E) (few : (runEv P p).card ≤ g.n) {η : Term} (hη : η ∈ terms (runEv P p) 0 g.X (g.S ^ 2) g.H 0 g.n) (hh : η.isHigh)
    {x z : ℤ} (hm : η.Mem (runEv P p) 0 g.X g.H x z) {st : Epoch g χ (runEv P p)} (hst : st = (Epoch.start g χ (runEv P p)).run q) :
    best (layO g χ (runEv P p) η) (fun i c => (profAt (st.bwd η i) (turnV g.X g.n c) (g.n - x)).toNat) (fun i c => (profAt (st.fwd η i) c z).toNat) x z = tr (runEv P (p ++ q)) 0 g.X x z := by
  obtain ⟨s1, s3, -, s4, -, -, h1, h8⟩ := hg.nums
  obtain ⟨-, -, -, -, f1, f2⟩ := Epoch.run_parts q (Epoch.start g χ (runEv P p))
  rw [he] at hr
  have run' := (okRun_append.1 hr).1
  obtain ⟨r1, r2⟩ := okRun_append.1 run'
  have one := r1.one hP
  set P₀ := runEv P p
  obtain ⟨l1, -, l3⟩ := high_loss one.slotInj (Int.natCast_nonneg _) h1 hη hh hm
  have rng := termsAux_range _ _ _ _ hη
  have b1 := rng.1 _ (lo_mem ⟨x, hm.1⟩)
  have b2 := rng.2 _ (hi_mem ⟨z, hm.2.1⟩)
  have b3 : η.x₁ P₀ 0 g.X g.H ≤ x := lo_le hm.1
  have b4 : z ≤ η.z₂ P₀ 0 g.X g.H := le_hi hm.2.1
  change 0 ≤ η.x₁ P₀ 0 g.X g.H ∧ _ at b1
  change _ ∧ η.z₂ P₀ 0 g.X g.H ≤ g.n at b2
  have life : inBox 0 g.X 0 g.n q ≤ g.H := (List.length_filter_le _ _).trans (hq.trans s4)
  have good := hG p q r he 0 g.X 0 g.n (g.S ^ 2) g.H le_rfl (Int.natCast_nonneg _) le_rfl le_rfl (Int.natCast_nonneg _) le_rfl h1 life η hη
  refine best_eq (f' := fun c => ch (runEv P (p ++ q)) (0, x) c) (g' := fun c => ch (runEv P (p ++ q)) c (g.X, z)) (eq_high_query (run'.one hP) hη hh good hm) fun i c hc c1 c2 => ?_
  have small : (layO g χ P₀ η i).card ≤ g.S := (pivots_le h1 l1 few h8 _).2.trans s3
  obtain ⟨m1, m2, m3, m4⟩ := mem_layO hc
  constructor
  · -- the first leg, in the turned grid
    have lis : Listed (layT g χ P₀ η i) := by
      obtain ⟨v, v1, v2, v3, v4⟩ := layer_sources_turned (a := 0) (b := g.X) (x₁ := η.x₁ P₀ 0 g.X g.H) (z₂ := η.z₂ P₀ 0 g.X g.H) one g.X g.n (1 + χ i % tr P₀ 0 g.X (η.x₁ P₀ 0 g.X g.H) (η.z₂ P₀ 0 g.X g.H))
      refine ⟨v, v1, v2, fun j => ?_, fun c' hc' => ?_⟩
      · obtain ⟨c', k1, k2⟩ := v3 j; rw [k2]; exact mem_image_of_mem _ k1
      · obtain ⟨c'', k1, rfl⟩ := mem_image.1 hc'; exact v4 c'' k1
    have ok : (routeT g χ P₀ η i).Ok := by
      refine layerRoute_ok hg lis (card_image_le.trans small) (by omega) fun c' hc' => ?_
      obtain ⟨c'', k1, rfl⟩ := mem_image.1 hc'
      have := mem_layO k1
      simp only [turnV]; omega
    have grid : (routeT g χ P₀ η i).InGrid g.X g.n := by
      refine ⟨rfl, ?_, ?_, fun j => ?_⟩
      · change 0 ≤ (g.n : ℤ) - _; omega
      · change (g.n : ℤ) - _ ≤ _; omega
      · obtain ⟨c'', k1, k2⟩ := mem_image.1 ((srcs_spec lis).2.2.1 j)
        change 0 ≤ (srcs _ j).1
        rw [← k2]; have := mem_layO k1; simp only [turnV]; omega
    have right := lem_route ok (turn_one one) (turn_okRun r2) (χ := χ) (by
      rw [turn_run]
      refine RouteData.allGood_of_hist ok grid (goodHist_take (s := r.map (Ev.turn g.X g.n)) (by rw [← List.map_append, ← he]; exact hG')) _ (p.map (Ev.turn g.X g.n)) _
        (by rw [List.map_append]) (RouteData.start_birth ok _) rfl)
    have e := profAt_right lis right.2.1 (mem_image_of_mem _ hc : turnV g.X g.n c ∈ layT g χ P₀ η i) (s := g.n - x) (by simp only [turnV]; omega) (by omega)
    rw [hst, f2]
    change (profAt ((routeT g χ P₀ η i).run χ ((routeT g χ P₀ η i).start (turn g.X g.n P₀)) (q.map (Ev.turn g.X g.n))) _ _).toNat = _
    rw [e, right.1, ← turn_run, first_leg_turned, ← runEv_append, Int.toNat_natCast]
  · -- the second leg
    have lis : Listed (layO g χ P₀ η i) := layer_sources one _
    have ok : (routeO g χ P₀ η i).Ok := by
      refine layerRoute_ok hg lis small l3.le fun c' hc' => ?_
      have := mem_layO hc'; omega
    have grid : (routeO g χ P₀ η i).InGrid g.X g.n := by
      refine ⟨rfl, b1.1, b2.2, fun j => ?_⟩
      have := mem_layO ((srcs_spec lis).2.2.1 j)
      change 0 ≤ (srcs _ j).1; omega
    have right := lem_route ok one r2 (χ := χ) (RouteData.allGood_of_hist ok grid (goodHist_take (s := r) (by rw [← he]; exact hG)) q p _ rfl (RouteData.start_birth ok p) rfl)
    have e := profAt_right lis right.2.1 hc c2 b4
    rw [hst, f1]
    change (profAt ((routeO g χ P₀ η i).run χ ((routeO g χ P₀ η i).start P₀) q) _ _).toNat = _
    rw [e, right.1, ← runEv_append, Int.toNat_natCast]

/-- **Every query in an epoch is right**, for any pair `0 ≤ x ≤ z ≤ n`: `p` are the events before the start of the epoch, `q` those since then. -/
theorem read_right (hg : g.Ok) (hP : OneEach P) (hr : OkRun P es) (hG : GoodHist χ g.X g.n P es) (hG' : GoodHist χ g.X g.n (turn g.X g.n P) (es.map (Ev.turn g.X g.n)))
    (he : es = p ++ q ++ r) (hq : q.length ≤ g.E) (few : (runEv P p).card ≤ g.n) {x z : ℤ} (h1 : 0 ≤ x) (h2 : x ≤ z) (h3 : z ≤ g.n) :
    ((Epoch.start g χ (runEv P p)).run q).read x z = tr (runEv P (p ++ q)) 0 g.X x z := by
  obtain ⟨s1, s3, -, s4, s5, s6, H1, h8⟩ := hg.nums
  obtain ⟨-, -, f3, f4, -, -⟩ := Epoch.run_parts q (Epoch.start g χ (runEv P p))
  obtain ⟨m1, m2⟩ := find_spec (P₀ := runEv P p) (a := 0) (b := g.X) (Pm := g.S ^ 2) (V := g.H) (x := x) (z := z) g.n 0 g.n (by omega) h1 h2 h3
  have m1' : find (runEv P p) 0 g.X (g.S ^ 2) g.H g.n 0 g.n x z ∈ terms (runEv P p) 0 g.X (g.S ^ 2) g.H 0 g.n := by
    unfold terms; rw [show ((g.n : ℤ) - 0).toNat = g.n by omega]; exact m1
  unfold Epoch.read
  generalize find (runEv P p) 0 g.X (g.S ^ 2) g.H g.n 0 g.n x z = η at m1' m2
  have rng := termsAux_range _ _ _ _ m1'
  cases η with
  | leaf α β =>
    simp only
    simp only [Term.Mem, Term.rows, Term.ends, mem_Icc] at m2 rng
    rw [f3]
    refine LeafSt.read_right hP hr hG he s1 (rng.1 α ⟨le_rfl, by omega⟩).1 (rng.2 β ⟨by omega, le_rfl⟩).2 ?_ (hq.trans s5) m2.1.1 h2 m2.2.1.2
    exact leaf_points _ _ _ le_rfl m1'
  | low α β =>
    simp only
    rw [f4]
    obtain ⟨k1, k2, k3, k4, k5, k6⟩ := low_shape H1 (Int.natCast_nonneg g.n) m1'
    have X0 : 0 < g.X := by have := hg.pos; have := hg.slots; omega
    have path : PathOk g.S g.X 0 (divide g.R g.S g.X {0} 0) := divide_path s1 (Int.natCast_nonneg _) (fun t ht => by rw [mem_singleton] at ht; omega) (by simp)
    have ok : (lowData g (runEv P p) α β).Ok := ⟨s6, k2, k3, by change (0 : ℤ) < g.X; omega, path, path⟩
    have x1 := (k5 x).1 m2.1
    have z1 := (k6 z).1 m2.2.1
    rw [he] at hr
    obtain ⟨r1, r2⟩ := okRun_append.1 (okRun_append.1 hr).1
    have good := low_good ok rfl rfl k1 k4 (goodHist_take (s := r) (by rw [← he]; exact hG))
      (goodHist_take (s := r.map (Ev.turn g.X g.n)) (by rw [← List.map_append, ← he]; exact hG')) (p := p) (s := q) rfl
    have := (lem_replay ok (r1.one hP) r2 good x1.1 x1.2 z1.1 z1.2).1
    change (((lowData g (runEv P p) α β).query χ ((lowData g (runEv P p) α β).run χ ((lowData g (runEv P p) α β).start χ (runEv P p)) q) x z).1.unbotD 0).toNat = _
    rw [this, ← runEv_append]
    rfl
  | high α β i j => exact high_right hg hP hr hG hG' he hq few m1' rfl m2 rfl
end

end Whole
end RangeLIS.PaperText.Below
