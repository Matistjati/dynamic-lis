import RangeLIS.Curve.PStep

/-!
# P3 is right: `lineT`, answers and price

**Paper:** `lem:frozen`, `lem:group-line`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Pass

open Steps
open RangeLIS.BelowHalf.Store (Splits)
open RangeLIS.Curve.High (mx First)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (Cheap)

variable {ν : Type} {R : Row} {Note : ℤ → ℤ → ν → Prop} {k κ φ D c PG : ℕ} {Q : Desk ν}

/-- The request of P2 at the exit `j` of a line. -/
def Ask.probe (q : Ask) (j : ℤ) : Probe := ⟨q.i, j, q.x₀, q.x₁, q.runs⟩

theorem Row.Wants.feas {q : Ask} (h : R.Wants k q) {j : ℤ} (h1 : q.j₀ ≤ j) (h2 : j ≤ q.j₁) : (R.shape k).Feas q.i j := feas_iff.2 ⟨h.name, h.exits.1.trans h1, h2.trans h.exits.2.2⟩

theorem lead_points (hR : R.Good D) (hk : k < R.g) (hQ : Q.Good R Note k κ φ D c PG) {L : List Ask} (ord : L.Pairwise Ask.Before) (hL : ∀ q ∈ L, R.Wants k q) (f : Ask → ℤ) (hf : ∀ q : Ask, q.j₀ ≤ q.j₁ → q.j₀ ≤ f q ∧ f q ≤ q.j₁) :
    let r := Q.points (L.map fun q => q.probe (f q))
    List.Forall₂ (fun (q : Ask) a => R.At k true q.i (f q) a.pair) L r.val ∧ r.cost ≤ κ * (L.length + (L.map fun q => R.weight k q.i q.x₀ q.x₁ q.runs).sum + D + c + 1) + PG := by
  obtain ⟨h1, h2⟩ := hQ.points (L.map fun q => q.probe (f q)) (by
      refine List.pairwise_map.2 (ord.imp_of_mem fun {x y} hx hy h => ?_)
      have a := hf x (hL x hx).exits.2.1
      have b := hf y (hL y hy).exits.2.1
      exact ⟨h.1, a.2.trans (h.2.2.trans b.1), h.2.1⟩) (fun p hp => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      have w := hL q hq
      have a := hf q w.exits.2.1
      exact ⟨w.feas a.1 a.2, w.sites, fun x hx => w.holds _ x a.1 a.2 hx, w.runs⟩)
  refine ⟨(forall₂_mem (List.forall₂_map_left_iff.1 h1)).imp fun q a h => ?_, h2.trans (le_of_eq ?_)⟩
  · have w := hL q h.1
    have b := hf q w.exits.2.1
    exact hit_true hR hk (w.feas b.1 b.2) ⟨h.2.1, h.2.2.1⟩
  · rw [List.length_map, List.map_map]; rfl

theorem lead_frozen (hQ : Q.Good R Note k κ φ D c PG) {L : List Ask} (ord : L.Pairwise Ask.Before) (hL : ∀ q ∈ L, R.Wants k q) (f : Ask → ℤ) (hf : ∀ q : Ask, q.j₀ ≤ q.j₁ → q.j₀ ≤ f q ∧ f q ≤ q.j₁) :
    let r := Q.frozen (L.map fun q => (q.i, f q))
    List.Forall₂ (fun (q : Ask) a => R.At k false q.i (f q) a.pair) L r.val ∧ r.cost ≤ κ * (L.length + c + 1) + PG := by
  obtain ⟨h1, h2⟩ := hQ.frozen (L.map fun q => (q.i, f q)) (by
      refine List.pairwise_map.2 (ord.imp_of_mem fun {x y} hx hy h => ?_)
      have a := hf x (hL x hx).exits.2.1
      have b := hf y (hL y hy).exits.2.1
      exact ⟨h.1, a.2.trans (h.2.2.trans b.1)⟩) (fun p hp => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      have w := hL q hq
      have a := hf q w.exits.2.1
      exact w.feas a.1 a.2)
  rw [List.length_map] at h2
  exact ⟨(List.forall₂_map_left_iff.1 h1).imp fun q a e => hit_ice ⟨e.1, e.2.1⟩, h2⟩

/-- A first task. -/
structure Opened (R : Row) (k : ℕ) (q : Ask) (s : Span) : Prop where
  same : s.i = q.i ∧ s.j₀ = q.j₀ ∧ s.j₁ = q.j₁
  ok : TaskOk R k s
  more : s.more ≤ q.runs.length
  cross : s.cross ≤ 2 * q.runs.length
  wander : R.wander k s ≤ vary (R.turn k q.i) q.x₀ q.x₁

theorem spansT_spec (hR : R.Good D) (hk : k < R.g) : ∀ (L : List Ask) (V V' U U' : List (Hit ν)), (∀ q ∈ L, R.Wants k q) →
    List.Forall₂ (fun (q : Ask) a => R.At k true q.i q.j₀ a.pair) L V → List.Forall₂ (fun (q : Ask) a => R.At k true q.i q.j₁ a.pair) L V' →
    List.Forall₂ (fun (q : Ask) a => R.At k false q.i q.j₀ a.pair) L U → List.Forall₂ (fun (q : Ask) a => R.At k false q.i q.j₁ a.pair) L U' →
    List.Forall₂ (Opened R k) L (spansT L V V' U U').val ∧ (spansT L V V' U U').cost ≤ (L.map fun q => q.runs.length + 2).sum + 1
  | [], _, _, _, _, _, .nil, .nil, .nil, .nil => by simp [spansT]
  | q :: L, v :: V, v' :: V', u :: U, u' :: U', hL, .cons a1 b1, .cons a2 b2, .cons a3 b3, .cons a4 b4 => by
    obtain ⟨e1, e2⟩ := spansT_spec hR hk L V V' U U' (fun x hx => hL x (List.mem_cons_of_mem _ hx)) b1 b2 b3 b4
    have w := hL q List.mem_cons_self
    have o := hR.at_mono hk (w.feas le_rfl w.exits.2.1) (w.feas w.exits.2.1 le_rfl) le_rfl w.exits.2.1 a1 a2
    have c1 := w.holds _ _ le_rfl w.exits.2.1 a1.2
    have c2 := w.holds _ _ w.exits.2.1 le_rfl a2.2
    have fl : (meet v.site v'.site q.runs).length ≤ q.runs.length := List.length_filter_le _ _
    simp only [spansT, val_bind, val_pure, cost_bind, cost_pure, cost_tick, List.map_cons, List.sum_cons, (meetT_spec _ _ _).1, (meetT_spec _ _ _).2]
    refine ⟨.cons ⟨⟨rfl, rfl, rfl⟩, ⟨w.name, w.exits, a1, a2, a3, a4, meet_ok w.runs c1.1 o c2.2⟩, ?_, ?_, ?_⟩ e1, by omega⟩
    · unfold Span.more; dsimp only; omega
    · refine (crossN_le _ _ _).trans ?_; dsimp only; omega
    · exact vary_mono c1.1 c2.2

/-- **P3, one group: `lineT` is right.** -/
theorem lineT_spec (hR : R.Good D) (hk : k < R.g) (hQ : Q.Good R Note k κ φ D c PG) {d : ℕ} (hd : R.e - R.d < 2 ^ d) {L : List Ask} (ord : L.Pairwise Ask.Before) (hL : ∀ q ∈ L, R.Wants k q) :
    List.Forall₂ (fun q A => Runs (R.turn (k + 1) q.i) q.j₀ q.j₁ A) L (lineT Q d L).val ∧
      (lineT Q d L).cost ≤ 400 * (d + 1) ^ 2 * ((κ + 1) * (φ + 1) * (L.length + (L.map fun q => R.weight k q.i q.x₀ q.x₁ q.runs).sum + D + c + 1) + PG) := by
  have f1 : ∀ q : Ask, q.j₀ ≤ q.j₁ → q.j₀ ≤ q.j₀ ∧ q.j₀ ≤ q.j₁ := fun q h => ⟨le_rfl, h⟩
  have f2 : ∀ q : Ask, q.j₀ ≤ q.j₁ → q.j₀ ≤ q.j₁ ∧ q.j₁ ≤ q.j₁ := fun q h => ⟨h, le_rfl⟩
  obtain ⟨p1, p2⟩ := lead_points hR hk hQ ord hL Ask.j₀ f1
  obtain ⟨p3, p4⟩ := lead_points hR hk hQ ord hL Ask.j₁ f2
  obtain ⟨p5, p6⟩ := lead_frozen hQ ord hL Ask.j₀ f1
  obtain ⟨p7, p8⟩ := lead_frozen hQ ord hL Ask.j₁ f2
  obtain ⟨s1, s2⟩ := spansT_spec hR hk L _ _ _ _ hL p1 p3 p5 p7
  set P := (spansT L (Q.points (L.map fun q => q.probe q.j₀)).val (Q.points (L.map fun q => q.probe q.j₁)).val (Q.frozen (L.map fun q => (q.i, q.j₀))).val (Q.frozen (L.map fun q => (q.i, q.j₁))).val) with hP
  set H := (L.map fun q => q.runs.length).sum with hH
  set V := (L.map fun q => vary (R.turn k q.i) q.x₀ q.x₁).sum with hV
  have hW : (L.map fun q => R.weight k q.i q.x₀ q.x₁ q.runs).sum = H + V := List.sum_map_add
  set N := L.length + 2 * cap H D φ c with hN
  have I : LInv R k N H V (d + 1) P.val := by
    refine ⟨forall₂_right (fun q s h => h.ok) s1, forall₂_right (p := fun s : Span => 2 * (s.j₁ - s.j₀) + 2 ≤ 2 ^ (d + 1)) (fun q s h => ?_) s1, ?_, by rw [← s1.length_eq]; omega, forall₂_sum (fun q s h => h.more) s1, ?_, forall₂_sum (fun q s h => h.wander) s1⟩
    · have e := h.ok.exits
      have := (hR.clip_le hk.le h.ok.name.1 le_rfl h.ok.name.2).1
      have : (2 : ℤ) ^ (d + 1) = 2 * 2 ^ d := by ring
      omega
    · have : ∀ {L : List Ask} {P : List Span}, List.Forall₂ (Opened R k) L P → L.Pairwise Ask.Before → P.Pairwise Span.Before := by
        intro L P h
        induction h with
        | nil => intro _; exact .nil
        | @cons q s L P h1 h2 ih =>
          intro ho
          rw [List.pairwise_cons] at ho ⊢
          refine ⟨?_, ih ho.2⟩
          have key : List.Forall₂ (fun q' s' => q' ∈ L ∧ Opened R k q' s') L P := forall₂_mem h2
          refine forall₂_right (fun q' s' h' => ?_) key
          have b := ho.1 q' h'.1
          have e1 := h1.same
          have e2 := h'.2.same
          unfold Span.Before Span.box; dsimp only
          exact ⟨by rw [e1.1, e2.1]; exact b.1, by rw [e1.2.2, e2.2.1]; exact b.2.2⟩
      exact this s1 ord
    · refine (forall₂_sum (fun q s h => h.cross) s1).trans (le_of_eq ?_)
      rw [List.sum_map_mul_left]
  have step := fun d L (_ : L ≠ []) (h : LInv R k N H V (d + 1) L) => line_step hR hk hQ (N := N) (by omega) h
  have ok := batch_ok (turn := lineStepT Q) (glue := fun _ => appendL) (Ok := LineOk R k) (Inv := LInv R k N H V) (fun M h => by
      match M, h with
      | [], _ => rfl
      | s :: M, h =>
        have h1 := h.short s List.mem_cons_self
        have h2 := (h.mem s List.mem_cons_self).exits.2.1
        norm_num at h1; omega) (fun d L h0 h => ⟨(step d L h0 h).1.1.1, (step d L h0 h).1.2⟩) (d + 1) P.val I
  obtain ⟨z1, z2⟩ := batch_cost (turn := lineStepT Q) (Inv := LInv R k N H V) (C := 30 * ((κ + 1) * (N + H + V + D + c + 1)) + 5 * PG) (N := N) (Z := N)
    (fun d L h0 h => ⟨⟨(step d L h0 h).2.2, (step d L h0 h).1.1.2, (step d L h0 h).2.1⟩, (step d L h0 h).1.2⟩) (d + 1) P.val I
  set A := (batchT (lineStepT Q) (fun _ => appendL) (d + 1) P.val) with hA
  have e1 : (lineT Q d L).val = A.val.map fun a => (mergeT a).val := by
    simp only [lineT, val_bind, val_mapL, val_traverseL]; rfl
  have mer : List.Forall₂ (fun s a => Runs (R.turn (k + 1) s.i) s.j₀ s.j₁ (mergeT a).val ∧ (mergeT a).cost ≤ a.length + 1) P.val A.val := ok.imp fun s a h => ⟨(mergeT_spec _ rfl h).1, (mergeT_spec _ rfl h).2.1⟩
  constructor
  · rw [e1]
    refine List.forall₂_map_right_iff.2 ((forall₂_trans s1 mer).imp fun q a h => ?_)
    obtain ⟨s, h1, h2⟩ := h
    obtain ⟨g1, g2, g3⟩ := h1.same
    rw [← g1, ← g2, ← g3]; exact h2.1
  · have e2 : (lineT Q d L).cost = (L.length + 1) + ((Q.points (L.map fun q => q.probe q.j₀)).cost + ((L.length + 1) + ((Q.points (L.map fun q => q.probe q.j₁)).cost + ((L.length + 1) + ((Q.frozen (L.map fun q => (q.i, q.j₀))).cost + ((L.length + 1) +
        ((Q.frozen (L.map fun q => (q.i, q.j₁))).cost + (P.cost + (A.cost + (traverseL mergeT A.val).cost))))))))) := by
      simp only [lineT, cost_bind, val_mapL, cost_mapL]; rfl
    have e3 : (traverseL mergeT A.val).cost ≤ tot A.val + 2 * A.val.length + 1 := by
      rw [cost_traverseL]
      have : (A.val.map fun a => (mergeT a).cost).sum ≤ (A.val.map fun a => a.length + 1).sum := by
        refine List.sum_le_sum fun a ha => ?_
        exact forall₂_right (p := fun a => (mergeT a).cost ≤ a.length + 1) (fun s a h => h.2) mer a ha
      rw [List.sum_map_add] at this
      simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_one] at this
      unfold tot; omega
    have e4 : A.val.length = L.length := by rw [← mer.length_eq, ← s1.length_eq]
    have e5 : (L.map fun q => q.runs.length + 2).sum = H + 2 * L.length := by
      rw [List.sum_map_add]; simp only [List.map_const', List.sum_replicate, smul_eq_mul]; omega
    rw [hW] at p2 p4 ⊢
    set B := L.length + (H + V) + D + c + 1 with hB
    set M := (κ + 1) * (φ + 1) * B with hM
    have m1 : (κ + 1) * B ≤ M := by rw [hM, mul_right_comm]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have m2 : B ≤ M := (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans m1
    have m3 : (φ + 1) * B ≤ M := by rw [hM, mul_assoc]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have m4 : κ * B + B = (κ + 1) * B := by ring
    have n1 : N ≤ 6 * ((φ + 1) * B) := by
      have : (φ + 1) * B = φ * B + B := by ring
      have : φ * c ≤ φ * B := Nat.mul_le_mul_left _ (by omega)
      rw [hN]; unfold cap; omega
    have n2 : (κ + 1) * (N + H + V + D + c + 1) ≤ 7 * M := by
      have : N + H + V + D + c + 1 ≤ 7 * ((φ + 1) * B) := by
        have : (φ + 1) * B = φ * B + B := by ring
        omega
      calc _ ≤ (κ + 1) * (7 * ((φ + 1) * B)) := Nat.mul_le_mul_left _ this
        _ = 7 * M := by rw [hM]; ring
    have n3 : κ * (L.length + c + 1) ≤ κ * B := Nat.mul_le_mul_left _ (by omega)
    have c1 : 30 * ((κ + 1) * (N + H + V + D + c + 1)) + 5 * PG + 3 * N + 3 ≤ 231 * M + 5 * PG := by omega
    have c2 : (d + 1) * (d + 1) * N ≤ (d + 1) * (d + 1) * (6 * M) := Nat.mul_le_mul_left _ (by omega)
    have c3 : (d + 1) * (30 * ((κ + 1) * (N + H + V + D + c + 1)) + 5 * PG + 3 * N + 3) ≤ (d + 1) * (d + 1) * (231 * M + 5 * PG) :=
      Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) c1
    have c4 : (d + 1) * N ≤ (d + 1) * (d + 1) * (6 * M) := Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) (by omega)
    have c5 : M + PG ≤ (d + 1) * (d + 1) * (M + PG) := Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
    have c6 : 400 * (d + 1) ^ 2 * (M + PG) = (d + 1) * (d + 1) * (231 * M + 5 * PG) + 2 * ((d + 1) * (d + 1) * (6 * M)) + 30 * ((d + 1) * (d + 1) * (M + PG)) + (d + 1) * (d + 1) * (127 * M + 365 * PG) := by ring
    rw [e5] at s2
    rw [e2, c6]
    have p2 : (Q.points (L.map fun q => q.probe q.j₀)).cost ≤ κ * B + PG := p2
    have p4 : (Q.points (L.map fun q => q.probe q.j₁)).cost ≤ κ * B + PG := p4
    have p6 : (Q.frozen (L.map fun q => (q.i, q.j₀))).cost ≤ κ * (L.length + c + 1) + PG := p6
    have p8 : (Q.frozen (L.map fun q => (q.i, q.j₁))).cost ≤ κ * (L.length + c + 1) + PG := p8
    have z1 : tot A.val ≤ (d + 1) * N := z1
    have z2 : A.cost ≤ (d + 1) * (30 * ((κ + 1) * (N + H + V + D + c + 1)) + 5 * PG + 3 * N + 3) + (d + 1) * (d + 1) * N + 1 := z2
    omega

/-- The runs and the variation of a change on ordered lines at the cut `k`. -/
theorem Row.Good.runs_few (hR : R.Good D) (hk : k ≤ R.g) {α : Type} {L : List α} {i j₀ j₁ : α → ℤ} (ord : L.Pairwise fun p q => i p ≤ i q ∧ j₁ p ≤ j₀ q) (hL : ∀ q ∈ L, (R.a k ≤ i q ∧ i q ≤ R.n₁) ∧ R.l (i q) ≤ j₀ q ∧ j₀ q ≤ j₁ q ∧ j₁ q ≤ R.e) :
    (L.map fun q => vary (R.turn k (i q)) (j₀ q) (j₁ q)).sum ≤ 2 * D := by
  have := rows_vary (hR.masks k hk) (L := L.map fun q => (i q, j₀ q, j₁ q)) (List.pairwise_map.2 ord) (fun q hq => by obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq; exact (hL p hp).2.2.1) (fun q hq j h1 h2 => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
    have := hL p hp
    dsimp only at h1 h2
    exact show (R.shape k).Feas (i p) j from feas_iff.2 ⟨this.1, this.2.1.trans h1, h2.trans this.2.2.2⟩)
  rwa [List.map_map] at this

theorem lines_few (hR : R.Good D) (hk : k ≤ R.g) {α : Type} {L : List α} {i j₀ j₁ : α → ℤ} {A : List (List Piece)} (ord : L.Pairwise fun p q => i p ≤ i q ∧ j₁ p ≤ j₀ q) (hL : ∀ q ∈ L, (R.a k ≤ i q ∧ i q ≤ R.n₁) ∧ R.l (i q) ≤ j₀ q ∧ j₀ q ≤ j₁ q ∧ j₁ q ≤ R.e)
    (h : List.Forall₂ (fun q P => Runs (R.turn k (i q)) (j₀ q) (j₁ q) P) L A) : (A.map List.length).sum ≤ L.length + 2 * D := by
  have h1 := hR.runs_few hk ord hL
  have h2 := forall₂_sum (f := fun q => vary (R.turn k (i q)) (j₀ q) (j₁ q) + 1) (g := List.length) (fun q P h => runs_length (hL q h.1).2.2.1 h.2) (forall₂_mem h)
  rw [List.sum_map_add] at h2
  simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_one] at h2
  omega

def lineGood : {P // LineGood P} := by
  obtain ⟨P, hP⟩ : Cheap fun n _ => 400 * (lg n + 2) ^ 2 := by cheap
  refine ⟨P, fun ν R Note k κ φ D c PG n d Q hR hk hQ hd hn L ord hL => ?_⟩
  obtain ⟨h1, h2⟩ := lineT_spec hR hk hQ hd ord hL
  refine ⟨h1, ?_, h2.trans (Nat.mul_le_mul_right _ (le_trans ?_ (hP n 0)))⟩
  · refine lines_few hR hk (ord.imp fun h => ⟨h.1, h.2.2⟩) (fun q hq => ?_) h1
    have := hL q hq
    exact ⟨⟨(hR.names k hk).trans this.name.1, this.name.2⟩, this.exits⟩
  · show _ ≤ 400 * (lg n + 2) ^ 2
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)

end RangeLIS.Curve.Pass
