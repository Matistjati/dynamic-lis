import RangeLIS.Curve.RRenew

/-!
# R4, renewing the witness: `renewT` is right, and its price

**Paper:** `lem:renew`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat Rising Top Wins Sits SitEnds Up clamp ends_up witness_up witness_sits)
open DynLIS.CubeOuter (Price lg)

variable {σ : Type}

/-- **What is given**: the old transposed maximum `O`, `t` with weights `-G` and maxima `H`, the new maxima `H'` for the weights `-G'`, the screens of the change `D` of the weighted entries and of `D - (H' - H)`, the old witness `u`, and (only as words) the ends `x`, `y` of the new minimum intervals.  `X`: rows are columns of the first problem. -/
structure Renewal (n κ φ φ' ρ K : ℕ) (X : Axes) (O : Solver σ) (Q Q' : Screen) (I : σ → (ℤ → ℤ) → Prop) (t : σ) (rd : ℤ → Steps ℤ) (M M' : Mat)
    (b b' G G' H H' u x y : ℤ → ℤ) : Prop where
  axes : X.Good n
  solver : O.Good X.shape (flip M) κ I
  start : I t fun j => -G j
  rise : Rising (full X.c₀ X.c₁ X.r₀ X.r₁) M
  rise' : Rising (full X.c₀ X.c₁ X.r₀ X.r₁) M'
  top : Top (full X.c₀ X.c₁ X.r₀ X.r₁) b M G
  top' : Top (full X.c₀ X.c₁ X.r₀ X.r₁) b' M' G'
  turn : Top X.shape (fun j => -G j) (flip M) H
  turn' : Top X.shape (fun j => -G' j) (flip M') H'
  screen : Q.Good X.shape (change (fun j => -G j) (fun j => -G' j) (flip M) (flip M')) κ φ ρ
  screen' : Q'.Good X.shape (fun j p => change (fun j => -G j) (fun j => -G' j) (flip M) (flip M') j p + -(H' p - H p)) κ φ' ρ
  masks : Masks X.shape K (change (fun j => -G j) (fun j => -G' j) (flip M) (flip M'))
  sits : ∀ p, X.c₀ ≤ p → p ≤ X.c₁ → Sits (full X.c₀ X.c₁ X.r₀ X.r₁) M G p (u p)
  mono : Up (full X.c₀ X.c₁ X.r₀ X.r₁) u
  read : ∀ p, X.c₀ ≤ p → p ≤ X.c₁ → (rd p).val = u p ∧ (rd p).cost ≤ κ
  ends : SitEnds (full X.c₀ X.c₁ X.r₀ X.r₁) M' G' x y

/-- One turn. -/
def renewTurnT (O : Solver σ) (Q Q' : Screen) (X : Axes) (t : σ) (rd : ℤ → Steps ℤ) (L : List (ℤ × ℤ)) : Steps (List (Turn (ℤ × ℤ) (List Piece) Unit)) := do
  let E ← endsT L
  let U ← traverseL rd E
  let V ← pointsT O Q X t false E
  let W ← pointsT O Q X t true E
  let H ← witsT L U V W
  let B ← mapL (fun h : Wits => (⟨h.o₁, h.o₂, h.a, h.b⟩ : Box)) H
  let T ← Q'.test B
  witTurnT H T

/-- What is known of the intervals of rows of one depth. -/
structure WInv (lo hi : ℤ) (N d : ℕ) (L : List (ℤ × ℤ)) : Prop where
  is : ∀ I ∈ L, lo ≤ I.1 ∧ I.1 ≤ I.2 ∧ I.2 ≤ hi
  ord : L.Pairwise fun I J => I.2 < J.1
  short : ∀ I ∈ L, 2 * (I.2 - I.1) + 2 ≤ 2 ^ d
  len : L.length ≤ N

variable {n κ φ φ' ρ K : ℕ} {X : Axes} {O : Solver σ} {Q Q' : Screen} {I : σ → (ℤ → ℤ) → Prop} {t : σ} {rd : ℤ → Steps ℤ} {M M' : Mat} {b b' G G' H H' u x y : ℤ → ℤ}

/-- If the change of the weighted entries is that of the maximum, the old witness stays; if it is not, it goes. -/
theorem Renewal.stays (A : Renewal n κ φ φ' ρ K X O Q Q' I t rd M M' b b' G G' H H' u x y) {p : ℤ} (h1 : X.c₀ ≤ p) (h2 : p ≤ X.c₁) :
    change (fun j => -G j) (fun j => -G' j) (flip M) (flip M') (u p) p + -(H' p - H p) = 0 ↔ clamp (u p) (x p) (y p) = u p := by
  have hS := full_good (r₀ := X.c₀) (r₁ := X.c₁) A.axes.rows.1
  have w := (sits_wins A.turn ⟨h1, h2⟩).2 (A.sits p h1 h2)
  have s := witness_sits hS A.ends (row_full.2 ⟨h1, h2⟩) (u p)
  have e : clamp (u p) (x p) (y p) = u p ↔ Sits (full X.c₀ X.c₁ X.r₀ X.r₁) M' G' p (u p) := by
    constructor
    · intro e; rw [e] at s; exact s
    · intro s'
      have := (A.ends p (row_full.2 ⟨h1, h2⟩) _).1 s'
      unfold clamp; omega
  rw [e, ← sits_wins A.turn' ⟨h1, h2⟩]
  have w2 := w.2
  simp only [flip] at w2
  constructor
  · intro h
    refine ⟨w.1, ?_⟩
    simp only [change, flip] at h ⊢; omega
  · rintro ⟨-, h⟩
    simp only [change, flip] at h ⊢; omega

theorem Renewal.up (A : Renewal n κ φ φ' ρ K X O Q Q' I t rd M M' b b' G G' H H' u x y) : ∀ p q, X.c₀ ≤ p → p ≤ q → q ≤ X.c₁ → clamp (u p) (x p) (y p) ≤ clamp (u q) (x q) (y q) :=
  fun p q h1 h2 h3 => by
    have hS := full_good (r₀ := X.c₀) (r₁ := X.c₁) A.axes.rows.1
    exact witness_up A.mono (ends_up hS A.rise' A.ends).1 (ends_up hS A.rise' A.ends).2 p q (row_full.2 ⟨h1, by omega⟩) (row_full.2 ⟨by omega, h3⟩) h2

/-- The least and the greatest winner of the new transpose are the ends of the minimum interval. -/
theorem Renewal.extremes (A : Renewal n κ φ φ' ρ K X O Q Q' I t rd M M' b b' G G' H H' u x y) {p q : ℤ} (hp : X.c₀ ≤ p ∧ p ≤ X.c₁) :
    (Extreme false {j | Wins X.shape (fun j => -G' j) (flip M') H' j p} q → q = x p) ∧ (Extreme true {j | Wins X.shape (fun j => -G' j) (flip M') H' j p} q → q = y p - 1) := by
  have hS := full_good (r₀ := X.c₀) (r₁ := X.c₁) A.axes.rows.1
  have ne := BelowHalf.Meet.ends_ne hS A.ends (row_full.2 hp)
  have e : ∀ j, Wins X.shape (fun j => -G' j) (flip M') H' j p ↔ x p ≤ j ∧ j < y p := fun j => (sits_wins A.turn' hp).trans (A.ends p (row_full.2 hp) j)
  constructor <;> rintro ⟨h1, h2⟩ <;> have a1 := (e q).1 h1
  · have := h2 ((e (x p)).2 ⟨le_rfl, ne⟩); omega
  · have := h2 ((e (y p - 1)).2 ⟨by omega, by omega⟩); omega

/-- The price of a turn, for each of `N + K + φ + φ' + ρ + 1`. -/
def renewF (U κ : ℕ) : ℕ := 4 * U + 3 * κ + 8

theorem renew_step {P₃ : Price} (h₃ : PointsGood P₃) (A : Renewal n κ φ φ' ρ K X O Q Q' I t rd M M' b b' G G' H H' u x y) {N T d : ℕ} (hN : 2 * (φ' + 4 * K) ≤ N)
    (hT : N + K + φ + ρ + 1 ≤ T) {L : List (ℤ × ℤ)} (h : WInv X.c₀ X.c₁ N (d + 1) L) :
    (List.Forall₂ (Fits (Covers u fun p => clamp (u p) (x p) (y p)) fun _ => appendL) L (renewTurnT O Q Q' X t rd L).val ∧ WInv X.c₀ X.c₁ N d (kids (renewTurnT O Q Q' X t rd L).val)) ∧
      ((renewTurnT O Q Q' X t rd L).cost ≤ renewF (P₃.unit n κ) κ * T ∧ (renewTurnT O Q Q' X t rd L).val.length ≤ N) ∧ own (renewTurnT O Q Q' X t rd L).val ≤ N := by
  classical
  set v : ℤ → ℤ := fun p => clamp (u p) (x p) (y p) with hv
  have inE : ∀ p ∈ endsOf L, X.c₀ ≤ p ∧ p ≤ X.c₁ := fun p hp => by
    obtain ⟨J, h1, h2⟩ := mem_ends hp
    have := h.is J h1
    rcases h2 with rfl | rfl <;> omega
  have sorted := ends_sorted h.ord fun J hJ => (h.is J hJ).2.1
  obtain ⟨e1, e2⟩ := endsT_spec L
  have elen := endsOf_length L
  have u1 : (traverseL rd (endsOf L)).val = (endsOf L).map u := by rw [val_traverseL]; exact List.map_congr_left fun p hp => (A.read p (inE p hp).1 (inE p hp).2).1
  have u2 := cost_traverseL_le rd (endsOf L) κ fun p hp => (A.read p (inE p hp).1 (inE p hp).2).2
  have pts := h₃ σ n κ φ ρ K X O Q I (flip M) (flip M') _ _ H' t (endsOf L) A.axes A.solver A.start (rising_flip A.rise) (rising_flip A.rise') A.turn' A.screen A.masks
    (fun p hp => col_full.2 (inE p hp)) sorted
  obtain ⟨v1, v2⟩ := pts false
  obtain ⟨w1, w2⟩ := pts true
  obtain ⟨s1, s2⟩ := witsT_spec (u := u) L _ _ ((forall₂_mem v1).imp fun p a k => (A.extremes (inE p k.1)).1 k.2.2) ((forall₂_mem w1).imp fun p a k => (A.extremes (inE p k.1)).2 k.2.2)
  have ev : (renewTurnT O Q Q' X t rd L).val = (witTurnT (witsT L (traverseL rd (endsT L).val).val (pointsT O Q X t false (endsT L).val).val (pointsT O Q X t true (endsT L).val).val).val
      (Q'.test ((witsT L (traverseL rd (endsT L).val).val (pointsT O Q X t false (endsT L).val).val (pointsT O Q X t true (endsT L).val).val).val.map fun h : Wits => (⟨h.o₁, h.o₂, h.a, h.b⟩ : Box))).val).val := rfl
  have ec : (renewTurnT O Q Q' X t rd L).cost = (endsT L).cost + ((traverseL rd (endsT L).val).cost + ((pointsT O Q X t false (endsT L).val).cost + ((pointsT O Q X t true (endsT L).val).cost +
      ((witsT L (traverseL rd (endsT L).val).val (pointsT O Q X t false (endsT L).val).val (pointsT O Q X t true (endsT L).val).val).cost +
      ((witsT L (traverseL rd (endsT L).val).val (pointsT O Q X t false (endsT L).val).val (pointsT O Q X t true (endsT L).val).val).val.length + 1 +
      ((Q'.test ((witsT L (traverseL rd (endsT L).val).val (pointsT O Q X t false (endsT L).val).val (pointsT O Q X t true (endsT L).val).val).val.map fun h : Wits => (⟨h.o₁, h.o₂, h.a, h.b⟩ : Box))).cost +
      (witTurnT (witsT L (traverseL rd (endsT L).val).val (pointsT O Q X t false (endsT L).val).val (pointsT O Q X t true (endsT L).val).val).val
        (Q'.test ((witsT L (traverseL rd (endsT L).val).val (pointsT O Q X t false (endsT L).val).val (pointsT O Q X t true (endsT L).val).val).val.map
          fun h : Wits => (⟨h.o₁, h.o₂, h.a, h.b⟩ : Box))).val).cost)))))) := rfl
  rw [e1, u1] at ev ec
  revert v2 w2 s1 s2 ev ec
  generalize pointsT O Q X t false (endsOf L) = V
  generalize pointsT O Q X t true (endsOf L) = W
  generalize witsT L ((endsOf L).map u) V.val W.val = Z
  intro v2 w2 s1 s2 ev ec
  -- the boxes
  have hu : ∀ p, X.c₀ ≤ p → p ≤ X.c₁ → X.r₀ ≤ u p ∧ u p ≤ X.r₁ := fun p a c => (feas_full.1 (A.sits p a c).1).2
  have mono : ∀ p q, X.c₀ ≤ p → p ≤ q → q ≤ X.c₁ → u p ≤ u q := fun p q a c e => A.mono p q (row_full.2 ⟨a, by omega⟩) (row_full.2 ⟨by omega, e⟩) c
  have boxes : (∀ z ∈ Z.val.map fun h : Wits => (⟨h.o₁, h.o₂, h.a, h.b⟩ : Box), z.In X.shape) ∧ Ordered (Z.val.map fun h : Wits => (⟨h.o₁, h.o₂, h.a, h.b⟩ : Box)) := by
    constructor
    · intro z hz
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
      obtain ⟨J, hJ, k⟩ := mem_forall₂ s1 hw
      have a := h.is J hJ
      have b1 := hu J.1 a.1 (by omega)
      have b2 := hu J.2 (by omega) a.2.2
      have b3 := mono J.1 J.2 a.1 a.2.1 a.2.2
      refine box_full.2 ?_
      simp only [k.ea, k.eb, k.o₁, k.o₂]; omega
    · refine List.pairwise_map.2 (pairwise_map₂ (fun J J' w w' k k' r => ?_) (forall₂_mem s1) h.ord)
      have a := h.is J k.1
      have a' := h.is J' k'.1
      have := mono J.2 J'.1 (by omega) r.le (by omega)
      simp only [k.2.eb, k.2.o₂, k'.2.ea, k'.2.o₁]; omega
  obtain ⟨t1, t2, t3⟩ := A.screen'.test _ boxes.1 boxes.2
  rw [List.length_map] at t3
  have key : ∀ J ∈ L, ∀ w c, WitIs u v J w → (∀ c' ∈ some c, ∀ j p, (⟨w.o₁, w.o₂, w.a, w.b⟩ : Box).Has j p →
      change (fun j => -G j) (fun j => -G' j) (flip M) (flip M') j p + -(H' p - H p) = c') → ∀ p, J.1 ≤ p → p ≤ J.2 → (c = 0 ↔ v p = u p) := fun J hJ w c k hc p a c' => by
    have b0 := h.is J hJ
    have b1 := mono J.1 p b0.1 a (by omega)
    have b2 := mono p J.2 (by omega) c' b0.2.2
    have := hc c rfl (u p) p (by simp only [Box.Has, k.ea, k.eb, k.o₁, k.o₂]; omega)
    rw [← A.stays (by omega) (by omega), this]
  obtain ⟨r1, r2, r3, r4⟩ := witTurnT_spec (v := v) L _ _ s1 (List.forall₂_map_left_iff.1 t1) fun J hJ w c k hc ne => by
    have a := h.is J hJ
    exact ⟨fun e => ne ((key J hJ w c k hc J.1 le_rfl a.2.1).2 e), fun e => ne ((key J hJ w c k hc J.2 a.2.1 le_rfl).2 e)⟩
  have cc := (cross_card (u := u) (v := v) A.up h.ord h.is).trans (moved_card A.axes.rows.1 A.rise A.rise' A.top A.masks A.sits A.mono A.ends)
  rw [e2, r2, s2] at ec
  rw [← ev] at r1 r3 r4
  generalize (renewTurnT O Q Q' X t rd L).val = R at *
  generalize (renewTurnT O Q Q' X t rd L).cost = C at *
  have zl := s1.length_eq
  have rl := r1.length_eq
  have hl := h.len
  have mem := forall₂_mem r1
  have part : ∀ J ∈ L, ∀ {r : Turn (ℤ × ℤ) (List Piece) Unit} {z z' : ℤ × ℤ} {c : Unit}, (∃ w s, WitIs u v J w ∧ (∀ c' ∈ s, ∀ j p, (⟨w.o₁, w.o₂, w.a, w.b⟩ : Box).Has j p →
      change (fun j => -G j) (fun j => -G' j) (flip M) (flip M') j p + -(H' p - H p) = c') ∧ r = witTurn w s) → r = .split z z' c →
      J.1 < J.2 ∧ z = (J.1, (J.1 + J.2) / 2) ∧ z' = ((J.1 + J.2) / 2 + 1, J.2) := by
    rintro J hJ r z z' c ⟨w, s, k, -, rfl⟩ e
    unfold witTurn at e
    split_ifs at e with c1 c2
    simp only [Turn.split.injEq] at e
    rw [← e.1, ← e.2.1, k.ea, k.eb]
    rw [k.n₁, k.n₂] at c2
    have a := h.is J hJ
    refine ⟨lt_of_le_of_ne a.2.1 fun e => c2 (by rw [e]), rfl, rfl⟩
  refine ⟨⟨mem.imp fun J r k => ?_, ⟨fun z hz => ?_, kids_pairwise h.ord (mem.imp fun J r k z z' c hc => ?_), fun z hz => ?_, by rw [kids_length]; omega⟩⟩, ⟨?_, by omega⟩, by omega⟩
  · -- right
    obtain ⟨hJ, w, s, k1, k2, rfl⟩ := k
    have a := h.is J hJ
    unfold witTurn
    split_ifs with c1 c2
    · refine ⟨fun r hr => by simp at hr, fun i i1 i2 => Or.inr ?_⟩
      rw [c1] at k2
      exact (key J hJ w 0 k1 k2 i i1 i2).1 rfl
    · rw [k1.n₁, k1.n₂] at c2
      refine ⟨fun r hr i i1 i2 => ?_, fun i i1 i2 => Or.inl ⟨_, List.mem_singleton_self _, by rw [k1.ea]; exact i1, by rw [k1.eb]; exact i2⟩⟩
      obtain rfl := List.mem_singleton.1 hr
      simp only [k1.ea, k1.eb, k1.n₁] at i1 i2 ⊢
      have a1 := A.up J.1 i a.1 i1 (by omega)
      have a2 := A.up i J.2 (by omega) i2 a.2.2
      simp only [hv] at c2 ⊢; omega
    · intro B B' h1 h2
      rw [k1.ea, k1.eb] at h1 h2
      rw [val_appendL]
      refine ⟨fun r hr => ?_, fun i i1 i2 => ?_⟩
      · rcases List.mem_append.1 hr with hr | hr
        exacts [h1.1 r hr, h2.1 r hr]
      · rcases le_or_gt i ((J.1 + J.2) / 2) with d | d
        · exact (h1.2 i i1 d).imp_left fun ⟨r, hr, h⟩ => ⟨r, List.mem_append_left _ hr, h⟩
        · exact (h2.2 i (by simp only; omega) i2).imp_left fun ⟨r, hr, h⟩ => ⟨r, List.mem_append_right _ hr, h⟩
  · obtain ⟨z₁, z₂, c, h1, h2⟩ := mem_kids hz
    obtain ⟨J, hJ, k⟩ := mem_forall₂ r1 h1
    have a := h.is J hJ
    obtain ⟨p1, p2, p3⟩ := part J hJ k rfl
    rcases h2 with rfl | rfl
    · rw [p2]; simp only; omega
    · rw [p3]; simp only; omega
  · have a := h.is J k.1
    obtain ⟨p1, rfl, rfl⟩ := part J k.1 k.2 hc
    exact ⟨by simp only; omega, fun z hz => ⟨hz, by simp only; omega⟩, fun z hz => ⟨by simp only; omega, hz⟩⟩
  · obtain ⟨z₁, z₂, c, h1, h2⟩ := mem_kids hz
    obtain ⟨J, hJ, k⟩ := mem_forall₂ r1 h1
    obtain ⟨p1, p2, p3⟩ := part J hJ k rfl
    have := halve p1 (h.short J hJ)
    rcases h2 with rfl | rfl
    · rw [p2]; exact this.1
    · rw [p3]; exact this.2
  · -- price
    rw [elen] at u2 v2 w2
    have m1 : P₃.unit n κ * (2 * L.length + K + φ + ρ + 1) ≤ P₃.unit n κ * (2 * T) := Nat.mul_le_mul_left _ (by omega)
    have m2 : κ * (Z.val.length + 1) ≤ κ * T := Nat.mul_le_mul_left _ (by omega)
    have m3 : (κ + 1) * (2 * L.length) ≤ (κ + 1) * (2 * T) := Nat.mul_le_mul_left _ (by omega)
    have m4 : renewF (P₃.unit n κ) κ * T = 2 * (P₃.unit n κ * (2 * T)) + (κ + 1) * (2 * T) + κ * T + 6 * T := by unfold renewF; ring
    rw [m4, ec]
    omega

/-- **`renewT`.**  The pieces cover the rows whose witness changes. -/
theorem renew_spec {P₃ : Price} (h₃ : PointsGood P₃) (A : Renewal n κ φ φ' ρ K X O Q Q' I t rd M M' b b' G G' H H' u x y) {T : ℕ}
    (hT : 1 + 2 * (φ' + 4 * K) + K + φ + ρ + 1 ≤ T) :
    Covers u (fun p => clamp (u p) (x p) (y p)) (X.c₀, X.c₁) (renewT O Q Q' X t rd).val ∧ (renewT O Q Q' X t rd).val.length ≤ (X.d + 1) * T ∧
      (renewT O Q Q' X t rd).cost ≤ (X.d + 1) * (renewF (P₃.unit n κ) κ * T + 3 * T + 3) + (X.d + 1) * (X.d + 1) * T + 1 := by
  have hc := A.axes.cols
  have h0 : WInv X.c₀ X.c₁ (1 + 2 * (φ' + 4 * K)) (X.d + 1) [(X.c₀, X.c₁)] := by
    refine ⟨fun J hJ => ?_, List.pairwise_singleton _ _, fun J hJ => ?_, by simp only [List.length_singleton]; omega⟩
    · obtain rfl := List.mem_singleton.1 hJ; exact ⟨le_rfl, hc.1, le_rfl⟩
    · obtain rfl := List.mem_singleton.1 hJ
      have pow : (2 : ℤ) ^ (X.d + 1) = 2 * 2 ^ X.d := by ring
      simp only; omega
  have step := fun d L (h : WInv X.c₀ X.c₁ (1 + 2 * (φ' + 4 * K)) (d + 1) L) => renew_step h₃ A (by omega) hT h
  have ok := batch_ok (turn := renewTurnT O Q Q' X t rd) (glue := fun _ => appendL) (Ok := Covers u fun p => clamp (u p) (x p) (y p)) (Inv := WInv X.c₀ X.c₁ (1 + 2 * (φ' + 4 * K)))
    (fun L h => by
      match L, h with
      | [], _ => rfl
      | J :: L, h =>
        have h1 := h.short J List.mem_cons_self
        have h2 := h.is J List.mem_cons_self
        norm_num at h1; omega)
    (fun d L _ h => (step d L h).1) _ _ h0
  have cost := batch_cost (turn := renewTurnT O Q Q' X t rd) (Inv := WInv X.c₀ X.c₁ (1 + 2 * (φ' + 4 * K)))
    (fun d L _ h => by obtain ⟨⟨-, h1⟩, ⟨h2, h3⟩, h4⟩ := step d L h; exact ⟨⟨h2, (by omega : _ ≤ T), (by omega : _ ≤ T)⟩, h1⟩) _ _ h0
  have ev : (renewT O Q Q' X t rd).val = (batchT (renewTurnT O Q Q' X t rd) (fun _ => appendL) (X.d + 1) [(X.c₀, X.c₁)]).val.headD [] := rfl
  have ec : (renewT O Q Q' X t rd).cost = (batchT (renewTurnT O Q Q' X t rd) (fun _ => appendL) (X.d + 1) [(X.c₀, X.c₁)]).cost + 0 := rfl
  rw [ev, ec]
  generalize batchT (renewTurnT O Q Q' X t rd) (fun _ => appendL) (X.d + 1) [(X.c₀, X.c₁)] = R at ok cost ⊢
  obtain ⟨c1, c2⟩ := cost
  refine ⟨?_, ?_, c2⟩
  · revert ok
    generalize R.val = L
    intro ok
    cases ok with
    | cons h _ => exact h
  · have : (R.val.headD []).length ≤ tot R.val := by
      cases R.val with
      | nil => simp
      | cons A Rs => simp [tot]
    omega

end RangeLIS.Curve
