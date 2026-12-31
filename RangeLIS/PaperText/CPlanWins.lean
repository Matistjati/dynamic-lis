import RangeLIS.PaperText.CPlanCuts

/-! # The plan of a copy, 5: one window, and all windows of one scale

`Build`: "for each window `W`: if `D = S`: build the matrix of `W` …, and go to the next window; compute the ranks of the points in `W`; for `q = 1,…,Q`: if at most `m_W/D` points have the
rank given by `χ_q`, build a layer". The trees come later (`mkCopy`). -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText Steps DynLIS.CubeOuter RangeLIS.SqrtAlg

variable {M Y D κ Q u τ b1 S : ℕ} {b2 : ℕ → ℕ → ℕ} {P : Finset (ℕ × ℕ)} {rt : ℕ → ℕ → Steps ℕ}

/-- Two pieces that follow each other make a window. -/
def pairsL : List ((ℕ × ℕ) × List (ℕ × ℕ)) → Steps (List ((ℕ × ℕ) × List (ℕ × ℕ)))
  | [] => do tick; return []
  | p :: l => do
    tick
    match l with
    | [] => return []
    | q :: _ =>
      let G ← appendL p.2 q.2
      let r ← pairsL l
      return ((p.1.1, q.1.2), G) :: r

/-- The windows with their points: one window if there is only one piece. -/
def windowsL (l : List ((ℕ × ℕ) × List (ℕ × ℕ))) : Steps (List ((ℕ × ℕ) × List (ℕ × ℕ))) :=
  match l with
  | [p] => do tick; return [p]
  | l => pairsL l

theorem pairsL_spec {K : List (ℕ × ℕ)} (hK : ByKey K) (c : ℕ → ℕ) (hc : ∀ i, c i ≤ c (i+1)) : ∀ m j,
    let r := pairsL ((List.range' j m).map fun i => ((c i, c (i+1)), slice K (c i, c (i+1))))
    r.val = (List.range' j (m-1)).map (fun i => ((c i, c (i+2)), slice K (c i, c (i+2)))) ∧ r.cost + (slice K (c j, c (j+m))).length ≤ 2 * (slice K (c j, c (j+m))).length + 2 * m + 1 := by
  intro m; induction m with
  | zero => intro j; exact ⟨by simp [pairsL], by simp [pairsL]; omega⟩
  | succ m ih =>
    intro j r
    have mono : ∀ i k, c i ≤ c (i+k) := fun i k => by induction k with
      | zero => exact le_rfl
      | succ k ih => exact ih.trans (hc _)
    have hr : r = pairsL (((c j, c (j+1)), slice K (c j, c (j+1))) :: (List.range' (j+1) m).map fun i => ((c i, c (i+1)), slice K (c i, c (i+1)))) := by
      change pairsL _ = _; rw [List.range'_succ, List.map_cons]
    rcases m with _ | m
    · rw [hr]; exact ⟨by simp [pairsL], by simp [pairsL]; omega⟩
    · obtain ⟨v, w⟩ := ih (j+1)
      have e : (slice K (c j, c (j+(m+1+1)))).length = (slice K (c j, c (j+1))).length + (slice K (c (j+1), c (j+1+(m+1)))).length := by
        rw [← List.length_append, slice_append hK (hc j) (mono (j+1) (m+1)), show j + 1 + (m+1) = j + (m+1+1) by omega]
      rw [List.range'_succ, List.map_cons] at v w hr
      rw [hr, pairsL]
      simp only [val_bind, cost_bind, cost_tick, val_appendL, cost_appendL, val_pure, cost_pure]
      constructor
      · rw [v, slice_append hK (hc j) (hc (j+1)), Nat.add_sub_cancel, Nat.add_sub_cancel, List.range'_succ, List.map_cons]
      · rw [e]; omega

/-- **All windows of a scale with their points by increasing key**, and in this order. -/
theorem windowsL_spec (hP : IsPts M Y P) (hD : 1 ≤ D) (hY : 1 ≤ Y) {K : List (ℕ × ℕ)} (hK : ByKey K) :
    let l := (List.range' 0 (pieces M Y P D)).map fun i => ((cut M Y P D i, cut M Y P D (i+1)), slice K (cut M Y P D i, cut M Y P D (i+1)))
    (windowsL l).val = (List.range (winNum M Y P D)).map (fun i => (winAt M Y P D i, slice K (winAt M Y P D i))) ∧ (windowsL l).cost ≤ K.length + 2 * pieces M Y P D + 1 := by
  intro l
  have g1 := pieces_pos (D := D) hP hD hY
  have pe := (pieces_spec (D := D) hP hD).1
  by_cases h : pieces M Y P D = 1
  · have hl : l = [((0, Y), slice K (0, Y))] := by
      change List.map _ (List.range' 0 (pieces M Y P D)) = _
      rw [h] at pe ⊢
      simp only [List.range'_one, List.map_cons, List.map_nil, zero_add, pe]; rfl
    rw [hl]; unfold winNum winAt; simp only [ite_eq_left h]
    constructor
    · simp [windowsL]
    · simp only [windowsL, cost_bind, cost_tick, cost_pure]; omega
  · have hl : windowsL l = pairsL l := by
      have : l.length = pieces M Y P D := by simp [l]
      rcases hh : l with _ | ⟨a, _ | ⟨b, l'⟩⟩
      · rfl
      · rw [hh] at this; exact absurd this.symm h
      · rfl
    obtain ⟨v, w⟩ := pairsL_spec hK (cut M Y P D) (fun i => cut_le_succ i) (pieces M Y P D) 0
    have : (slice K (cut M Y P D 0, cut M Y P D (0 + pieces M Y P D))).length ≤ K.length := List.length_filter_le _ _
    rw [hl]; refine ⟨?_, by change (pairsL l).cost + _ ≤ _ at w; omega⟩
    change (pairsL l).val = _ at v
    rw [v, List.range_eq_range']; unfold winNum winAt; simp only [ite_eq_right h]

/-- The numbers `0,…,Q-1`. -/
def numsL (Q : ℕ) : Steps (List (Fin Q)) := mapL id (List.finRange Q)

/-- **One window before its trees are built.** `K`: its points by increasing key. -/
def winP {Sc : Scores S M Y τ b1 b2} (B : ScoreBuild Sc u) (χ : Fin Q → ℕ) (D pd : ℕ) (e : (ℕ × ℕ) × List (ℕ × ℕ)) : Steps (PWin Q Sc.σ1 Sc.σ2) := do
  let m ← lenL e.2
  let L ← Charges.msortS (fun a b => decide (a.1 ≤ b.1)) m e.2
  let xs ← mapL (fun p => p.2 - 1) e.2
  if D = S then
    let s ← B.mk1 L e.1
    return ⟨D, e.1, xs, .inl s⟩
  else
    let rs ← rankL .nil L []
    let qs ← numsL Q
    let ls ← traverseL (fun q => do
      let R ← pickL D pd m rs (χ q)
      let s ← B.mk2 L e.1 D R
      return (q, R, s)) qs
    return ⟨D, e.1, xs, .inr ls⟩

/-- The price of a window with `m` points is `(m+1)` times this. -/
def winPrice (Q u M : ℕ) : ℕ := (Q + 1) * (u + 45 * lg M)

theorem winP_spec {C : View Q} {Sc : Scores C.S C.M C.Y τ b1 b2} (B : ScoreBuild Sc u) (hS : 1 ≤ C.S) (hY : 1 ≤ C.Y) (h0 : C.P = C.P0) (hP : IsPts C.M C.Y C.P0)
    (hKe : C.K = C.P0.image Prod.snd) (hD : IsScale C.S C.M D) {K : List (ℕ × ℕ)} (hK : ByKey K) (hKP : K.toFinset = C.P0) {W : ℕ × ℕ} (hW : W ∈ windows C.M C.Y C.P0 D) :
    (winP B C.χ D (PD D) (W, slice K W)).val.W = W ∧ IsPWin C Sc D (winP B C.χ D (PD D) (W, slice K W)).val ∧
    (winP B C.χ D (PD D) (W, slice K W)).cost ≤ winPrice Q u C.M * (#(inWin C.P0 W) + 1) := by
  classical
  obtain ⟨w1, w2, -⟩ := windows_basic hP (hD.pos hS).1 hY hW
  have hlen := (lem_windows hS hY hP hD).1 W hW
  have mK : ∀ p, p ∈ slice K W ↔ p ∈ inWin C.P0 W := fun p => by
    unfold slice inWin; rw [List.mem_filter, mem_filter, ← hKP, List.mem_toFinset, decide_eq_true_eq]
  have hKs : ByKey (slice K W) := hK.filter _
  have eK : (slice K W).toFinset = inWin C.P0 W := by ext p; rw [List.mem_toFinset, mK]
  have hm : (slice K W).length = #(inWin C.P0 W) := by rw [← eK, List.toFinset_card_of_nodup hKs.nodup]
  have hmM : (slice K W).length ≤ C.M := by rw [hm]; exact (card_le_card (filter_subset _ _)).trans (card_pts hP)
  have hP' : ∀ p ∈ slice K W, p ∈ C.P0 := fun p hp => (mem_filter.1 ((mK p).1 hp)).1
  obtain ⟨s1, s2, s3, s4⟩ := sort_by Prod.fst (slice K W) (fun a ha b hb e => hP.inj_pos a (hP' a ha) b (hP' b hb) e) hKs.nodup hmM
  have hxs : ((slice K W).map fun p => p.2 - 1).Pairwise (· < ·) ∧ ((slice K W).map fun p => p.2 - 1).toFinset = winRows C.K W := by
    constructor
    · refine List.pairwise_map.2 (hKs.imp_of_mem fun {a b} ha hb h => ?_)
      have := (hP.key a (hP' a ha)).1; omega
    · ext x; rw [List.mem_toFinset, List.mem_map, mem_winRows, hKe, mem_image]
      constructor
      · rintro ⟨p, hp, rfl⟩
        obtain ⟨p1, p2, p3⟩ := mem_filter.1 ((mK p).1 hp)
        exact ⟨by omega, by omega, p, p1, by omega⟩
      · rintro ⟨x1, x2, p, hp, e⟩
        exact ⟨p, (mK p).2 (mem_filter.2 ⟨hp, by omega, by omega⟩), by omega⟩
  unfold winP winPrice
  simp only [val_bind, cost_bind, val_lenL, cost_lenL, val_mapL, cost_mapL]
  generalize Charges.msortS (fun a b : ℕ × ℕ => decide (a.1 ≤ b.1)) (slice K W).length (slice K W) = r at *
  have eL : r.val.toFinset = inWin C.P0 W := by rw [← eK]; ext p; rw [List.mem_toFinset, List.mem_toFinset, s2]
  have hL : ByPos r.val := s1
  have g0 := DynLIS.CubeBlock.K3.two_le_lg C.M
  rw [hm] at s3 s4 hmM ⊢
  generalize hmm : #(inWin C.P0 W) = m at *
  have q1 : ∀ x, x * (m+1) ≤ (Q+1) * x * (m+1) := fun x => Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have e45 : 12 * lg C.M * m + 27 * lg C.M * m = 39 * lg C.M * m := by ring
  have f1 : lg C.M * m + lg C.M = lg C.M * (m+1) := by ring
  have f2 : 2 * m ≤ lg C.M * m := Nat.mul_le_mul_right _ g0
  by_cases hDS : D = C.S
  · rw [ite_eq_left hDS]
    obtain ⟨b1, b2⟩ := B.mk1_ok hP w1 w2 eL hL (by rw [← hDS]; exact hlen)
    simp only [val_bind, cost_bind, val_pure, cost_pure]
    refine ⟨trivial, ⟨rfl, hxs.1, hxs.2, hDS, by rw [h0]; exact b1⟩, ?_⟩
    rw [hmm] at b2
    refine le_trans ?_ (q1 _)
    have : (u + 45 * lg C.M) * (m+1) = u * (m+1) + 45 * (lg C.M * m) + 45 * lg C.M := by ring
    rw [this]; have : 12 * lg C.M * m = 12 * (lg C.M * m) := by ring
    omega
  · rw [ite_eq_right hDS]
    have h2S : 2 * C.S ≤ D := by
      obtain ⟨i, rfl, -⟩ := hD
      rcases i with _ | i
      · exact absurd (by simp) hDS
      · rw [pow_succ]; have := Nat.le_mul_of_pos_right C.S (Nat.two_pow_pos i); nlinarith
    obtain ⟨r1, r2⟩ := rankL_spec (N := C.M) r.val [] .nil [] (by simpa using hL) O2.tails_nil (by simpa [s3] using hmM)
    rw [List.nil_append, List.append_nil] at r1
    rw [s3] at r2
    have pk := fun q => pickL_spec hP hL eL D (C.χ q)
    simp only [s3, hmm] at pk
    have pm : ∀ q, ∀ p ∈ (pickL D (PD D) m ((r.val.map fun p => (p, rank r.val.toFinset p)).reverse) (C.χ q)).val, p ∈ inWin C.P0 W := fun q p hp =>
      (mem_layer (x := C.χ q) (by rw [← (pk q).1]; exact List.mem_toFinset.2 hp)).1
    have bk := fun q => B.mk2_ok hP w1 w2 eL hL hD h2S hlen (pk q).2.1 (pm q) (by rw [hmm]; exact (pk q).2.2.1)
    simp only [hmm] at bk
    simp only [val_bind, cost_bind, val_pure, cost_pure, numsL, val_mapL, cost_mapL, List.map_id, r1, List.length_finRange]
    generalize hRs : (r.val.map fun p => (p, rank r.val.toFinset p)).reverse = rs at *
    let g : Fin Q → Steps (Fin Q × List (ℕ × ℕ) × Sc.σ2) := fun q => do
      let R ← pickL D (PD D) m rs (C.χ q)
      let s ← B.mk2 r.val W D R
      return (q, R, s)
    have gc : ∀ q ∈ List.finRange Q, (g q).cost ≤ (u + 3) * (m + 1) := fun q _ => by
      have h1 := (pk q).2.2.2; have h2 := (bk q).2
      simp only [g, val_bind, cost_bind, cost_pure]
      have : (u + 3) * (m + 1) = u * (m+1) + 3 * m + 3 := by ring
      omega
    have tc := cost_traverseL_le g (List.finRange Q) _ gc
    rw [List.length_finRange] at tc
    refine ⟨trivial, ⟨rfl, hxs.1, hxs.2, h2S, ?_, ?_⟩, ?_⟩
    · change (traverseL g (List.finRange Q)).val.map Prod.fst = _
      rw [val_traverseL, List.map_map]; exact List.map_id _
    · change ∀ e ∈ (traverseL g (List.finRange Q)).val, _
      rw [val_traverseL]
      intro e he
      obtain ⟨q, -, rfl⟩ := List.mem_map.1 he
      exact ⟨(pk q).2.1.imp fun h => h.1, (pk q).1, by rw [h0]; exact (bk q).1⟩
    · change m + 1 + (r.cost + (m + 1 + ((rankL .nil r.val []).cost + (Q + 1 + (traverseL g (List.finRange Q)).cost)))) ≤ _
      have z1 : (Q + 1) * (u + 45 * lg C.M) * (m + 1) = Q * ((u + 45 * lg C.M) * (m+1)) + (u + 45 * lg C.M) * (m+1) := by ring
      have z2 : (u + 45 * lg C.M) * (m + 1) = u * (m+1) + 45 * (lg C.M * m) + 45 * lg C.M := by ring
      have z3 : ((u + 3) * (m + 1) + 1) * Q ≤ Q * (u * (m+1) + 45 * (lg C.M * m) + 45 * lg C.M) - Q := by
        rw [Nat.le_sub_iff_add_le (Nat.le_mul_of_pos_right _ (by omega))]
        calc _ = Q * ((u + 3) * (m + 1) + 2) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ (by have : (u + 3) * (m + 1) = u * (m+1) + 3 * m + 3 := by ring
                                             omega)
      have z4 : Q ≤ Q * (u * (m+1) + 45 * (lg C.M * m) + 45 * lg C.M) := Nat.le_mul_of_pos_right _ (by omega)
      have z5 : 12 * lg C.M * m = 12 * (lg C.M * m) := by ring
      have z6 : 27 * lg C.M * m = 27 * (lg C.M * m) := by ring
      rw [z1, z2]; omega

end RangeLIS.PaperText.Cube
