import RangeLIS.PaperText.CTimeWit

/-! # Time, 40: the contract `Planner` can be fulfilled

Like `CTimeWit.lean` **only a test of the contract**: for each block there are lists of windows, rows and pivots as `IsPlan` wants them, together with first structures of `idealScores`.
So the fields of `Scores` and `Planner` do not contradict each other (`contracts_ok`). Nothing is said about the time of `Build`, and the lists of (F1) in `idealScores` have length `(Y+1)²`, so the
condition `B ≤ D n^{1/3} log^C` is not fulfilled here. The programs with the prices of the text are `theScores` (`DScores.lean`) and `planner` (`CPlanPts.lean`); see `thm_cube_amortised_program`. -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText Steps

variable {Q : ℕ} {C : View Q} {M Y D τ : ℕ} {P0 : Finset (ℕ × ℕ)}

/-- A finite set as a list with increasing keys. -/
theorem exists_sorted {α : Type} [DecidableEq α] (f : α → ℕ) (F : Finset α) (hf : ∀ a ∈ F, ∀ b ∈ F, f a = f b → a = b) :
    ∃ l : List α, l.Pairwise (fun a b => f a < f b) ∧ l.toFinset = F := by
  induction F using Finset.induction_on_max_value f with
  | empty => exact ⟨[], List.Pairwise.nil, rfl⟩
  | insert a s ha hm ih =>
    obtain ⟨l, h1, h2⟩ := ih fun x hx y hy => hf x (mem_insert_of_mem hx) y (mem_insert_of_mem hy)
    refine ⟨l ++ [a], List.pairwise_append.2 ⟨h1, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩, ?_⟩
    · rw [List.mem_singleton.1 hy]
      have hx' : x ∈ s := by rw [← h2]; exact List.mem_toFinset.2 hx
      refine lt_of_le_of_ne (hm x hx') fun e => ha ?_
      rw [← hf x (mem_insert_of_mem hx') a (mem_insert_self _ _) e]; exact hx'
    · ext x; simp [← h2]

/-- The windows of one scale by increasing `β`. -/
noncomputable def winAt (M Y : ℕ) (P0 : Finset (ℕ × ℕ)) (D i : ℕ) : ℕ × ℕ :=
  if pieces M Y P0 D = 1 then (0, Y) else (cut M Y P0 D i, cut M Y P0 D (i+2))

/-- Their number. -/
noncomputable def winNum (M Y : ℕ) (P0 : Finset (ℕ × ℕ)) (D : ℕ) : ℕ := if pieces M Y P0 D = 1 then 1 else pieces M Y P0 D - 1

theorem winAt_mem {W : ℕ × ℕ} : W ∈ windows M Y P0 D ↔ ∃ i < winNum M Y P0 D, winAt M Y P0 D i = W := by
  rw [mem_windows]; unfold winAt winNum
  by_cases h : pieces M Y P0 D = 1
  · simp only [ite_eq_left h]
    exact ⟨fun h1 => ⟨0, by norm_num, by rcases h1 with h1 | h1; exacts [h1.2.symm, absurd h h1.1]⟩, fun ⟨_, _, h1⟩ => Or.inl ⟨h, h1.symm⟩⟩
  · simp only [ite_eq_right h]
    constructor
    · rintro (h1 | ⟨-, j, h1, h2, rfl⟩)
      · exact absurd h1.1 h
      · exact ⟨j-1, by omega, by rw [show j - 1 + 2 = j + 1 by omega]⟩
    · rintro ⟨i, hi, rfl⟩
      exact Or.inr ⟨h, i+1, by omega, by omega, rfl⟩

theorem winArr_ok {α : Type} [Inhabited α] (hP : IsPts M Y P0) (hD : 1 ≤ D) (V : α → ℕ × ℕ) (g : ℕ × ℕ → α) (hg : ∀ W, V (g W) = W) :
    WinArr V ((List.range (winNum M Y P0 D)).map fun i => g (winAt M Y P0 D i)).toArray := by
  have e : ∀ i < winNum M Y P0 D, V ((List.range (winNum M Y P0 D)).map fun i => g (winAt M Y P0 D i)).toArray[i]! = winAt M Y P0 D i := fun i hi => by
    rw [getElem!_pos _ i (by simpa using hi), List.getElem_toArray, List.getElem_map, List.getElem_range, hg]
  have hs : ((List.range (winNum M Y P0 D)).map fun i => g (winAt M Y P0 D i)).toArray.size = winNum M Y P0 D := by simp
  have key : ∀ i < winNum M Y P0 D, ∀ j < winNum M Y P0 D, i < j → pieces M Y P0 D ≠ 1 ∧ j + 2 ≤ pieces M Y P0 D := fun i hi j hj hij => by
    unfold winNum at hi hj; split_ifs at hi hj with h
    · omega
    · exact ⟨h, by omega⟩
  constructor
  · intro i j hij hj
    rw [hs] at hj
    obtain ⟨k1, k2⟩ := key i (hij.trans hj) j hj hij
    rw [e i (hij.trans hj), e j hj]; unfold winAt; simp only [ite_eq_right k1]; exact cut_mono hij.le
  · intro i j hij hj
    rw [hs] at hj
    obtain ⟨k1, k2⟩ := key i (hij.trans hj) j hj hij
    rw [e i (hij.trans hj), e j hj]; unfold winAt; simp only [ite_eq_right k1]; exact cut_strict hP hD (by omega) (by omega)
  · intro z i hi hz h
    rw [hs] at hi
    obtain ⟨k1, k2⟩ := key i (by omega) (i+3) hi (by omega)
    rw [e i (by omega)] at hz; rw [e _ hi] at h
    unfold winAt at hz h; simp only [ite_eq_right k1] at hz h
    have := cut_strict (M := M) (Y := Y) (P0 := P0) (D := D) hP hD (i := i+2) (j := i+3) (by omega) (by omega)
    omega

theorem exists_win (hP : IsPts C.M C.Y C.P0) (hD : IsScale C.S C.M D) (W : ℕ × ℕ) :
    ∃ w : PWin Q (idealScores C.S C.M C.Y τ).σ1 (idealScores C.S C.M C.Y τ).σ2, w.W = W ∧ IsPWin C (idealScores C.S C.M C.Y τ) D w := by
  classical
  obtain ⟨xs, x1, x2⟩ := exists_sorted (fun x : ℕ => x) (winRows C.K W) fun _ _ _ _ e => e
  by_cases h : D = C.S
  · exact ⟨⟨D, W, xs, .inl (inWin C.P W, W)⟩, rfl, rfl, x1, x2, h, rfl⟩
  · have hl : ∀ q : Fin Q, ∃ l : List (ℕ × ℕ), l.Pairwise (fun a b => a.2 < b.2) ∧ l.toFinset = layer C.P0 W D (C.χ q) := fun q =>
      exists_sorted Prod.snd _ fun a ha b hb e => hP.inj_key a (layer_pts ha).1 b (layer_pts hb).1 e
    choose l l1 l2 using hl
    refine ⟨⟨D, W, xs, .inr ((List.finRange Q).map fun q => (q, l q, (inWin C.P W, W, (l q).toArray)))⟩, rfl, rfl, x1, x2, ?_, by rw [List.map_map]; exact List.map_id _, ?_⟩
    · obtain ⟨i, rfl, -⟩ := hD
      rcases i with _ | i
      · exact absurd (by simp) h
      · rw [pow_succ]; have := Nat.le_mul_of_pos_right C.S (Nat.two_pow_pos i); nlinarith
    · intro e he
      obtain ⟨q, -, rfl⟩ := List.mem_map.1 he
      refine ⟨l1 q, l2 q, rfl, fun i hi => ?_⟩
      have hi' : i < (l q).length := by simpa using hi
      have hm : (l q).toArray[i]! ∈ layer C.P0 W D (C.χ q) := by
        rw [← l2 q, getElem!_pos _ i hi, List.getElem_toArray]; exact List.mem_toFinset.2 (List.getElem_mem hi')
      have h5 := layer_pts hm
      exact ⟨h5.2.1.le, h5.2.2, (hP.pos _ h5.1).2⟩

theorem exists_plan (hS : 1 ≤ C.S) (hP : IsPts C.M C.Y C.P0) :
    ∃ G : List (List (PWin Q (idealScores C.S C.M C.Y τ).σ1 (idealScores C.S C.M C.Y τ).σ2)), IsPlan C (idealScores C.S C.M C.Y τ) G := by
  classical
  have row : ∀ D, ∃ l, IsScale C.S C.M D → IsPRow C (idealScores C.S C.M C.Y τ) D l := fun D => by
    by_cases hD : IsScale C.S C.M D
    · choose g g1 g2 using exists_win (τ := τ) hP hD
      refine ⟨(List.range (winNum C.M C.Y C.P0 D)).map fun i => g (winAt C.M C.Y C.P0 D i), fun _ => ⟨winArr_ok hP (hD.pos hS).1 PWin.W g g1, fun W => ?_, fun w hw => ?_⟩⟩
      · rw [winAt_mem]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact ⟨_, List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩, g1 _⟩
        · rintro ⟨w, hw, rfl⟩; obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hw; exact ⟨i, List.mem_range.1 hi, (g1 _).symm⟩
      · obtain ⟨i, _, rfl⟩ := List.mem_map.1 hw; exact g2 _
    · exact ⟨[], fun h => absurd h hD⟩
  choose r hr using row
  refine ⟨((List.range (Nat.log 2 C.M + 1)).filter fun i => C.S * 2 ^ i ≤ C.M).map fun i => r (C.S * 2 ^ i), ?_, fun l hl => ?_, fun D hD => ?_⟩
  · rw [List.length_map]; exact (List.length_filter_le _ _).trans (by rw [List.length_range])
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hl
    have hD : IsScale C.S C.M (C.S * 2 ^ i) := ⟨i, rfl, by simpa using (List.mem_filter.1 hi).2⟩
    exact ⟨_, hD, hr _ hD⟩
  · obtain ⟨i, rfl, h2⟩ := hD
    have h3 : 2 ^ i ≤ C.M := (Nat.le_mul_of_pos_left _ hS).trans h2
    refine ⟨_, List.mem_map.2 ⟨i, List.mem_filter.2 ⟨List.mem_range.2 (Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by norm_num) h3)), by simpa using h2⟩, rfl⟩, hr _ ⟨i, rfl, h2⟩⟩

/-- A plan does not read the profile. -/
theorem plan_congr {S b1 : ℕ} {b2 : ℕ → ℕ → ℕ} {χ : Fin Q → ℕ} {H : Hist} {P : Finset (ℕ × ℕ)} {f f' : ℕ → ℕ} {Sc : Scores S M Y τ b1 b2}
    {G : List (List (PWin Q Sc.σ1 Sc.σ2))} (h : IsPlan (viewOf S M Y χ H P f) Sc G) : IsPlan (viewOf S M Y χ H P f') Sc G := by
  have e : ∀ D w, IsPWin (viewOf S M Y χ H P f) Sc D w → IsPWin (viewOf S M Y χ H P f') Sc D w := fun D w hw => by
    obtain ⟨D', W, xs, B⟩ := w
    cases B with
    | inl s => exact hw
    | inr l => exact hw
  refine ⟨h.len, fun l hl => ?_, fun D hD => ?_⟩
  · obtain ⟨D, h1, h2⟩ := h.sound l hl; exact ⟨D, h1, ⟨h2.arr, h2.set, fun w hw => e D w (h2.ok w hw)⟩⟩
  · obtain ⟨l, h1, h2⟩ := h.full D hD; exact ⟨l, h1, ⟨h2.arr, h2.set, fun w hw => e D w (h2.ok w hw)⟩⟩

theorem exists_dict (Dc : Dict Y τ) (t : Finset ℕ) (h : ∀ x ∈ t, x ≤ Y + 1) : ∃ d, Dc.rep t d := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨_, Dc.nil_ok⟩
  | insert x s _ ih => obtain ⟨d, hd⟩ := ih fun y hy => h y (mem_insert_of_mem hy); exact ⟨_, (Dc.ins_ok hd x (h x (mem_insert_self _ _))).1⟩

/-- **The fields of the contracts `Scores` and `Planner` do not contradict each other**: for the scores from their definitions there is a plan for each block. Not shown here: any price (the lists of
`idealScores` are too long for the bound on `B` in `thm_cube_steps_text`, and the plan has no program). -/
theorem contracts_ok (c : Par) (hS : 1 ≤ c.S) (Q : ℕ) (Dc : Dict c.Y τ) : Nonempty (Planner c Q (idealScores c.S c.M c.Y τ) Dc 0) := by
  classical
  have key : ∀ (χ : Fin Q → ℕ) (a : Array (Option ℤ)) (k : ℕ), ∃ r : List (List (PWin Q (idealScores c.S c.M c.Y τ).σ1 (idealScores c.S c.M c.Y τ).σ2)) × Dc.δ,
      ∀ A, Small c.n c.U A → Cells c A a → 1 ≤ k →
        (∀ f, IsPlan (viewOf c.S c.M c.Y χ [blk c.M (pts c.n c.U A) k] (blk c.M (pts c.n c.U A) k) f) (idealScores c.S c.M c.Y τ) r.1) ∧
        Dc.rep (Hist.keys [blk c.M (pts c.n c.U A) k]) r.2 := fun χ a k => by
    by_cases h : ∃ A, Small c.n c.U A ∧ Cells c A a ∧ 1 ≤ k
    · obtain ⟨A, hA, ha, hk⟩ := h
      have hP := isPts_block hS hA hk
      obtain ⟨G, hG⟩ := exists_plan (τ := τ) (C := viewOf c.S c.M c.Y χ [blk c.M (pts c.n c.U A) k] (blk c.M (pts c.n c.U A) k) fun _ => 0) hS hP
      obtain ⟨d, hd⟩ := exists_dict Dc (Hist.keys [blk c.M (pts c.n c.U A) k]) fun x hx => by
        obtain ⟨P, hP', hx⟩ := mem_biUnion.1 hx
        rw [List.mem_toFinset, List.mem_singleton] at hP'; subst hP'
        obtain ⟨e, he, rfl⟩ := mem_image.1 hx; exact Nat.le_succ_of_le (hP.key e he).2
      refine ⟨(G, d), fun A' _ ha' _ => ?_⟩
      have e : pts c.n c.U A' = pts c.n c.U A := by
        have h1 : ∀ h, 1 ≤ h → h ≤ c.n → A' h = A h := fun h h1 h2 => (ha'.2 h h1 h2).symm.trans (ha.2 h h1 h2)
        unfold pts
        have h2 : ((Icc 1 c.n).filter fun h => (A' h).isSome) = (Icc 1 c.n).filter fun h => (A h).isSome :=
          filter_congr fun h hh => by rw [h1 h (mem_Icc.1 hh).1 (mem_Icc.1 hh).2]
        rw [h2]
        exact image_congr fun h hh => by have := mem_Icc.1 (mem_filter.1 (mem_coe.1 hh)).1; rw [h1 h this.1 this.2]
      rw [e]; exact ⟨fun f => plan_congr hG, hd⟩
    · exact ⟨([], Dc.nil), fun A h1 h2 h3 => absurd ⟨A, h1, h2, h3⟩ h⟩
  choose r hr using key
  exact ⟨⟨fun χ a k => pure (r χ a k), fun {χ A a k} hA ha k1 _ => ⟨(hr χ a k A hA ha k1).1, (hr χ a k A hA ha k1).2, le_rfl⟩⟩⟩

end RangeLIS.PaperText.Cube
