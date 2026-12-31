import RangeLIS.Curve.RRunsStep

/-!
# R3, all runs of the changes of the maxima: the theorems `manyRunsGood` and `runsGood`

**Paper:** `lem:new-maxima`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat Rising Top Wins Edit)
open RangeLIS.BelowHalf.Store (Splits)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (Cheap)

variable {σ : Type} {S : Shape} {M M' : Mat} {κ φ ρ k : ℕ} {Q : Screen}

/-- The price of `manyRunsT`, for each of `boxes + k + φ + ρ + 1`; `D` depths. -/
def runsF (D κ : ℕ) : ℕ := D * (9 * runF D κ + 30) + 9 * (D * D) + 9 * D + 5

theorem runsF_mono {D D' κ : ℕ} (h : D ≤ D') : runsF D κ ≤ runsF D' κ := by
  have := pointsF_mono (κ := κ) h
  unfold runsF runF; gcongr

/-- The work for one more box: `T` as in `runs_step`. -/
theorem manyRuns_spec (hQ : Q.Good S (fun p j => M' p j - M p j) κ φ ρ) (hP : Path S k M M') {d : ℕ} {b G G' : Job σ → ℤ → ℤ} {js : List (Job σ)}
    (ord : js.Pairwise fun J J' => J.Before J' ∧ J.id ≠ J'.id) (hj : ∀ J ∈ js, JobIs S M M' κ d b G G' J) :
    List.Forall₂ (fun J R => Runs (fun j => G' J j - G J j) J.c₀ J.c₁ R) js (manyRunsT Q d js).val ∧
      tot (manyRunsT Q d js).val ≤ js.length + 2 * k * min 2 js.length ∧ (manyRunsT Q d js).cost ≤ runsF (d + 1) κ * (js.length + k + φ + ρ + 1) := by
  have vary_ := jobs_vary hP (ord.imp fun h => h.1) (fun J hJ => (hj J hJ).good.box) (fun J hJ => (hj J hJ).old) (fun J hJ => (hj J hJ).new)
  have v4 : 2 * k * min 2 js.length ≤ 4 * k := by have := Nat.mul_le_mul_left (2 * k) (min_le_left 2 js.length); omega
  generalize 2 * k * min 2 js.length = V at vary_ v4 ⊢
  have hin : ∀ J ∈ js, J.r₀ ≤ J.r₁ ∧ J.c₀ ≤ J.c₁ := fun J hJ => (hj J hJ).good.box.1
  have h0 : RInv S M M' κ d b G G' js.length V φ (d + 1) (js.map fun J : Job σ => (⟨J, J.c₀, J.c₁⟩ : Span σ)) := by
    refine ⟨fun t ht => ?_, List.pairwise_map.2 (ord.imp fun h => Or.inr h), fun t ht => ?_, by rw [List.length_map]; omega, ?_⟩
    · obtain ⟨J, hJ, rfl⟩ := List.mem_map.1 ht
      exact ⟨⟨(hin J hJ).1, le_rfl, (hin J hJ).2, le_rfl⟩, hj J hJ⟩
    · obtain ⟨J, hJ, rfl⟩ := List.mem_map.1 ht
      have := (hj J hJ).good.small.2
      have pow : (2 : ℤ) ^ (d + 1) = 2 * 2 ^ d := by ring
      simp only; omega
    · refine le_trans (le_of_eq ?_) vary_
      unfold spanSum jobSum
      rw [List.map_map]; rfl
  have step := fun d' (L : List (Span σ)) (h : RInv S M M' κ d b G G' js.length V φ (d' + 1) L) =>
    runs_step hQ hP.masks hP.rising.1 hP.rising.2 h (T := js.length + (4 * φ + 2 * V) + k + φ + ρ + 1) le_rfl
  have ok := batch_ok (turn := runsTurnT Q d) (glue := fun _ => appendL) (Ok := SpanOk G G') (Inv := RInv S M M' κ d b G G' js.length V φ)
    (fun L h => by
      match L, h with
      | [], _ => rfl
      | v :: L, h =>
        have h1 := h.short v List.mem_cons_self
        have h2 := (h.is v List.mem_cons_self).1
        unfold Span.In at h2
        norm_num at h1; omega)
    (fun d' L _ h => ⟨(forall₂_mem (step d' L h).1.1).imp fun v t ht => ht.2.fits hP.rising.1 hP.rising.2 (h.is v ht.1), (step d' L h).1.2⟩) _ _ h0
  have cost := batch_cost (turn := runsTurnT Q d) (Inv := RInv S M M' κ d b G G' js.length V φ)
    (fun d' L _ h => by obtain ⟨⟨-, h1⟩, ⟨h2, h3⟩, h4⟩ := step d' L h; exact ⟨⟨h2, h3, h4⟩, h1⟩) _ _ h0
  have ev : (manyRunsT Q d js).val = (traverseL mergeT (batchT (runsTurnT Q d) (fun _ => appendL) (d + 1) (js.map fun J : Job σ => (⟨J, J.c₀, J.c₁⟩ : Span σ))).val).val := rfl
  have ec : (manyRunsT Q d js).cost = js.length + 1 + ((batchT (runsTurnT Q d) (fun _ => appendL) (d + 1) (js.map fun J : Job σ => (⟨J, J.c₀, J.c₁⟩ : Span σ))).cost +
    (traverseL mergeT (batchT (runsTurnT Q d) (fun _ => appendL) (d + 1) (js.map fun J : Job σ => (⟨J, J.c₀, J.c₁⟩ : Span σ))).val).cost) := rfl
  rw [ev, ec]
  generalize (batchT (runsTurnT Q d) (fun _ => appendL) (d + 1) (js.map fun J : Job σ => (⟨J, J.c₀, J.c₁⟩ : Span σ))) = B at ok cost ⊢
  have ok' := List.forall₂_map_left_iff.1 ok
  have runs : List.Forall₂ (fun J R => Runs (fun j => G' J j - G J j) J.c₀ J.c₁ R) js (B.val.map fun P => (mergeT P).val) :=
    List.forall₂_map_right_iff.2 (ok'.imp fun J P h => (mergeT_spec _ rfl h).1)
  rw [val_traverseL]
  refine ⟨runs, ?_, ?_⟩
  · have key : ∀ {js : List (Job σ)} {R : List (List Piece)}, (∀ J ∈ js, J.c₀ ≤ J.c₁) → List.Forall₂ (fun J R => Runs (fun j => G' J j - G J j) J.c₀ J.c₁ R) js R →
        tot R ≤ js.length + jobSum (fun J j => G' J j - G J j) js := by
      intro js R hin h
      induction h with
      | nil => simp [tot]
      | @cons J R js Rs h _ ih =>
        have ih := ih fun J hJ => hin J (List.mem_cons_of_mem _ hJ)
        have := runs_length (hin J List.mem_cons_self) h
        simp only [tot, jobSum, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢; omega
    have := key (fun J hJ => (hin J hJ).2) runs
    omega
  · obtain ⟨c1, c2⟩ := cost
    have c3 : (traverseL mergeT B.val).cost ≤ tot B.val + 2 * B.val.length + 1 := by
      rw [cost_traverseL]
      have : ∀ A : List (List Piece), (∀ P ∈ A, (mergeT P).cost ≤ P.length + 1) → (A.map fun P => (mergeT P).cost).sum ≤ tot A + A.length := by
        intro A h
        induction A with
        | nil => simp [tot]
        | cons P A ih =>
          have ih := ih fun P hP => h P (List.mem_cons_of_mem _ hP)
          have := h P List.mem_cons_self
          simp only [tot, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢; omega
      have := this B.val fun P hP => by obtain ⟨J, -, h⟩ := mem_forall₂ ok' hP; exact (mergeT_spec _ rfl h).2.1
      omega
    have hlen := ok'.length_eq
    generalize hT : js.length + k + φ + ρ + 1 = T
    have hN : js.length + (4 * φ + 2 * V) + k + φ + ρ + 1 ≤ 9 * T := by omega
    generalize js.length + (4 * φ + 2 * V) + k + φ + ρ + 1 = N at c1 c2 hN
    have m1 : (d + 1) * N ≤ (d + 1) * (9 * T) := Nat.mul_le_mul_left _ hN
    have m2 : (d + 1) * (runF (d + 1) κ * N + 3 * N + 3) + (d + 1) * (d + 1) * N + 1 ≤ (d + 1) * (runF (d + 1) κ * (9 * T) + 3 * (9 * T) + 3 * T) + (d + 1) * (d + 1) * (9 * T) + T := by
      gcongr <;> omega
    have m3 : runsF (d + 1) κ * T = (d + 1) * (runF (d + 1) κ * (9 * T) + 3 * (9 * T) + 3 * T) + (d + 1) * (d + 1) * (9 * T) + T + (d + 1) * (9 * T) + 4 * T := by unfold runsF; ring
    rw [m3]; omega

/-- **R3 on ordered boxes, all runs of the changes of the maxima.** -/
def manyRunsGood : {P // ManyRunsGood P} := by
  obtain ⟨P, hP⟩ : Cheap fun n κ => runsF (lg n + 2) κ := by unfold runsF runF pointsF turnF linesF; cheap
  refine ⟨P, fun σ n κ φ ρ k d S M M' Q b G G' js hd hQ hPa ord hj => ?_⟩
  obtain ⟨h1, h2, h3⟩ := manyRuns_spec hQ hPa ord fun J hJ => ⟨(hj J hJ).1, (hj J hJ).2.1, (hj J hJ).2.2⟩
  refine ⟨h1, h2.trans ?_, h3.trans (Nat.mul_le_mul_right _ ((runsF_mono (by omega)).trans (hP n κ)))⟩
  have := Nat.mul_le_mul_left (2 * k) (min_le_left 2 js.length); omega

/-! ### One problem, with a change of the weights -/

/-- A common change of the weights is a change of the matrix: the sequence of weighted matrices, without the old weights. -/
theorem Path.unweighted {T : Shape} {k : ℕ} {N N' : Mat} (h : Path T k N N') (w : ℤ → ℤ) : Path T k (fun p j => N p j + w p) fun p j => N' p j + w p := by
  induction h with
  | refl h => exact .refl (rising_shift h w)
  | step _ h r ih =>
    refine .step ih ?_ (rising_shift r w)
    have := h.sub (N := fun p _ => -w p)
    simpa only [sub_neg_eq_add] using this

theorem runsT_eq (O : Solver σ) (Q : Screen) (X : Axes) (s : σ) :
    (runsT O Q X s).val = (manyRunsT Q X.d [X.job O s]).val.headD [] ∧ (runsT O Q X s).cost = (manyRunsT Q X.d [X.job O s]).cost := by
  simp only [runsT, val_bind, cost_bind, val_pure, cost_pure, Nat.add_zero, and_self]

theorem runsT_spec {n : ℕ} {X : Axes} {O : Solver σ} {I : σ → (ℤ → ℤ) → Prop} {b b' G G' : ℤ → ℤ} {s : σ} (hX : X.Good n) (hO : O.Good X.shape M κ I) (hs : I s b)
    (hG : Top X.shape b M G) (hG' : Top X.shape b' M' G') (hQ : Q.Good X.shape (change b b' M M') κ φ ρ) (hPa : Path X.shape k (weighted b M) (weighted b' M')) :
    Runs (fun j => G' j - G j) X.c₀ X.c₁ (runsT O Q X s).val ∧ (runsT O Q X s).val.length ≤ 2 * k + 1 ∧
      (runsT O Q X s).cost ≤ runsF (X.d + 1) κ * (1 + k + φ + ρ + 1) := by
  have path : Path X.shape k M fun p j => M' p j + (b' p - b p) := by
    have := hPa.unweighted fun p => -b p
    have e1 : (fun p j => weighted b M p j + -b p) = M := by funext p j; simp only [weighted]; ring
    have e2 : (fun p j => weighted b' M' p j + -b p) = fun p j => M' p j + (b' p - b p) := by funext p j; simp only [weighted]; ring
    rw [e1, e2] at this; exact this
  have ji : JobIs X.shape M (fun p j => M' p j + (b' p - b p)) κ X.d (fun _ => b) (fun _ => G) (fun _ => G') (X.job O s) := ⟨job_whole hX hO hs, hG, top_shift hG'⟩
  rw [← shift_change] at hQ
  obtain ⟨h1, h2, h3⟩ := manyRuns_spec (js := [X.job O s]) hQ path (List.pairwise_singleton _ _) fun J hJ => by rw [List.mem_singleton.1 hJ]; exact ji
  rw [(runsT_eq O Q X s).1, (runsT_eq O Q X s).2]
  generalize manyRunsT Q X.d [X.job O s] = R at h1 h2 h3 ⊢
  refine ⟨?_, ?_, h3⟩
  · revert h1
    generalize R.val = L
    intro h1
    cases h1 with
    | cons h4 h5 => exact h4
  · have : (R.val.headD []).length ≤ tot R.val := by
      cases R.val with
      | nil => simp
      | cons A Rs => simp [tot]
    have m : min 2 [X.job O s].length = 1 := rfl
    rw [m] at h2
    simp only [List.length_singleton] at h2; omega

/-- **R3, all runs of the change of the maximum.** -/
def runsGood : {P // RunsGood P} := by
  obtain ⟨P, hP⟩ : Cheap fun n κ => 2 * runsF (lg n + 2) κ := by unfold runsF runF pointsF turnF linesF; cheap
  refine ⟨P, fun σ n κ φ ρ k X O Q I M M' b b' G G' s hX hO hs hG hG' hQ hPa => ?_⟩
  obtain ⟨h1, h2, h3⟩ := runsT_spec hX hO hs hG hG' hQ hPa
  have m := (runsF_mono (κ := κ) (by have := hX.depth; omega : X.d + 1 ≤ lg n + 2))
  have hP' : 2 * runsF (lg n + 2) κ ≤ P.unit n κ := hP n κ
  refine ⟨h1, h2, h3.trans ?_⟩
  calc runsF (X.d + 1) κ * (1 + k + φ + ρ + 1) ≤ runsF (lg n + 2) κ * (2 * (k + φ + ρ + 1)) := Nat.mul_le_mul m (by omega)
    _ = 2 * runsF (lg n + 2) κ * (k + φ + ρ + 1) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hP'

end RangeLIS.Curve
