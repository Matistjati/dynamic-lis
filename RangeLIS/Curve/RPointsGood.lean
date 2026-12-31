import RangeLIS.Curve.RPoints

/-!
# R3, given columns: the theorems `manyPointsGood` and `pointsGood`

**Paper:** `lem:new-maxima`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat Rising Top Wins)
open RangeLIS.BelowHalf.Store (Splits)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (Cheap)

variable {σ : Type} {S : Shape} {M M' : Mat} {κ φ ρ k : ℕ} {top : Bool} {Q : Screen}

/-! ### The first list -/

/-- Increasing differences on a box of the matrix. -/
theorem rising_box {r₀ r₁ c₀ c₁ : ℤ} (hM : Rising S M) (hb : (⟨r₀, r₁, c₀, c₁⟩ : Box).In S) : Rising (full r₀ r₁ c₀ c₁) M := by
  refine rising_full.2 fun s t j k h1 h2 h3 h4 h5 h6 => ?_
  have f1 := hb.2 s k (by simp only [Box.Has]; omega)
  have f2 := hb.2 t j (by simp only [Box.Has]; omega)
  exact hM s t j k f1.1 h2 f2 h5 f1.2.2

/-- The problem of a subproblem. -/
def Job.prob (J : Job σ) (b G' : ℤ → ℤ) : Prob := ⟨J.r₀, J.r₁, J.c₀, J.c₁, b, G'⟩

theorem job_task {J : Job σ} {xs : List ℤ} {b G' : ℤ → ℤ} {d : ℕ} (hM : Rising S M) (hM' : Rising S M') (hJ : J.Good S M κ d b) (hG : Top J.shape b M' G')
    (hx : ∀ j ∈ xs, J.shape.Col j) (hs : xs.Pairwise (· ≤ ·)) : TaskIs M M' κ top (J.prob b G') (J.task xs) := by
  have box := hJ.box.1
  obtain ⟨I, h1, h2⟩ := hJ.old
  refine ⟨⟨box.1, box.2, rising_box hM hJ.box, rising_box hM' hJ.box, hG⟩, rfl, ⟨le_rfl, box.2, le_rfl⟩, fun j hj => col_full.1 (hx j hj), hs, ⟨le_rfl, box.1, le_rfl⟩,
    fun j q _ _ hq => (extreme_best hG hq).1, I, b, fun _ => 0, h1, h2, splits_one box.1 fun _ _ _ => rfl, fun p _ _ => rfl, fun j _ _ => ⟨fun p h3 h4 => ?_, fun p h3 h4 => ?_⟩⟩
  · simp only [Job.prob, Job.task] at h3 h4; omega
  · simp only [Job.prob, Job.task] at h3 h4; omega

/-! ### The search -/

/-- The price of `manyPointsT` on `a` boxes and `m` columns; `D` depths. -/
def pointsC (D a m k κ φ ρ : ℕ) : ℕ :=
  a + 1 + (D * (turnC D (a + 2 * m) m k (2 * (D * (a + 2 * m + 2 * φ)) + a) κ φ ρ + 3 * (a + 2 * m) + 3) + D * D * m + 1)

theorem manyPoints_spec (hQ : Q.Good S (fun p j => M' p j - M p j) κ φ ρ) (hk : Masks S k fun p j => M' p j - M p j) (hM : Rising S M) (hM' : Rising S M') {d : ℕ}
    {b G' : Job σ → ℤ → ℤ} {js : List (Job σ × List ℤ)} (ord : js.Pairwise fun x y => x.1.Before y.1)
    (hj : ∀ x ∈ js, x.1.Good S M κ d (b x.1) ∧ Top x.1.shape (b x.1) M' (G' x.1) ∧ (∀ j ∈ x.2, x.1.shape.Col j) ∧ x.2.Pairwise (· ≤ ·)) :
    List.Forall₂ (fun x A => List.Forall₂ ((x.1.prob (b x.1) (G' x.1)).Answer M' top) x.2 A) js (manyPointsT Q d top js).val ∧
      (manyPointsT Q d top js).cost ≤ pointsC (d + 1) js.length (js.map fun x => x.2.length).sum k κ φ ρ := by
  set m := (js.map fun x => x.2.length).sum with hm
  set Z := 2 * ((d + 1) * (js.length + 2 * m + 2 * φ)) + js.length with hZ
  have pow : (2 : ℤ) ^ (d + 1) = 2 * 2 ^ d := by ring
  have task := fun x hx => job_task (κ := κ) (top := top) hM hM' (hj x hx).1 (hj x hx).2.1 (hj x hx).2.2.1 (hj x hx).2.2.2
  have h0 : PInv S M M' κ top (d + 1) js.length m k Z (d + 1) (js.map fun j : Job σ × List ℤ => j.1.task j.2) := by
    refine ⟨fun v hv => ?_, List.pairwise_map.2 ord, fun v hv => ?_, fun v hv => ?_, by rw [List.length_map]; omega, le_of_eq ?_, ?_, ?_⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv
      exact ⟨_, task x hx, (hj x hx).1.box⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv
      have := (hj x hx).1.small.2
      simp only [Job.task]; omega
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv
      have := (hj x hx).1.small.1
      simp only [Job.task]; omega
    · rw [hm, total', List.map_map]; rfl
    · have : total' (fun v => v.old.length) (js.map fun j : Job σ × List ℤ => j.1.task j.2) = js.length := by
        rw [total', List.map_map]
        exact (List.sum_eq_card_nsmul _ 1 fun y hy => by obtain ⟨x, _, rfl⟩ := List.mem_map.1 hy; rfl).trans (by simp)
      omega
    · refine le_trans (le_of_eq (List.sum_eq_zero fun y hy => ?_)) (Nat.zero_le _)
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hy
      obtain ⟨x, _, rfl⟩ := List.mem_map.1 hv
      simp [Job.task, swing, headV, climb]
  have step := fun d' (L : List (Task σ)) (h : PInv S M M' κ top (d + 1) js.length m k Z (d' + 1) L) => points_step (Z := Z) hQ hk (by omega) h
  have ok := batch_ok (turn := tasksTurnT Q (d + 1) top) (glue := fun _ => appendL) (Ok := TaskOk M M' κ top) (Inv := PInv S M M' κ top (d + 1) js.length m k Z)
    (fun L h => by
      match L, h with
      | [], _ => rfl
      | v :: L, h =>
        obtain ⟨X, hX, -⟩ := h.is v List.mem_cons_self
        have h1 := h.short v List.mem_cons_self
        have h2 := hX.cols
        norm_num at h1; omega)
    (fun d' L _ h => ⟨(step d' L h).1.1.imp fun v t ht => by obtain ⟨P, hP⟩ := ht; exact hP.fits, (step d' L h).1.2⟩) _ _ h0
  have cost := batch_cost (turn := tasksTurnT Q (d + 1) top) (Inv := PInv S M M' κ top (d + 1) js.length m k Z)
    (fun d' L _ h => by obtain ⟨⟨-, h1⟩, ⟨h2, h3⟩, h4⟩ := step d' L h; exact ⟨⟨h2, h3, h4⟩, h1⟩) _ _ h0
  refine ⟨?_, ?_⟩
  · refine (forall₂_mem (List.forall₂_map_left_iff.1 ok)).imp fun x A h => ?_
    exact h.2 _ (task x h.1)
  · have e : (manyPointsT Q d top js).cost = js.length + 1 +
        (batchT (tasksTurnT Q (d + 1) top) (fun _ => appendL) (d + 1) (js.map fun j : Job σ × List ℤ => j.1.task j.2)).cost := rfl
    rw [e]
    exact Nat.add_le_add_left cost.2 _

/-! ### One price -/

def linesF (D κ : ℕ) : ℕ := D * (10 * κ + 32) + 4 * (D * D) + 1

def turnF (D κ : ℕ) : ℕ := linesF D κ + 8 * (κ + 1) + 40 * D + 2 * (κ + 11) + 8

def pointsF (D κ : ℕ) : ℕ := D * (turnF D κ + 9) + D * D + 3

theorem linesC_le {D N κ φ ρ T : ℕ} (h1 : N ≤ 2 * T) (h2 : φ ≤ T) (h3 : ρ ≤ T) (h4 : 1 ≤ T) : linesC D N κ φ ρ ≤ linesF D κ * T := by
  calc linesC D N κ φ ρ ≤ D * (2 * (κ * (2 * T + 2 * T + T) + T) + 6 * (2 * T + 2 * T) + 6 * T) + D * D * (2 * T + 2 * T) + T := by
        unfold linesC; gcongr; omega
    _ = linesF D κ * T := by unfold linesF; ring

theorem turnC_le {D N m k Z κ φ ρ T : ℕ} (h1 : N ≤ 2 * T) (h2 : φ ≤ T) (h3 : ρ ≤ T) (h4 : 1 ≤ T) (h5 : m ≤ T) (h6 : k ≤ T) (h7 : Z ≤ 2 * (D * (2 * T + 2 * T)) + T) :
    turnC D N m k Z κ φ ρ ≤ turnF D κ * T := by
  have := linesC_le (D := D) (κ := κ) h1 h2 h3 h4
  calc turnC D N m k Z κ φ ρ ≤ 2 * T + T + linesF D κ * T + (8 * T * (κ + 1) + 6 * (D * (2 * T + 2 * T)) + 2 * (2 * (D * (2 * T + 2 * T)) + T) + 2 * T + (κ + 11) * (2 * T) + T) := by
        unfold turnC; gcongr
    _ = turnF D κ * T := by unfold turnF; ring

theorem pointsC_le {D a m k κ φ ρ : ℕ} : pointsC D a m k κ φ ρ ≤ pointsF D κ * (a + m + k + φ + ρ + 1) := by
  generalize hT : a + m + k + φ + ρ + 1 = T
  have := turnC_le (D := D) (N := a + 2 * m) (m := m) (k := k) (Z := 2 * (D * (a + 2 * m + 2 * φ)) + a) (κ := κ) (φ := φ) (ρ := ρ) (T := T) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by gcongr <;> omega)
  calc pointsC D a m k κ φ ρ ≤ T + T + (D * (turnF D κ * T + 3 * (2 * T) + 3 * T) + D * D * T + T) := by
        unfold pointsC; gcongr <;> omega
    _ = pointsF D κ * T := by unfold pointsF; ring

theorem pointsF_mono {D D' κ : ℕ} (h : D ≤ D') : pointsF D κ ≤ pointsF D' κ := by unfold pointsF turnF linesF; gcongr

/-- **R3 on ordered boxes, given columns.** -/
def manyPointsGood : {P // ManyPointsGood P} := by
  obtain ⟨P, hP⟩ : Cheap fun n κ => pointsF (lg n + 2) κ := by unfold pointsF turnF linesF; cheap
  refine ⟨P, fun σ n κ φ ρ k d S M M' Q b G' js hd hM hM' hQ hk ord hj top => ?_⟩
  obtain ⟨h1, h2⟩ := manyPoints_spec (top := top) hQ hk hM hM' ord hj
  exact ⟨h1, h2.trans (pointsC_le.trans (Nat.mul_le_mul_right _ ((pointsF_mono (by omega)).trans (hP n κ))))⟩

/-! ### One problem, with a change of the weights -/

/-- The new matrix with the change of the weights in it: the weights stay `b`. -/
theorem top_shift {T : Shape} {b b' G' : ℤ → ℤ} (h : Top T b' M' G') : Top T b (fun p j => M' p j + (b' p - b p)) G' :=
  ⟨fun p j f => by have := h.le p j f; omega, fun j hj => by obtain ⟨p, f, e⟩ := h.hit j hj; exact ⟨p, f, by omega⟩⟩

theorem wins_shift {T : Shape} {b b' G' : ℤ → ℤ} {j : ℤ} : {p | Wins T b (fun p j => M' p j + (b' p - b p)) G' p j} = {p | Wins T b' M' G' p j} := by
  ext p; simp only [Set.mem_setOf_eq, Wins]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩

theorem rising_shift {T : Shape} (h : Rising T M') (w : ℤ → ℤ) : Rising T fun p j => M' p j + w p := fun s t j k h1 h2 h3 h4 h5 => by
  have := h s t j k h1 h2 h3 h4 h5; simp only; omega

theorem shift_change (b b' : ℤ → ℤ) (M M' : Mat) : (fun p j => (fun p j => M' p j + (b' p - b p)) p j - M p j) = change b b' M M' := by
  funext p j; simp only [change]; ring

theorem job_whole {X : Axes} {n : ℕ} (hX : X.Good n) {O : Solver σ} {I : σ → (ℤ → ℤ) → Prop} {s : σ} {b : ℤ → ℤ} (hO : O.Good X.shape M κ I) (hs : I s b) :
    (X.job O s).Good X.shape M κ X.d b :=
  ⟨box_full.2 ⟨⟨hX.rows.1, hX.cols.1⟩, ⟨le_rfl, le_rfl⟩, le_rfl, le_rfl⟩, ⟨hX.rows.2.2, hX.cols.2.2⟩, I, hO, hs⟩

/-- **R3, given columns.** -/
def pointsGood : {P // PointsGood P} := by
  obtain ⟨P₁, h₁⟩ := manyPointsGood
  obtain ⟨P, hP⟩ : Cheap fun n κ => 2 * P₁.unit n κ := by cheap
  have hP' : ∀ n κ, 2 * P₁.unit n κ ≤ P.unit n κ := hP
  refine ⟨P, fun σ n κ φ ρ k X O Q I M M' b b' G' s xs hX hO hs hM hM' hG hQ hk hx hxs top => ?_⟩
  have := h₁ σ n κ φ ρ k X.d X.shape M (fun p j => M' p j + (b' p - b p)) Q (fun _ => b) (fun _ => G') [(X.job O s, xs)] hX.depth hM (rising_shift hM' _)
    (by rw [shift_change]; exact hQ) (by rw [shift_change]; exact hk) (List.pairwise_singleton _ _)
    (fun x hx' => by obtain rfl := List.mem_singleton.1 hx'; exact ⟨job_whole hX hO hs, top_shift hG, hx, hxs⟩) top
  obtain ⟨h2, h3⟩ := this
  have e : (pointsT O Q X s top xs).val = (manyPointsT Q X.d top [(X.job O s, xs)]).val.headD [] := rfl
  have e' : (pointsT O Q X s top xs).cost = (manyPointsT Q X.d top [(X.job O s, xs)]).cost := rfl
  show List.Forall₂ _ xs (pointsT O Q X s top xs).val ∧ (pointsT O Q X s top xs).cost ≤ _
  rw [e, e']
  revert h2 h3
  generalize (manyPointsT Q X.d top [(X.job O s, xs)]) = R
  intro h2 h3
  refine ⟨?_, ?_⟩
  · match h : R.val, h2 with
    | [A], List.Forall₂.cons h4 _ =>
      refine h4.imp fun j a h => ⟨h.1, ?_⟩
      have := h.2
      rw [wins_shift] at this; exact this
  · refine h3.trans ?_
    simp only [List.length_singleton, List.map_cons, List.map_nil, List.sum_singleton]
    calc P₁.unit n κ * (1 + xs.length + k + φ + ρ + 1) ≤ P₁.unit n κ * (2 * (xs.length + k + φ + ρ + 1)) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * P₁.unit n κ * (xs.length + k + φ + ρ + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (hP' n κ)

end RangeLIS.Curve
