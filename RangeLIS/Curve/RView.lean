import RangeLIS.Curve.RRunsGood

/-!
# R4, the second view: the transposed old maximum, and the sequence of its changes

**Paper:** `lem:renew`.

* `second_view`: "Since `h ≥ b` and `h(p) + M(p, j) ≤ G(j)`, `G(j) = max_p (h(p) + M(p, j))`. Every ordinary winner also attains here. A second old live maximum uses matrix `Mᵀ`, weights `-G`, maxima `-h`, slack identically zero, and witness at `j` equal to the old least ordinary winner at `j`."
* `weighted_path`: the signed intervals of the change of the weights are steps of the weighted matrix, "site stripes to the matrix comparison".
* `turned_path`: "Through all transposed matrix steps hold `-G` fixed, then apply those shifts. The hypothesis for R3 holds".  Here every step of the matrix or of the weights gives two steps of the transposed weighted matrix, one for the change of `G` (one interval) and one for the mask; so there are `2 (k + h)`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open RangeLIS.BelowHalf.Meet (Shape Mat Rising Boxed Edit Top Wins Sits Grows grows_edit grows_weight)
open RangeLIS.BelowHalf (Dual.sign Dual.exists_top)

variable {r₀ r₁ c₀ c₁ : ℤ} {M M' : Mat} {b G G' : ℤ → ℤ}

/-- **The second old live maximum.**  `h p = G (u p) - M p (u p)` is the least value of `G - M p ·`. -/
theorem second_view (hr : r₀ ≤ r₁) (hc : c₀ ≤ c₁) (hG : Top (full r₀ r₁ c₀ c₁) b M G) {u : ℤ → ℤ} (hu : ∀ p, r₀ ≤ p → p ≤ r₁ → Sits (full r₀ r₁ c₀ c₁) M G p (u p)) :
    Top (full c₀ c₁ r₀ r₁) (fun j => -G j) (flip M) (fun p => -(G (u p) - M p (u p))) ∧
      ∀ p j, Wins (full r₀ r₁ c₀ c₁) b M G p j → Sits (full c₀ c₁ r₀ r₁) (flip M) (fun p => -(G (u p) - M p (u p))) j p := by
  have low : ∀ p j, r₀ ≤ p → p ≤ r₁ → c₀ ≤ j → j ≤ c₁ → G (u p) - M p (u p) ≤ G j - M p j := fun p j h1 h2 h3 h4 => (hu p h1 h2).2 j (feas_full.2 ⟨⟨h1, h2⟩, h3, h4⟩)
  refine ⟨⟨fun j p f => ?_, fun p hp => ?_⟩, fun p j w => ?_⟩
  · obtain ⟨f1, f2⟩ := feas_full.1 f
    have := low p j f2.1 f2.2 f1.1 f1.2
    simp only [flip]; omega
  · obtain ⟨h1, h2⟩ := col_full.1 hp
    obtain ⟨-, f⟩ := feas_full.1 (hu p h1 h2).1
    exact ⟨u p, feas_full.2 ⟨f, h1, h2⟩, by simp only [flip]; ring⟩
  · obtain ⟨f1, f2⟩ := feas_full.1 w.1
    refine ⟨feas_full.2 ⟨f2, f1⟩, fun q f => ?_⟩
    obtain ⟨-, f3⟩ := feas_full.1 f
    have a1 := low q j f3.1 f3.2 f2.1 f2.2
    have a2 := hG.le p (u p) (hu p f1.1 f1.2).1
    have a3 := w.2
    simp only [flip]; omega

/-! ### Steps -/

theorem rising_flip (h : Rising (full r₀ r₁ c₀ c₁) M) : Rising (full c₀ c₁ r₀ r₁) (flip M) := rising_full.2 fun s t j k h1 h2 h3 h4 h5 h6 => by
  have := rising_full.1 h j k s t h4 h5 h6 h1 h2 h3
  simp only [flip]; omega

theorem OneStep.flip (h : OneStep (full r₀ r₁ c₀ c₁) M M') : OneStep (full c₀ c₁ r₀ r₁) (Curve.flip M) (Curve.flip M') := by
  have key : ∀ {N N' : Mat} {A : ℤ → ℤ → Prop}, Edit (full r₀ r₁ c₀ c₁) N N' A → Edit (full c₀ c₁ r₀ r₁) (Curve.flip N) (Curve.flip N') fun j p => A p j := fun {N N' A} h =>
    ⟨fun j p a => feas_full.2 (feas_full.1 (h.sub p j a)).symm, fun s t j k z x h1 h2 h3 h4 h5 h6 => h.box j k s t x z h1 h2 h5 h6 h3 h4, fun j p a => h.gain p j a,
      fun j p f a => h.same p j (feas_full.2 (feas_full.1 f).symm) a⟩
  obtain ⟨A, h | h⟩ := h
  exacts [⟨_, Or.inl (key h)⟩, ⟨_, Or.inr (key h)⟩]

/-- A step of the matrix is a step of the weighted matrix. -/
theorem OneStep.weigh {S : Shape} (h : OneStep S M M') (b : ℤ → ℤ) : OneStep S (weighted b M) (weighted b M') := by
  have := h.sub (N := fun p _ => -b p)
  have e : ∀ N : Mat, (fun p j => N p j - -b p) = weighted b N := fun N => by funext p j; simp only [weighted]; ring
  rwa [e, e] at this

theorem rising_weigh {S : Shape} (h : Rising S M) (b : ℤ → ℤ) : Rising S (weighted b M) := by
  have := rising_shift h b
  have e : (fun p j => M p j + b p) = weighted b M := by funext p j; simp only [weighted]; ring
  rwa [e] at this

/-- **A change by one on an interval of the weights is a step of the weighted matrix.** -/
theorem OneStep.stripe {b' : ℤ → ℤ} {P : ℤ → Prop} (hP : ∀ x y z, P x → P z → x ≤ y → y ≤ z → P y) (up : Bool)
    (h : ∀ p, r₀ ≤ p → p ≤ r₁ → (P p → b' p = b p + Dual.sign up) ∧ (¬ P p → b' p = b p)) : OneStep (full r₀ r₁ c₀ c₁) (weighted b M) (weighted b' M) := by
  refine .of (A := fun p j => (full r₀ r₁ c₀ c₁).Feas p j ∧ P p) (fun s t j k z x h1 h2 h3 h4 h5 h6 => ⟨feas_full.2 ?_, hP s z t h1.2 h2.2 h3 h4⟩) (fun p j a => a.1) up fun p j f => ?_
  · have a1 := feas_full.1 h1.1
    have a2 := feas_full.1 h2.1
    omega
  · obtain ⟨f1, -⟩ := feas_full.1 f
    refine ⟨fun a => ?_, fun a => ?_⟩
    · have := (h p f1.1 f1.2).1 a.2; simp only [weighted]; omega
    · have := (h p f1.1 f1.2).2 fun c => a ⟨f, c⟩; simp only [weighted]; omega

theorem Path.trans {S : Shape} {k l : ℕ} {M₀ M₁ M₂ : Mat} (h : Path S k M₀ M₁) (h' : Path S l M₁ M₂) : Path S (k + l) M₀ M₂ := by
  induction h' with
  | refl _ => exact h
  | step _ s r ih => exact .step (ih h) s r

theorem total_cons (w : Bool × ℤ × ℤ) (ws : List (Bool × ℤ × ℤ)) (p : ℤ) : total (w :: ws) p = (if w.2.1 ≤ p ∧ p ≤ w.2.2 then Dual.sign w.1 else 0) + total ws p := by
  simp only [total, List.map_cons, List.sum_cons]

/-- Every signed interval of `ws` is one step. -/
theorem weights_path (hM : Rising (full r₀ r₁ c₀ c₁) M) : ∀ (ws : List (Bool × ℤ × ℤ)) (b : ℤ → ℤ),
    Path (full r₀ r₁ c₀ c₁) ws.length (weighted b M) (weighted (fun p => b p + total ws p) M)
  | [], b => by
    have : (fun p => b p + total [] p) = b := by funext p; simp [total]
    rw [this]; exact .refl (rising_weigh hM b)
  | w :: ws, b => by
    have one : Path (full r₀ r₁ c₀ c₁) 1 (weighted b M) (weighted (fun p => b p + if w.2.1 ≤ p ∧ p ≤ w.2.2 then Dual.sign w.1 else 0) M) := by
      refine .step (.refl (rising_weigh hM b)) (.stripe (P := fun p => w.2.1 ≤ p ∧ p ≤ w.2.2) (fun x y z h1 h2 h3 h4 => by omega) w.1 fun p _ _ => ⟨fun h => ?_, fun h => ?_⟩) (rising_weigh hM _)
      · simp only [ite_eq_left h]
      · simp only [ite_eq_right h, add_zero]
    have := one.trans (weights_path hM ws _)
    have e : (fun p => b p + total (w :: ws) p) = fun p => (b p + if w.2.1 ≤ p ∧ p ≤ w.2.2 then Dual.sign w.1 else 0) + total ws p := by funext p; rw [total_cons]; ring
    rw [e, List.length_cons, Nat.add_comm]; exact this

theorem Path.weigh {S : Shape} {k : ℕ} (h : Path S k M M') (b : ℤ → ℤ) : Path S k (weighted b M) (weighted b M') := by
  induction h with
  | refl h => exact .refl (rising_weigh h b)
  | step _ s r ih => exact .step ih (s.weigh b) (rising_weigh r b)

/-- **The sequence of the weighted entries**: first the steps of the matrix, then the intervals of the weights. -/
theorem weighted_path {k : ℕ} (h : Path (full r₀ r₁ c₀ c₁) k M M') (b : ℤ → ℤ) (ws : List (Bool × ℤ × ℤ)) :
    Path (full r₀ r₁ c₀ c₁) (k + ws.length) (weighted b M) (weighted (fun p => b p + total ws p) M') := (h.weigh b).trans (weights_path h.rising.2 ws b)

/-! ### The transposed sequence -/

/-- If the maximum changes by one on an interval, its negative is a changed weight of the transpose. -/
theorem turned_stripe {P : ℤ → Prop} (hP : ∀ x y z, P x → P z → x ≤ y → y ≤ z → P y) (N : Mat)
    (h : Grows (full r₀ r₁ c₀ c₁) G G' P ∨ Grows (full r₀ r₁ c₀ c₁) G' G P) : OneStep (full c₀ c₁ r₀ r₁) (weighted (fun j => -G j) N) (weighted (fun j => -G' j) N) := by
  rcases h with h | h
  · refine .stripe hP false fun j h1 h2 => ?_
    have := h j (col_full.2 ⟨h1, h2⟩)
    exact ⟨fun a => by have := this.1 a; simp only [Dual.sign, Bool.false_eq_true, ↓reduceIte]; omega, fun a => by have := this.2 a; omega⟩
  · refine .stripe hP true fun j h1 h2 => ?_
    have := h j (col_full.2 ⟨h1, h2⟩)
    exact ⟨fun a => by have := this.1 a; simp only [Dual.sign, ↓reduceIte]; omega, fun a => by have := this.2 a; omega⟩

/-- Equal functions on the columns, and equal elsewhere by choice. -/
theorem top_eq {S : Shape} {M : Mat} (h : Top S b M G) (h' : Top S b M G') (off : ∀ j, ¬ S.Col j → G' j = G j) : G' = G := by
  funext j
  by_cases hj : S.Col j
  · obtain ⟨p, f, e⟩ := h.hit j hj
    obtain ⟨q, f', e'⟩ := h'.hit j hj
    have := h.le q j f'
    have := h'.le p j f
    omega
  · exact off j hj

/-- A maximum with prescribed values off the columns. -/
theorem exists_top_off (hr : r₀ ≤ r₁) (hc : c₀ ≤ c₁) (b : ℤ → ℤ) (M : Mat) (G₀ : ℤ → ℤ) :
    ∃ G, Top (full r₀ r₁ c₀ c₁) b M G ∧ ∀ j, ¬ (full r₀ r₁ c₀ c₁).Col j → G j = G₀ j := by
  classical
  obtain ⟨G, h⟩ := Dual.exists_top (S := full r₀ r₁ c₀ c₁) (full_good hc) (by simp only [full]; omega) b M
  refine ⟨fun j => if (full r₀ r₁ c₀ c₁).Col j then G j else G₀ j, ⟨fun p j f => ?_, fun j hj => ?_⟩, fun j hj => ite_eq_right hj⟩
  · have : (full r₀ r₁ c₀ c₁).Col j := col_full.2 (feas_full.1 f).2
    simp only [ite_eq_left this]; exact h.le p j f
  · obtain ⟨p, f, e⟩ := h.hit j hj
    exact ⟨p, f, by simp only [ite_eq_left hj]; exact e⟩

theorem turned_matrix (hr : r₀ ≤ r₁) (hc : c₀ ≤ c₁) {k : ℕ} (h : Path (full r₀ r₁ c₀ c₁) k M M') (hG : Top (full r₀ r₁ c₀ c₁) b M G) {G' : ℤ → ℤ}
    (hG' : Top (full r₀ r₁ c₀ c₁) b M' G') (off : ∀ j, ¬ (full r₀ r₁ c₀ c₁).Col j → G' j = G j) :
    Path (full c₀ c₁ r₀ r₁) (2 * k) (weighted (fun j => -G j) (flip M)) (weighted (fun j => -G' j) (flip M')) := by
  induction h generalizing G' with
  | refl h => rw [top_eq hG hG' off]; exact .refl (rising_weigh (rising_flip h) _)
  | @step k M M₁ M₂ hP s r ih =>
    obtain ⟨G₁, h1, h2⟩ := exists_top_off hr hc b M₁ G
    have ih := ih hG h1 h2
    have hl : (full r₀ r₁ c₀ c₁).lo ≤ (full r₀ r₁ c₀ c₁).hi := by simp only [full]; omega
    have g : ∃ l e : ℤ, Grows (full r₀ r₁ c₀ c₁) G₁ G' (fun x => l ≤ x ∧ x < e) ∨ Grows (full r₀ r₁ c₀ c₁) G' G₁ (fun x => l ≤ x ∧ x < e) := by
      obtain ⟨A, s | s⟩ := s
      · obtain ⟨l, e, g⟩ := grows_edit (full_good hc) hl s r h1 hG'; exact ⟨l, e, Or.inl g⟩
      · obtain ⟨l, e, g⟩ := grows_edit (full_good hc) hl s hP.rising.2 hG' h1; exact ⟨l, e, Or.inr g⟩
    obtain ⟨l, e, g⟩ := g
    exact .step (.step ih (turned_stripe (fun x y z h1 h2 h3 h4 => by omega) _ g) (rising_weigh (rising_flip hP.rising.2) _)) (s.flip.weigh _) (rising_weigh (rising_flip r) _)

theorem turned_weights (hr : r₀ ≤ r₁) (hc : c₀ ≤ c₁) (hM : Rising (full r₀ r₁ c₀ c₁) M) : ∀ (ws : List (Bool × ℤ × ℤ)) (b G G' : ℤ → ℤ), Top (full r₀ r₁ c₀ c₁) b M G →
    Top (full r₀ r₁ c₀ c₁) (fun p => b p + total ws p) M G' → (∀ j, ¬ (full r₀ r₁ c₀ c₁).Col j → G' j = G j) →
    Path (full c₀ c₁ r₀ r₁) ws.length (weighted (fun j => -G j) (flip M)) (weighted (fun j => -G' j) (flip M))
  | [], b, G, G', hG, hG', off => by
    have : (fun p => b p + total [] p) = b := by funext p; simp [total]
    rw [this] at hG'
    rw [top_eq hG hG' off]; exact .refl (rising_weigh (rising_flip hM) _)
  | w :: ws, b, G, G', hG, hG', off => by
    obtain ⟨G₁, h1, h2⟩ := exists_top_off hr hc (fun p => b p + if w.2.1 ≤ p ∧ p ≤ w.2.2 then Dual.sign w.1 else 0) M G
    have e : (fun p => b p + total (w :: ws) p) = fun p => (b p + if w.2.1 ≤ p ∧ p ≤ w.2.2 then Dual.sign w.1 else 0) + total ws p := by funext p; rw [total_cons]; ring
    rw [e] at hG'
    have rest := turned_weights hr hc hM ws _ G₁ G' h1 hG' fun j hj => (off j hj).trans (h2 j hj).symm
    have g : ∃ l e : ℤ, Grows (full r₀ r₁ c₀ c₁) G G₁ (fun x => l ≤ x ∧ x < e) ∨ Grows (full r₀ r₁ c₀ c₁) G₁ G (fun x => l ≤ x ∧ x < e) := by
      obtain ⟨up, v, z⟩ := w
      cases up
      · have : b = fun p => if v ≤ p ∧ p < z + 1 then (b p + if v ≤ p ∧ p ≤ z then Dual.sign false else 0) + 1 else (b p + if v ≤ p ∧ p ≤ z then Dual.sign false else 0) := by
          funext p; simp only [Dual.sign, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> omega
        rw [this] at hG
        obtain ⟨l, e, g⟩ := grows_weight (full_good hc) hM h1 hG; exact ⟨l, e, Or.inr g⟩
      · have : (fun p => b p + if v ≤ p ∧ p ≤ z then Dual.sign true else 0) = fun p => if v ≤ p ∧ p < z + 1 then b p + 1 else b p := by
          funext p; simp only [Dual.sign, ↓reduceIte]; split_ifs <;> omega
        simp only at h1
        rw [this] at h1
        obtain ⟨l, e, g⟩ := grows_weight (full_good hc) hM hG h1; exact ⟨l, e, Or.inl g⟩
    obtain ⟨l, e, g⟩ := g
    have one : Path (full c₀ c₁ r₀ r₁) 1 (weighted (fun j => -G j) (flip M)) (weighted (fun j => -G₁ j) (flip M)) :=
      .step (.refl (rising_weigh (rising_flip hM) _)) (turned_stripe (fun x y z h1 h2 h3 h4 => by omega) _ g) (rising_weigh (rising_flip hM) _)
    rw [List.length_cons, Nat.add_comm]; exact one.trans rest

/-- **"The hypothesis for R3 holds"** on the transpose, with `2 (k + h)` steps. -/
theorem turned_path (hr : r₀ ≤ r₁) (hc : c₀ ≤ c₁) {k : ℕ} (h : Path (full r₀ r₁ c₀ c₁) k M M') (ws : List (Bool × ℤ × ℤ)) (hG : Top (full r₀ r₁ c₀ c₁) b M G)
    (hG' : Top (full r₀ r₁ c₀ c₁) (fun p => b p + total ws p) M' G') (off : ∀ j, ¬ (full r₀ r₁ c₀ c₁).Col j → G' j = G j) :
    ∃ K, K ≤ 2 * (k + ws.length) ∧ Path (full c₀ c₁ r₀ r₁) K (weighted (fun j => -G j) (flip M)) (weighted (fun j => -G' j) (flip M')) := by
  obtain ⟨G₁, h1, h2⟩ := exists_top_off hr hc b M' G
  exact ⟨_, by omega, (turned_matrix hr hc h hG h1 h2).trans (turned_weights hr hc h.rising.2 ws b G₁ G' h1 hG' fun j hj => (off j hj).trans (h2 j hj).symm)⟩

end RangeLIS.Curve
