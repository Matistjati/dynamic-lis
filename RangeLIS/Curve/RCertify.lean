import RangeLIS.Curve.RPointsGood

/-!
# R3, runs of the change of the maximum: the certificate, and the variation

**Paper:** `lem:new-maxima`.

* `certify`: "On success with overlapping hulls the constants coincide and the change is constant by testing each winner at the other date. On success with disjoint hulls the difference is … monotone. … Test equality at the ends."
* `jobs_vary`: "In an individual positive step the gain affects exactly the columns all of whose higher-state winners gain. … Thus the output change is a unit interval. … A given mask is partial on at most two of the boxes. Only there can it give internal variation of the output change, at most two in each."
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open RangeLIS.BelowHalf.Meet (Shape Mat Rising Boxed Edit Top Wins Grows grows_edit)
open RangeLIS.BelowHalf (Dual.sign Dual.exists_top)

variable {r₀ r₁ c₀ c₁ : ℤ} {M M' : Mat} {b G G' : ℤ → ℤ}

/-- **The certificate.**  `o₁, o₂` are the least old winners and `n₁, n₂` the least new winners at the ends of `x … y`. -/
theorem certify (hr : r₀ ≤ r₁) (hc : c₀ ≤ c₁) (hM : Rising (full r₀ r₁ c₀ c₁) M) (hM' : Rising (full r₀ r₁ c₀ c₁) M') (hG : Top (full r₀ r₁ c₀ c₁) b M G)
    (hG' : Top (full r₀ r₁ c₀ c₁) b M' G') {x y o₁ o₂ n₁ n₂ e e' : ℤ} (hx : c₀ ≤ x) (hxy : x ≤ y) (hy : y ≤ c₁)
    (ho₁ : Extreme false {p | Wins (full r₀ r₁ c₀ c₁) b M G p x} o₁) (ho₂ : Extreme false {p | Wins (full r₀ r₁ c₀ c₁) b M G p y} o₂)
    (hn₁ : Extreme false {p | Wins (full r₀ r₁ c₀ c₁) b M' G' p x} n₁) (hn₂ : Extreme false {p | Wins (full r₀ r₁ c₀ c₁) b M' G' p y} n₂)
    (old : ∀ p j, o₁ ≤ p → p ≤ o₂ → x ≤ j → j ≤ y → M' p j - M p j = e) (new : ∀ p j, n₁ ≤ p → p ≤ n₂ → x ≤ j → j ≤ y → M' p j - M p j = e')
    (ends : G' x - G x = G' y - G y) : ∀ j, x ≤ j → j ≤ y → G' j - G j = G' x - G x := by
  -- the least winners in between are in the hulls
  have ow : ∀ j, x ≤ j → j ≤ y → ∃ p, (o₁ ≤ p ∧ p ≤ o₂) ∧ (r₀ ≤ p ∧ p ≤ r₁) ∧ b p + M p j = G j := fun j h1 h2 => by
    obtain ⟨p, hp⟩ := exists_extreme hr hc hG false (j := j) (by omega)
    have := extreme_best hG hp
    exact ⟨p, ⟨extreme_up hc hM hG h1 ho₁ hp, extreme_up hc hM hG h2 hp ho₂⟩, this.1, this.2.1⟩
  have nw : ∀ j, x ≤ j → j ≤ y → ∃ p, (n₁ ≤ p ∧ p ≤ n₂) ∧ (r₀ ≤ p ∧ p ≤ r₁) ∧ b p + M' p j = G' j := fun j h1 h2 => by
    obtain ⟨p, hp⟩ := exists_extreme hr hc hG' false (j := j) (by omega)
    have := extreme_best hG' hp
    exact ⟨p, ⟨extreme_up hc hM' hG' h1 hn₁ hp, extreme_up hc hM' hG' h2 hp hn₂⟩, this.1, this.2.1⟩
  have le := fun p j (h1 : r₀ ≤ p ∧ p ≤ r₁) (h2 : c₀ ≤ j ∧ j ≤ c₁) => hG.le p j (feas_full.2 ⟨h1, h2⟩)
  have le' := fun p j (h1 : r₀ ≤ p ∧ p ≤ r₁) (h2 : c₀ ≤ j ∧ j ≤ c₁) => hG'.le p j (feas_full.2 ⟨h1, h2⟩)
  have rise := rising_full.1 hM
  by_cases meet : max o₁ n₁ ≤ min o₂ n₂
  · -- the hulls meet: both constants are the same
    have h1 := old (max o₁ n₁) x (le_max_left _ _) (by omega) le_rfl hxy
    have h2 := new (max o₁ n₁) x (le_max_right _ _) (by omega) le_rfl hxy
    have key : ∀ j, x ≤ j → j ≤ y → G' j - G j = e := fun j h3 h4 => by
      obtain ⟨p, p1, p2, p3⟩ := ow j h3 h4
      obtain ⟨q, q1, q2, q3⟩ := nw j h3 h4
      have := old p j p1.1 p1.2 h3 h4
      have := new q j q1.1 q1.2 h3 h4
      have := le q j q2 (by omega)
      have := le' p j p2 (by omega)
      omega
    intro j h3 h4
    rw [key j h3 h4, key x le_rfl hxy]
  · -- the hulls are disjoint: the change is monotone
    have cmp : ∀ j k, x ≤ j → j ≤ k → k ≤ y → (o₂ < n₁ → G' j - G j ≤ G' k - G k) ∧ (n₂ < o₁ → G' k - G k ≤ G' j - G j) := fun j k h1 h2 h3 => by
      constructor
      · intro lt
        obtain ⟨p, p1, p2, p3⟩ := ow k (by omega) h3
        obtain ⟨q, q1, q2, q3⟩ := nw j h1 (by omega)
        have := new q j q1.1 q1.2 h1 (by omega)
        have := new q k q1.1 q1.2 (by omega) h3
        have := le p j p2 (by omega)
        have := le' q k q2 (by omega)
        have := rise p q j k p2.1 (by omega) q2.2 (by omega) h2 (by omega)
        omega
      · intro lt
        obtain ⟨p, p1, p2, p3⟩ := ow j h1 (by omega)
        obtain ⟨q, q1, q2, q3⟩ := nw k (by omega) h3
        have := new q j q1.1 q1.2 h1 (by omega)
        have := new q k q1.1 q1.2 (by omega) h3
        have := le p k p2 (by omega)
        have := le' q j q2 (by omega)
        have := rise q p j k q2.1 (by omega) p2.2 (by omega) h2 (by omega)
        omega
    intro j h1 h2
    have a1 := cmp x j le_rfl h1 h2
    have a2 := cmp j y h1 h2 le_rfl
    have : o₂ < n₁ ∨ n₂ < o₁ := by
      have := extreme_up hc hM hG hxy ho₁ ho₂
      have := extreme_up hc hM' hG' hxy hn₁ hn₂
      omega
    rcases this with lt | lt
    · have := a1.1 lt; have := a2.1 lt; omega
    · have := a1.2 lt; have := a2.2 lt; omega

/-! ### One step, one box -/

/-- One more on a mask, seen on a box: the maximum changes on one interval of columns. -/
theorem edit_vary {S : Shape} {A : ℤ → ℤ → Prop} (hr : r₀ ≤ r₁) (hc : c₀ ≤ c₁) (box : (⟨r₀, r₁, c₀, c₁⟩ : Box).In S) (hE : Edit S M M' A) (hM' : Rising S M')
    (hG : Top (full r₀ r₁ c₀ c₁) b M G) (hG' : Top (full r₀ r₁ c₀ c₁) b M' G') :
    vary (fun j => G' j - G j) c₀ c₁ ≤ 2 ∧ (¬ Part A ⟨r₀, r₁, c₀, c₁⟩ → vary (fun j => G' j - G j) c₀ c₁ = 0) := by
  classical
  have hE' : Edit (full r₀ r₁ c₀ c₁) M M' fun p j => A p j ∧ (r₀ ≤ p ∧ p ≤ r₁) ∧ c₀ ≤ j ∧ j ≤ c₁ :=
    ⟨fun p j h => feas_full.2 h.2, fun s t j k z x h1 h2 h3 h4 h5 h6 => ⟨hE.box s t j k z x h1.1 h2.1 h3 h4 h5 h6, by omega⟩, fun p j h => hE.gain p j h.1,
      fun p j f h => hE.same p j (box.2 p j (feas_full.1 f)) fun a => h ⟨a, feas_full.1 f⟩⟩
  constructor
  · obtain ⟨l, r, h⟩ := grows_edit (full_good hc) (by simp only [full]; omega) hE' (rising_box hM' box) hG hG'
    rw [vary_congr (g := fun j => if l ≤ j ∧ j < r then 1 else 0)]
    · exact vary_indicator (P := fun j => l ≤ j ∧ j < r) 1 (by decide) (fun x y z h1 h2 h3 h4 => by omega) _ _
    · intro j h1 h2
      have := h j (col_full.2 ⟨h1, h2⟩)
      split_ifs with c
      · have := this.1 c; omega
      · have := this.2 c; omega
  · intro n
    rcases full_or_empty n with all | none
    · refine vary_const (c := 1) fun j h1 h2 => ?_
      obtain ⟨p, f, e⟩ := hG.hit j (col_full.2 ⟨h1, h2⟩)
      obtain ⟨q, f', e'⟩ := hG'.hit j (col_full.2 ⟨h1, h2⟩)
      have := hG.le q j f'
      have := hG'.le p j f
      have := hE.gain p j (all p j (feas_full.1 f))
      have := hE.gain q j (all q j (feas_full.1 f'))
      omega
    · refine vary_const (c := 0) fun j h1 h2 => ?_
      obtain ⟨p, f, e⟩ := hG.hit j (col_full.2 ⟨h1, h2⟩)
      obtain ⟨q, f', e'⟩ := hG'.hit j (col_full.2 ⟨h1, h2⟩)
      have := hG.le q j f'
      have := hG'.le p j f
      have := hE.same p j (box.2 p j (feas_full.1 f)) (none p j (feas_full.1 f))
      have := hE.same q j (box.2 q j (feas_full.1 f')) (none q j (feas_full.1 f'))
      omega

variable {σ : Type}

/-- The variation of a function of each subproblem, together. -/
def jobSum (f : Job σ → ℤ → ℤ) (js : List (Job σ)) : ℕ := (js.map fun J => vary (f J) J.c₀ J.c₁).sum

theorem jobSum_add (f g h : Job σ → ℤ → ℤ) (js : List (Job σ)) (e : ∀ J ∈ js, ∀ j, f J j = g J j + h J j) : jobSum f js ≤ jobSum g js + jobSum h js := by
  induction js with
  | nil => simp [jobSum]
  | cons J js ih =>
    have ih := ih fun J hJ => e J (List.mem_cons_of_mem _ hJ)
    have := vary_add_le (g J) (h J) J.c₀ J.c₁
    rw [← vary_congr fun j _ _ => e J List.mem_cons_self j] at this
    simp only [jobSum, List.map_cons, List.sum_cons] at ih ⊢
    omega

/-- The box of a subproblem. -/
def Job.box (J : Job σ) : Box := ⟨J.r₀, J.r₁, J.c₀, J.c₁⟩

open Classical in
theorem jobSum_part {A : ℤ → ℤ → Prop} {f : Job σ → ℤ → ℤ} : ∀ {js : List (Job σ)},
    (∀ J ∈ js, vary (f J) J.c₀ J.c₁ ≤ 2 ∧ (¬ Part A J.box → vary (f J) J.c₀ J.c₁ = 0)) → jobSum f js ≤ 2 * (js.map Job.box).countP (fun b => decide (Part A b))
  | [], _ => by simp [jobSum]
  | J :: js, one => by
    have ih := jobSum_part fun J hJ => one J (List.mem_cons_of_mem _ hJ)
    obtain ⟨h1, h2⟩ := one J List.mem_cons_self
    simp only [jobSum, List.map_cons, List.sum_cons, List.countP_cons, decide_eq_true_eq] at ih ⊢
    split_ifs with c
    · omega
    · have := h2 c; omega

/-- **The sum of the internal variations of the changes of the maxima**: at most two for each step on each box where its mask is partial, and these are at most two boxes. -/
theorem jobs_vary {S : Shape} {k : ℕ} {b G G' : Job σ → ℤ → ℤ} {js : List (Job σ)} (hP : Path S k M M') (ord : js.Pairwise Job.Before) (box : ∀ J ∈ js, J.box.In S)
    (hG : ∀ J ∈ js, Top J.shape (b J) M (G J)) (hG' : ∀ J ∈ js, Top J.shape (b J) M' (G' J)) : jobSum (fun J j => G' J j - G J j) js ≤ 2 * k * min 2 js.length := by
  classical
  induction hP generalizing G' with
  | refl _ =>
    refine le_of_eq_of_le (List.sum_eq_zero fun x hx => ?_) (Nat.zero_le _)
    obtain ⟨J, hJ, rfl⟩ := List.mem_map.1 hx
    refine vary_const (c := 0) fun j h1 h2 => ?_
    obtain ⟨p, f, e⟩ := (hG J hJ).hit j (col_full.2 ⟨h1, h2⟩)
    obtain ⟨q, f', e'⟩ := (hG' J hJ).hit j (col_full.2 ⟨h1, h2⟩)
    have := (hG J hJ).le q j f'
    have := (hG' J hJ).le p j f
    show G' J j - G J j = 0
    omega
  | @step k M M₁ M₂ hP h rise ih =>
    -- the maxima in between
    have ex : ∀ J : Job σ, ∃ G₁, J ∈ js → Top J.shape (b J) M₁ G₁ := fun J => by
      by_cases hJ : J ∈ js
      · have := (box J hJ).1
        obtain ⟨G₁, h⟩ := Dual.exists_top (S := J.shape) (full_good this.2) (by simp only [Job.shape, full]; have := this.1; simp only [Job.box] at this; omega) (b J) M₁
        exact ⟨G₁, fun _ => h⟩
      · exact ⟨fun _ => 0, fun h => absurd h hJ⟩
    choose G₁ hG₁ using ex
    have ih := ih hG hG₁
    have add := jobSum_add (fun J j => G' J j - G J j) (fun J j => G₁ J j - G J j) (fun J j => G' J j - G₁ J j) js fun J _ j => by ring
    have one : ∃ A, Boxed A ∧ ∀ J ∈ js, vary (fun j => G' J j - G₁ J j) J.c₀ J.c₁ ≤ 2 ∧ (¬ Part A J.box → vary (fun j => G' J j - G₁ J j) J.c₀ J.c₁ = 0) := by
      obtain ⟨A, hA | hA⟩ := h
      · exact ⟨A, hA.box, fun J hJ => edit_vary (box J hJ).1.1 (box J hJ).1.2 (box J hJ) hA rise (hG₁ J hJ) (hG' J hJ)⟩
      · refine ⟨A, hA.box, fun J hJ => ?_⟩
        have := edit_vary (box J hJ).1.1 (box J hJ).1.2 (box J hJ) hA hP.rising.2 (hG' J hJ) (hG₁ J hJ)
        rw [← vary_neg] at this
        have e : (fun j => G' J j - G₁ J j) = fun j => -(G₁ J j - G' J j) := by funext j; ring
        rw [e]; exact this
    obtain ⟨A, hA, one⟩ := one
    have two := jobSum_part one
    have three : (js.map Job.box).countP (fun b => decide (Part A b)) ≤ min 2 js.length :=
      le_min (partial_two hA (List.pairwise_map.2 ord)) (List.countP_le_length.trans (List.length_map _).le)
    have : 2 * (k + 1) * min 2 js.length = 2 * k * min 2 js.length + 2 * min 2 js.length := by ring
    omega

end RangeLIS.Curve
