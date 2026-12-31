import RangeLIS.Curve.ESelDefs

/-!
# E2: the pending maps

**Paper:** `lem:pick`.

* `minT_spec`, `maxT_spec`: the running minimum of the first ends and the running maximum of the last ends.
* **`at_spec`**: at the argument `y` the pivots whose score changes are an interval, and `Ends.at` returns its two ends ("the interval of pivots whose `A(x,p)` changes"), by two binary searches.
* `Pend`: between two neighbouring boundaries of the pending maps all scores have changed by one number for each leg.  `pend_nil`, **`pend_push`**.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Rates

open RangeLIS.BelowHalf.Meet (Mat Boxed)
open DynLIS.CubeOuter (lg)
open DynLIS.CubeBlock.K3 (first last first_iff last_iff first_cost_le last_cost_le Up Down)

variable {L : List (ℤ × ℤ)} {b c u v y r : ℤ}

/-- The entry `i` of a list of intervals; empty behind the end. -/
abbrev ivl (L : List (ℤ × ℤ)) (i : ℕ) : ℤ × ℤ := L.getD i (1, 0)

theorem ivl_cons_zero (p : ℤ × ℤ) : ivl (p :: L) 0 = p := rfl
theorem ivl_cons_succ (p : ℤ × ℤ) (i : ℕ) : ivl (p :: L) (i + 1) = ivl L i := by simp [ivl, List.getD_eq_getElem?_getD]
theorem ivl_nil (i : ℕ) : ivl [] i = (1, 0) := by simp [ivl, List.getD_eq_getElem?_getD]

/-! ### The two arrays -/

theorem minT_spec : ∀ (L : List (ℤ × ℤ)) (c : ℤ), ((minT c L).val.length = L.length ∧ (minT c L).cost = L.length + 1) ∧ ∀ i, i < L.length → ∀ y, ((minT c L).val.getD i 0 ≤ y ↔
    c ≤ y ∨ ∃ j, j ≤ i ∧ (ivl L j).1 ≤ (ivl L j).2 ∧ (ivl L j).1 ≤ y)
  | [], c => ⟨⟨rfl, rfl⟩, fun i hi => absurd hi (by simp)⟩
  | p :: L, c => by
    obtain ⟨⟨h1, h2⟩, h3⟩ := minT_spec L (if p.1 ≤ p.2 then min c p.1 else c)
    simp only [minT, Steps.val_bind, Steps.val_pure, Steps.cost_bind, Steps.cost_tick, Steps.cost_pure, List.length_cons, h1, h2]
    refine ⟨⟨trivial, by omega⟩, fun i hi y => ?_⟩
    have key : (if p.1 ≤ p.2 then min c p.1 else c) ≤ y ↔ c ≤ y ∨ p.1 ≤ p.2 ∧ p.1 ≤ y := by
      split_ifs with h
      · rw [min_le_iff]; tauto
      · tauto
    rcases i with _ | i
    · rw [List.getD_cons_zero, key]
      refine or_congr_right ⟨fun h => ⟨0, le_rfl, h⟩, ?_⟩
      rintro ⟨j, hj, h⟩
      obtain rfl : j = 0 := by omega
      exact h
    · rw [List.getD_cons_succ, h3 i (by omega) y, key, or_assoc]
      refine or_congr_right ⟨?_, ?_⟩
      · rintro (h | ⟨j, hj, h⟩)
        · exact ⟨0, Nat.zero_le _, h⟩
        · exact ⟨j + 1, by omega, by rwa [ivl_cons_succ]⟩
      · rintro ⟨j, hj, h⟩
        rcases j with _ | j
        · exact Or.inl h
        · exact Or.inr ⟨j, by omega, by rwa [ivl_cons_succ] at h⟩

theorem maxT_spec (b : ℤ) : ∀ L : List (ℤ × ℤ), ((maxT b L).val.1.length = L.length ∧ (maxT b L).cost = L.length + 1) ∧
    (∀ y, y ≤ (maxT b L).val.2 ↔ y ≤ b ∨ ∃ j, (ivl L j).1 ≤ (ivl L j).2 ∧ y ≤ (ivl L j).2) ∧
    ∀ i, i < L.length → ∀ y, (y ≤ (maxT b L).val.1.getD i 0 ↔ y ≤ b ∨ ∃ j, i ≤ j ∧ (ivl L j).1 ≤ (ivl L j).2 ∧ y ≤ (ivl L j).2)
  | [] => by
    refine ⟨⟨rfl, rfl⟩, fun y => ?_, fun i hi => absurd hi (by simp)⟩
    simp only [maxT, Steps.val_bind, Steps.val_pure]
    refine ⟨Or.inl, ?_⟩
    rintro (h | ⟨j, h, -⟩)
    · exact h
    · rw [ivl_nil] at h; simp at h
  | p :: L => by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := maxT_spec b L
    simp only [maxT, Steps.val_bind, Steps.val_pure, Steps.cost_bind, Steps.cost_tick, Steps.cost_pure, List.length_cons, h1, h2]
    have key : ∀ y, y ≤ (if p.1 ≤ p.2 then max (maxT b L).val.2 p.2 else (maxT b L).val.2) ↔ y ≤ b ∨ ∃ j, (ivl (p :: L) j).1 ≤ (ivl (p :: L) j).2 ∧ y ≤ (ivl (p :: L) j).2 := fun y => by
      have e : y ≤ (if p.1 ≤ p.2 then max (maxT b L).val.2 p.2 else (maxT b L).val.2) ↔ (p.1 ≤ p.2 ∧ y ≤ p.2) ∨ y ≤ (maxT b L).val.2 := by
        split_ifs with h
        · rw [le_max_iff]; tauto
        · tauto
      rw [e, h3 y]
      constructor
      · rintro (h | h | ⟨j, h⟩)
        · exact Or.inr ⟨0, h⟩
        · exact Or.inl h
        · exact Or.inr ⟨j + 1, by rwa [ivl_cons_succ]⟩
      · rintro (h | ⟨j, h⟩)
        · exact Or.inr (Or.inl h)
        · rcases j with _ | j
          · exact Or.inl h
          · exact Or.inr (Or.inr ⟨j, by rwa [ivl_cons_succ] at h⟩)
    refine ⟨⟨trivial, by omega⟩, key, fun i hi y => ?_⟩
    rcases i with _ | i
    · rw [List.getD_cons_zero, key y]
      exact or_congr_right (exists_congr fun j => by simp)
    · rw [List.getD_cons_succ, h4 i (by omega) y]
      refine or_congr_right ⟨?_, ?_⟩
      · rintro ⟨j, hj, h⟩; exact ⟨j + 1, by omega, by rwa [ivl_cons_succ]⟩
      · rintro ⟨j, hj, h⟩
        obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
        exact ⟨j, by omega, by rwa [ivl_cons_succ] at h⟩

theorem endsT_cost (u v : ℤ) (L : List (ℤ × ℤ)) : (endsT u v L).cost ≤ 4 * (1 + L.length) := by
  obtain ⟨⟨a1, a2⟩, -⟩ := minT_spec L (v + 1)
  obtain ⟨⟨b1, b2⟩, -⟩ := maxT_spec (u - 1) L
  simp only [endsT, Steps.cost_bind, Steps.cost_pure, Steps.cost_toArrayL, Steps.val_bind, a1, a2, b1, b2]; omega

/-! ### The map at one argument -/

/-- **The interval of pivots that change at `y`.** -/
theorem at_spec (hL : (L.length : ℤ) = r) (h1 : u ≤ y) (h2 : y ≤ v)
    (box : ∀ i j k : ℕ, i ≤ j → j ≤ k → (ivl L i).1 ≤ (ivl L i).2 → (ivl L i).1 ≤ y → (ivl L k).1 ≤ (ivl L k).2 → y ≤ (ivl L k).2 → (ivl L j).1 ≤ y ∧ y ≤ (ivl L j).2)
    {k : ℤ} (k1 : 1 ≤ k) (k2 : k ≤ r) : Marked L k y ↔ ((endsT u v L).val.at r y).val.1 ≤ k ∧ k < ((endsT u v L).val.at r y).val.2 := by
  obtain ⟨⟨a1, -⟩, a2⟩ := minT_spec L (v + 1)
  obtain ⟨⟨b1, -⟩, -, b2⟩ := maxT_spec (u - 1) L
  have A : ∀ k : ℤ, 1 ≤ k → k ≤ r → ((endsT u v L).val.lo.getD (k - 1).toNat 0 ≤ y ↔ ∃ j, j ≤ (k - 1).toNat ∧ (ivl L j).1 ≤ (ivl L j).2 ∧ (ivl L j).1 ≤ y) := fun k k1 k2 => by
    have e : (endsT u v L).val.lo.getD (k - 1).toNat 0 = (minT (v + 1) L).val.getD (k - 1).toNat 0 := by
      simp [endsT, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
    rw [e, a2 _ (by omega) y]
    exact ⟨fun h => h.resolve_left (by omega), Or.inr⟩
  have B : ∀ k : ℤ, 1 ≤ k → k ≤ r → (y ≤ (endsT u v L).val.hi.getD (k - 1).toNat 0 ↔ ∃ j, (k - 1).toNat ≤ j ∧ (ivl L j).1 ≤ (ivl L j).2 ∧ y ≤ (ivl L j).2) := fun k k1 k2 => by
    have e : (endsT u v L).val.hi.getD (k - 1).toNat 0 = (maxT (u - 1) L).val.1.getD (k - 1).toNat 0 := by
      simp [endsT, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
    rw [e, b2 _ (by omega) y]
    exact ⟨fun h => h.resolve_left (by omega), Or.inr⟩
  have ha : Up 1 r fun k => return decide ((endsT u v L).val.lo.getD (k - 1).toNat 0 ≤ y) := fun i j i1 ij j2 h => by
    simp only [Steps.val_pure, decide_eq_true_eq] at h ⊢
    obtain ⟨m, m1, m2⟩ := (A i i1 (by omega)).1 h
    exact (A j (by omega) j2).2 ⟨m, by omega, m2⟩
  have hb : Down 1 r fun k => return decide (y ≤ (endsT u v L).val.hi.getD (k - 1).toNat 0) := fun i j i1 ij j2 h => by
    simp only [Steps.val_pure, decide_eq_true_eq] at h ⊢
    obtain ⟨m, m1, m2⟩ := (B j (by omega) j2).1 h
    exact (B i i1 (by omega)).2 ⟨m, by omega, m2⟩
  have fa := first_iff ha k1 k2
  have fb := last_iff hb k1 k2
  simp only [Steps.val_pure, decide_eq_true_eq] at fa fb
  simp only [Ends.at, Steps.val_bind, Steps.val_pure]
  rw [← fa, Int.lt_add_one_iff, ← fb, A k k1 k2, B k k1 k2]
  constructor
  · intro h
    have h' : (ivl L (k - 1).toNat).1 ≤ (ivl L (k - 1).toNat).2 := h.1.trans h.2
    exact ⟨⟨_, le_rfl, h', h.1⟩, _, le_rfl, h', h.2⟩
  · rintro ⟨⟨i, i1, i2, i3⟩, j, j1, j2, j3⟩
    exact box i _ j i1 j1 i2 i3 j2 j3

theorem at_cost {n : ℕ} (e : Ends) (hr : r ≤ n) (y : ℤ) : (e.at r y).cost ≤ 2 * (lg n + 1) := by
  have a := first_cost_le (N := n) (κ := 0) (lo := 1) (hi := r) (p := fun k => return decide (e.lo.getD (k - 1).toNat 0 ≤ y)) (by omega) fun i _ _ => by simp
  have b := last_cost_le (N := n) (κ := 0) (lo := 1) (hi := r) (p := fun k => return decide (y ≤ e.hi.getD (k - 1).toNat 0)) (by omega) fun i _ _ => by simp
  simp only [Ends.at, Steps.cost_bind, Steps.cost_pure]; omega

/-! ### All pending maps -/

theorem cutsT_size {n : ℕ} (hr : r ≤ n) (x j : ℤ) : ∀ L : List (Ends × Ends), (cutsT r x j L).val.length = 4 * L.length ∧ (cutsT r x j L).cost ≤ (4 * (lg n + 1) + 1) * L.length + 1
  | [] => ⟨rfl, by simp [cutsT]⟩
  | e :: L => by
    obtain ⟨h1, h2⟩ := cutsT_size hr x j L
    have a := at_cost e.1 hr x
    have b := at_cost e.2 hr j
    simp only [cutsT, Steps.val_bind, Steps.val_pure, Steps.cost_bind, Steps.cost_tick, Steps.cost_pure, List.length_cons, h1]
    refine ⟨by omega, ?_⟩
    rw [Nat.mul_succ]; omega

/-- Between two neighbouring boundaries each leg has changed by one number since the scores `A₀`, `C₀`. -/
def Pend (g : Geo) (h : ℤ → ℤ) (A₀ C₀ A C : Mat) (log : List (Ends × Ends)) : Prop := ∀ x j a b, g.x0 ≤ x → x ≤ g.x1 → g.z0 ≤ j → j ≤ g.z1 → 1 ≤ a → b ≤ g.r →
  (∀ c ∈ (cutsT g.r x j log).val, c ≤ a ∨ b < c) → ∃ e f : ℤ, ∀ k, a ≤ k → k ≤ b → ((legA g h A₀).ok x k → A x k = A₀ x k + e) ∧ ((legC g h C₀).ok k j → C k j = C₀ k j + f)

theorem pend_nil (g : Geo) (h : ℤ → ℤ) (A C : Mat) : Pend g h A C A C [] := fun _ _ _ _ _ _ _ _ _ _ _ => ⟨0, 0, fun _ _ _ => ⟨fun _ => (add_zero _).symm, fun _ => (add_zero _).symm⟩⟩

variable {g : Geo} {h : ℤ → ℤ} {A₀ C₀ A C A' C' : Mat} {log : List (Ends × Ends)} {a : List (ℤ × ℤ)} {d : List (ℤ × ℤ)}

/-- The two maps of one event. -/
theorem Change.at (H : Change g h A C A' C' a d) {x j k : ℤ} (k1 : 1 ≤ k) (k2 : k ≤ g.r) :
    (g.x0 ≤ x → x ≤ g.x1 → (Marked a k x ↔ ((endsT g.x0 g.x1 a).val.at g.r x).val.1 ≤ k ∧ k < ((endsT g.x0 g.x1 a).val.at g.r x).val.2)) ∧
      (g.z0 ≤ j → j ≤ g.z1 → (Marked d k j ↔ ((endsT g.z0 g.z1 d).val.at g.r j).val.1 ≤ k ∧ k < ((endsT g.z0 g.z1 d).val.at g.r j).val.2)) := by
  obtain ⟨s1, s2⟩ := H.size
  have inside : ∀ (L : List (ℤ × ℤ)) (i : ℕ), (L.length : ℤ) = g.r → (ivl L i).1 ≤ (ivl L i).2 → (1 : ℤ) ≤ i + 1 ∧ (i : ℤ) + 1 ≤ g.r := fun L i hL hi => by
    refine ⟨by omega, ?_⟩
    by_contra hc
    rw [show ivl L i = (1, 0) from List.getD_eq_default _ _ (by omega)] at hi
    simp at hi
  have idx : ∀ i : ℕ, ((i : ℤ) + 1 - 1).toNat = i := fun i => by omega
  have mk : ∀ (L : List (ℤ × ℤ)) (i : ℕ) (y : ℤ), Marked L (i + 1) y ↔ (ivl L i).1 ≤ y ∧ y ≤ (ivl L i).2 := fun L i y => by unfold Marked; rw [idx]
  constructor
  · intro x1 x2
    refine at_spec s1 x1 x2 (fun i j k ij jk i1 i2 k1 k2 => ?_) k1 k2
    have m1 : (1 ≤ (i : ℤ) + 1 ∧ (i : ℤ) + 1 ≤ g.r) ∧ Marked a (i + 1) (ivl a i).1 := ⟨inside a i s1 i1, (mk a i _).2 ⟨le_rfl, i1⟩⟩
    have m2 : (1 ≤ (k : ℤ) + 1 ∧ (k : ℤ) + 1 ≤ g.r) ∧ Marked a (k + 1) (ivl a k).2 := ⟨inside a k s1 k1, (mk a k _).2 ⟨k1, le_rfl⟩⟩
    exact (mk a j x).1 (H.boxA _ _ _ _ x ((j : ℤ) + 1) m1 m2 i2 k2 (by omega) (by omega)).2
  · intro x1 x2
    refine at_spec s2 x1 x2 (fun i l k ij jk i1 i2 k1 k2 => ?_) k1 k2
    have m1 : (1 ≤ (i : ℤ) + 1 ∧ (i : ℤ) + 1 ≤ g.r) ∧ Marked d (i + 1) (ivl d i).1 := ⟨inside d i s2 i1, (mk d i _).2 ⟨le_rfl, i1⟩⟩
    have m2 : (1 ≤ (k : ℤ) + 1 ∧ (k : ℤ) + 1 ≤ g.r) ∧ Marked d (k + 1) (ivl d k).2 := ⟨inside d k s2 k1, (mk d k _).2 ⟨k1, le_rfl⟩⟩
    exact (mk d l j).1 (H.boxC _ _ _ _ ((l : ℤ) + 1) j m1 m2 (by omega) (by omega) i2 k2).2

/-- **One more event.** -/
theorem pend_push (P : Pend g h A₀ C₀ A C log) (H : Change g h A C A' C' a d) : Pend g h A₀ C₀ A' C' (((endsT g.x0 g.x1 a).val, (endsT g.z0 g.z1 d).val) :: log) := by
  intro x j p q x1 x2 j1 j2 p1 q2 hc
  simp only [cutsT, Steps.val_bind, Steps.val_pure, List.mem_cons, forall_eq_or_imp] at hc
  obtain ⟨c1, c2, c3, c4, c5⟩ := hc
  obtain ⟨e, f, h1⟩ := P x j p q x1 x2 j1 j2 p1 q2 c5
  obtain ⟨e', f', hA, hC⟩ := H.sign
  obtain ⟨u, hu⟩ : ∃ u : ℤ, ∀ k, p ≤ k → k ≤ q → (legA g h A).ok x k → A' x k = A x k + u := by
    by_cases c : ((endsT g.x0 g.x1 a).val.at g.r x).val.1 ≤ p ∧ q < ((endsT g.x0 g.x1 a).val.at g.r x).val.2
    · exact ⟨e', fun k k1 k2 ok => (hA x k ok).1 (((H.at (j := j) (by omega) (by omega)).1 x1 x2).2 ⟨by omega, by omega⟩)⟩
    · refine ⟨0, fun k k1 k2 ok => ?_⟩
      rw [add_zero]
      exact (hA x k ok).2 fun m => c (by have := ((H.at (j := j) (by omega) (by omega)).1 x1 x2).1 m; omega)
  obtain ⟨w, hw⟩ : ∃ w : ℤ, ∀ k, p ≤ k → k ≤ q → (legC g h C).ok k j → C' k j = C k j + w := by
    by_cases c : ((endsT g.z0 g.z1 d).val.at g.r j).val.1 ≤ p ∧ q < ((endsT g.z0 g.z1 d).val.at g.r j).val.2
    · exact ⟨f', fun k k1 k2 ok => (hC k j ok).1 (((H.at (x := x) (by omega) (by omega)).2 j1 j2).2 ⟨by omega, by omega⟩)⟩
    · refine ⟨0, fun k k1 k2 ok => ?_⟩
      rw [add_zero]
      exact (hC k j ok).2 fun m => c (by have := ((H.at (x := x) (by omega) (by omega)).2 j1 j2).1 m; omega)
  refine ⟨e + u, f + w, fun k k1 k2 => ⟨fun ok => ?_, fun ok => ?_⟩⟩
  · rw [hu k k1 k2 ok, (h1 k k1 k2).1 ok, add_assoc]
  · rw [hw k k1 k2 ok, (h1 k k1 k2).2 ok, add_assoc]

end RangeLIS.Curve.Rates
