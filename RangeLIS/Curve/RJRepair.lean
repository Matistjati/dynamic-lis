import RangeLIS.Curve.RJClamp

/-!
# R2, the repair of the tree

**Paper:** `lem:joint`.

"Every interval change marks the ancestors straddling a boundary … Process bottom up."

* `nameLine_filter`: a change without an end strictly inside a node changes no difference inside the node.
* `openT_spec`: a node without changes, opened: its initial thresholds are right at the present date.
* `half_spec`: one tie rule of one node.
* **`repairT_spec`**: the whole recursion; its price counts the ends inside the nodes (`endsL`), which the two halves share.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat Rising)
open RangeLIS.BelowHalf.Store (Cold Vec VecGood)
open DynLIS.CubeOuter (Price lg)

variable {X : Slab} {f A f' A' f₀ A₀ : Mat} {C : Pick} {n κ : ℕ} {P : Price} {x y : ℤ} {U V : List Shift}

/-! ### The changes at a node -/

/-- The number of endCount strictly inside the node. -/
def endsL (U : List Shift) (x y : ℤ) : ℕ := (U.map fun u => endCount u.2.1 u.2.2.1 x y).sum

theorem cuts_iff {u : Shift} : cuts x y u = true ↔ 1 ≤ endCount u.2.1 u.2.2.1 x y := by
  simp only [cuts, decide_eq_true_eq, endCount]; split_ifs <;> omega

theorem endsL_halves {m : ℤ} (h1 : x ≤ m) (h2 : m < y) : ∀ U : List Shift, endsL U x m + endsL U (m + 1) y ≤ endsL U x y
  | [] => by simp [endsL]
  | u :: U => by
    have := endsL_halves h1 h2 U
    have := endCount_halves u.2.1 u.2.2.1 h1 h2
    simp only [endsL, List.map_cons, List.sum_cons] at *; omega

theorem endsL_filter : ∀ U : List Shift, endsL (U.filter (cuts x y)) x y = endsL U x y ∧ (U.filter (cuts x y)).length ≤ endsL U x y
  | [] => by simp [endsL]
  | u :: U => by
    have := endsL_filter U
    have c := cuts_iff (x := x) (y := y) (u := u)
    rw [List.filter_cons]
    by_cases d : cuts x y u = true
    · have := c.1 d
      simp only [if_pos d, endsL, List.map_cons, List.sum_cons, List.length_cons] at *; omega
    · have : ¬ 1 ≤ endCount u.2.1 u.2.2.1 x y := fun k => d (c.2 k)
      simp only [if_neg d, endsL, List.map_cons, List.sum_cons] at *; omega

theorem endsL_le (x y : ℤ) : ∀ U : List Shift, endsL U x y ≤ 2 * U.length
  | [] => by simp [endsL]
  | u :: U => by
    have := endsL_le x y U
    have : endCount u.2.1 u.2.2.1 x y ≤ 2 := by unfold endCount; split_ifs <;> omega
    simp only [endsL, List.map_cons, List.sum_cons, List.length_cons] at *; omega

theorem nameLine_filter (i : ℤ) {u v : ℤ} (h1 : x ≤ u) (h2 : u ≤ y) (h3 : x ≤ v) (h4 : v ≤ y) : ∀ U : List Shift,
    nameLine (U.filter (cuts x y)) i u - nameLine (U.filter (cuts x y)) i v = nameLine U i u - nameLine U i v
  | [] => rfl
  | w :: U => by
    have ih := nameLine_filter i h1 h2 h3 h4 U
    rw [List.filter_cons]
    by_cases d : cuts x y w = true
    · simp only [if_pos d, nameLine, List.map_cons, List.sum_cons] at *; omega
    · have e : (w.1 = i ∧ w.2.1 ≤ u ∧ u ≤ w.2.2.1) ↔ (w.1 = i ∧ w.2.1 ≤ v ∧ v ≤ w.2.2.1) := by
        simp only [cuts, decide_eq_true_eq] at d; omega
      simp only [if_neg d, nameLine, List.map_cons, List.sum_cons, e] at *; omega

theorem nameLine_none {i : ℤ} (u : ℤ) : ∀ U : List Shift, (∀ w ∈ U, w.1 ≠ i) → nameLine U i u = 0
  | [], _ => rfl
  | w :: U, h => by
    have := nameLine_none u U fun z hz => h z (List.mem_cons_of_mem _ hz)
    have := h w List.mem_cons_self
    simp only [nameLine, List.map_cons, List.sum_cons] at *; rw [if_neg (by tauto)]; omega

/-- The new scores are the old ones and the changes `U`, `V`, up to a constant for each line on `x … y`. -/
def Moved (X : Slab) (f A f' A' : Mat) (U V : List Shift) (x y : ℤ) : Prop := ∀ u v, x ≤ u → u ≤ y → x ≤ v → v ≤ y →
  (∀ i, X.i₀ ≤ i → i ≤ X.i₁ → f' i u - f' i v = f i u - f i v + (nameLine U i u - nameLine U i v)) ∧
    ∀ p, X.p₀ ≤ p → p ≤ X.p₁ → A' u p - A' v p = A u p - A v p + (nameLine V p u - nameLine V p v)

theorem Moved.filter (h : Moved X f A f' A' U V x y) : Moved X f A f' A' (U.filter (cuts x y)) (V.filter (cuts x y)) x y := fun u v a b c d =>
  ⟨fun i i1 i2 => by rw [nameLine_filter i a b c d U]; exact (h u v a b c d).1 i i1 i2, fun p p1 p2 => by rw [nameLine_filter p a b c d V]; exact (h u v a b c d).2 p p1 p2⟩

theorem Moved.sub {x' y' : ℤ} (h : Moved X f A f' A' U V x y) (h1 : x ≤ x') (h2 : y' ≤ y) : Moved X f A f' A' U V x' y' := fun u v a b c d => h u v (h1.trans a) (b.trans h2) (h1.trans c) (d.trans h2)

/-! ### One node -/

theorem openT_spec (hP : VecGood Vec.Is P) (hX : X.Good n) (hC : C.Good X f₀ A₀ κ) (hA : Rising X.right A₀) (h1 : X.x₀ ≤ x) (h2 : y ≤ X.x₁) (hxy : x < y) (T : Sw) (hT : T.Is C X f₀ A₀ f A x y) :
    (Sw.node (openT X T).val.1 (openT X T).val.2.1 (openT X T).val.2.2.1 (openT X T).val.2.2.2).Is C X f₀ A₀ f A x y ∧ (openT X T).cost ≤ 2 * P.unit n 0 := by
  cases T with
  | nil =>
    have s := fun tie => (hP n _ _ _ _ _ hX.names.1 hX.names.2 (coldTh_reads hX hC hA tie h1 h2 hxy)).1
    have e : Same X f₀ A₀ f A x y := Same.symm hT
    have g := fun (tie : Bool) i (i1 : X.i₀ ≤ i) (i2 : i ≤ X.i₁) => (coldTh_spec hX hC hA tie h1 h2 hxy ⟨i1, i2⟩).1.congr (fun p u w p1 p2 a b c d => e.sc ⟨i1, i2⟩ ⟨p1, p2⟩ u w a b c d) hxy.le
    refine ⟨⟨hxy, Same.sub hT le_rfl (by omega), Same.sub hT (by omega) le_rfl, ⟨_, (s false).1 False, g false⟩, ⟨_, (s true).1 False, g true⟩⟩, ?_⟩
    have := (s false).2
    simp only [openT, cost_bind, cost_pure]; omega
  | node lo hi l r => exact ⟨hT, Nat.zero_le _⟩

/-- The tests of a node whose halves are finished. -/
theorem rightT_tests (hP : VecGood Vec.Is P) (hX : X.Good n) (hC : C.Good X f₀ A₀ κ) (hA : Rising X.right A₀) {rf ra : Entry} (hf : rf.Reads X.left f κ) (ha : ra.Reads X.right A κ)
    (rise : Rising X.left f) (rise' : Rising X.right A) (h1 : X.x₀ ≤ x) (h2 : y ≤ X.x₁) (hxy : x < y) (tie : Bool) {l r : Sw} (hl : l.Is C X f₀ A₀ f A x ((x + y) / 2)) (hr : r.Is C X f₀ A₀ f A ((x + y) / 2 + 1) y)
    {d : ℕ} (hd : y - x < 2 ^ (d + 1)) (hd' : d ≤ X.d) :
    NameTests X (rightT C X rf ra tie l r x y) (fun i p => Dec tie (sc f A i p) x ((x + y) / 2) y) (2 * nodeC P X n κ) := by
  have pw : (2 : ℤ) ^ (d + 1) = 2 * 2 ^ d := by ring
  have m : (thC P n κ + 1) * d ≤ (thC P n κ + 1) * X.d := Nat.mul_le_mul_left _ hd'
  have main : ∀ i p, X.i₀ ≤ i → i ≤ X.i₁ → X.p₀ ≤ p → p ≤ X.p₁ → ((rightT C X rf ra tie l r x y i p).val = true ↔ Dec tie (sc f A i p) x ((x + y) / 2) y) ∧ (rightT C X rf ra tie l r x y i p).cost ≤ 2 * nodeC P X n κ := by
    intro i p i1 i2 p1 p2
    have a := winT_spec (f := f) (A := A) hP hX hC hA tie ⟨i1, i2⟩ ⟨p1, p2⟩ l d x ((x + y) / 2) hl h1 (by omega) (by omega) (by omega)
    have b := winT_spec (f := f) (A := A) hP hX hC hA tie ⟨i1, i2⟩ ⟨p1, p2⟩ r d ((x + y) / 2 + 1) y hr (by omega) (by omega) h2 (by omega)
    have sa := scoreT_spec hf ha ⟨i1, i2⟩ ⟨p1, p2⟩ (u := (winT C X tie i p l x ((x + y) / 2)).val) (by have := a.1.1; omega)
    have sb := scoreT_spec hf ha ⟨i1, i2⟩ ⟨p1, p2⟩ (u := (winT C X tie i p r ((x + y) / 2 + 1) y).val) (by have := b.1.1; omega)
    constructor
    · rw [dec_iff a.1 b.1]
      simp only [rightT, val_bind, val_pure, sa.1, sb.1, decide_eq_true_eq, beats]
    · have := a.2; have := b.2; have := sa.2; have := sb.2
      simp only [rightT, cost_bind, cost_pure]; unfold nodeC; omega
  exact ⟨fun i p a b c d => (main i p a b c d).1, fun i p a b c d => (main i p a b c d).2, fun i i' p a b c d e k => dec_name rise h1 h2 a b c k, fun i p p' a b c d e k => dec_pivot rise' h1 h2 c d e k⟩

/-- The price of a marked line at a node. -/
def markC (P : Price) (X : Slab) (n κ : ℕ) : ℕ := lineC P n (lg n * (κ + 1) + 1) (2 * nodeC P X n κ)

/-- **One tie rule of one node.** -/
theorem half_spec (hP : VecGood Vec.Is P) (hX : X.Good n) (hC : C.Good X f₀ A₀ κ) (hA : Rising X.right A₀) (rise : Rising X.left f) (h1 : X.x₀ ≤ x) (h2 : y ≤ X.x₁) (hxy : x < y) (tie : Bool)
    {t : ℤ → ℤ → Steps Bool} (ht : NameTests X t (fun i p => Dec tie (sc f' A' i p) x ((x + y) / 2) y) (2 * nodeC P X n κ)) {v : Vec} {F : ℤ → ℤ}
    (hv : Vec.Is False (fun i => ((coldTh C X tie x y).1 i).val) X.i₀ X.i₁ v F) (hF : ∀ i, X.i₀ ≤ i → i ≤ X.i₁ → IsTh X f A tie x y i (F i)) (hm : Moved X f A f' A' U V x y)
    (hU : ∀ u ∈ U, X.i₀ ≤ u.1 ∧ u.1 ≤ X.i₁) (hV : ∀ u ∈ V, X.p₀ ≤ u.1 ∧ u.1 ≤ X.p₁) :
    (∃ F', Vec.Is False (fun i => ((coldTh C X tie x y).1 i).val) X.i₀ X.i₁ (rowsOverT (coldTh C X tie x y) X t (clampsT (coldTh C X tie x y) X t v V).val U).val F' ∧
      ∀ i, X.i₀ ≤ i → i ≤ X.i₁ → IsTh X f' A' tie x y i (F' i)) ∧
      (clampsT (coldTh C X tie x y) X t v V).cost + (rowsOverT (coldTh C X tie x y) X t (clampsT (coldTh C X tie x y) X t v V).val U).cost ≤ markC P X n κ * (U.length + V.length) + 2 := by
  have hc := coldTh_reads hX hC hA tie h1 h2 hxy
  have ag : Agree X (fun i p => Dec tie (sc f' A' i p) x ((x + y) / 2) y) (fun i => ∃ u ∈ U, u.1 = i) (fun p => ∀ u ∈ V, u.1 ≠ p) F := by
    refine ⟨fun i i' a b c => ?_, fun i a b => (hF i a b).1, fun i p a b c p1 p2 q => ((isTh_iff.1 (hF i a b)).2 p p1 p2).trans ?_⟩
    · have k := isTh_iff.1 (hF i a (b.trans c)); have k' := isTh_iff.1 (hF i' (a.trans b) c)
      by_cases e : F i ≤ X.p₁
      · exact (k'.2 _ k.1.1 e).2 (dec_name rise h1 h2 a b c ((k.2 _ k.1.1 e).1 le_rfl))
      · have := k'.1; omega
    · have e : ∀ u w, x ≤ u → u ≤ y → x ≤ w → w ≤ y → sc f A i p u - sc f A i p w = sc f' A' i p u - sc f' A' i p w := fun u w u1 u2 w1 w2 => by
        have z1 := (hm u w u1 u2 w1 w2).1 i a b
        have z2 := (hm u w u1 u2 w1 w2).2 p p1 p2
        have n1 : ∀ w ∈ U, w.1 ≠ i := fun w hw e => c ⟨w, hw, e⟩
        rw [nameLine_none u U n1, nameLine_none w U n1] at z1
        rw [nameLine_none u V q, nameLine_none w V q] at z2
        simp only [sc]; omega
      exact ⟨fun k => k.congr fun u w a b c d => e u w a (by omega) (by omega) d, fun k => k.congr fun u w a b c d => (e u w a (by omega) (by omega) d).symm⟩
  obtain ⟨F₁, a1, a2, a3⟩ := clampsT_spec hP hX hc ht _ V v F _ hv ag hV
  obtain ⟨F₂, b1, b2, b3⟩ := rowsOverT_spec hP hX hc ht U _ F₁ a1 hU
  refine ⟨⟨F₂, b1, fun i i1 i2 => ?_⟩, ?_⟩
  · rcases b2 i i1 i2 with ⟨e, k⟩ | k
    · rw [e]
      exact ⟨a2.range i i1 i2, fun p p1 p2 => a2.tell i p i1 i2 (fun ⟨u, hu, e⟩ => k u hu e) p1 p2 ((Classical.em (∃ u ∈ V, u.1 = p)).elim .inr fun h => .inl fun u hu e => h ⟨u, hu, e⟩)⟩
    · exact ⟨k.1, k.2⟩
  · have : markC P X n κ * (U.length + V.length) = markC P X n κ * V.length + markC P X n κ * U.length := by ring
    unfold markC at *; omega

/-! ### The recursion -/

/-- The price of one end at one level. -/
def levelC (P : Price) (X : Slab) (n κ : ℕ) : ℕ := 2 * markC P X n κ + 2 * P.unit n 0 + 16

/-- **The repair.** -/
theorem repairT_spec (hP : VecGood Vec.Is P) (hX : X.Good n) (hC : C.Good X f₀ A₀ κ) (hA : Rising X.right A₀) (rise : Rising X.left f) {rf ra : Entry} (hf : rf.Reads X.left f' κ) (ha : ra.Reads X.right A' κ)
    (rise' : Rising X.left f') (rise'' : Rising X.right A') :
    ∀ (d : ℕ) (x y : ℤ) (T : Sw) (U V : List Shift), T.Is C X f₀ A₀ f A x y → X.x₀ ≤ x → x ≤ y → y ≤ X.x₁ → y - x < 2 ^ d → d ≤ X.d → Moved X f A f' A' U V x y →
      (∀ u ∈ U, X.i₀ ≤ u.1 ∧ u.1 ≤ X.i₁) → (∀ u ∈ V, X.p₀ ≤ u.1 ∧ u.1 ≤ X.p₁) →
      (repairT C X rf ra d x y T U V).val.Is C X f₀ A₀ f' A' x y ∧ (repairT C X rf ra d x y T U V).cost ≤ 3 * (U.length + V.length + 1) + levelC P X n κ * d * (endsL U x y + endsL V x y)
  | 0, x, y, T, U, V, hT, h1, h2, h3, h4, _, _, _, _ => by
    simp only [pow_zero] at h4
    refine ⟨?_, by simp only [repairT, cost_bind, cost_tick, cost_pure]; omega⟩
    simp only [repairT, val_bind, val_pure]
    exact Sw.Is.congr T x y hT h2 fun u v a b c d => by
      obtain rfl : u = v := by omega
      exact ⟨fun _ _ _ => by omega, fun _ _ _ => by omega⟩
  | d + 1, x, y, T, U, V, hT, h1, h2, h3, h4, h5, hm, hU, hV => by
    have pw : (2 : ℤ) ^ (d + 1) = 2 * 2 ^ d := by ring
    obtain ⟨U', eU⟩ : ∃ U', U' = (filterL (cuts x y) U).val := ⟨_, rfl⟩
    obtain ⟨V', eV⟩ : ∃ V', V' = (filterL (cuts x y) V).val := ⟨_, rfl⟩
    have hm' : Moved X f A f' A' U' V' x y := by rw [eU, eV]; exact hm.filter
    have fU : endsL U' x y = endsL U x y ∧ U'.length ≤ endsL U x y := by rw [eU]; exact endsL_filter U
    have fV : endsL V' x y = endsL V x y ∧ V'.length ≤ endsL V x y := by rw [eV]; exact endsL_filter V
    have mU : ∀ u ∈ U', X.i₀ ≤ u.1 ∧ u.1 ≤ X.i₁ := fun u hu => by rw [eU] at hu; exact hU u (List.mem_of_mem_filter hu)
    have mV : ∀ u ∈ V', X.p₀ ≤ u.1 ∧ u.1 ≤ X.p₁ := fun u hu => by rw [eV] at hu; exact hV u (List.mem_of_mem_filter hu)
    have some_cut : U'.length + V'.length ≠ 0 → x < y := fun h => by
      have : ∃ u, cuts x y u = true := by
        by_contra k
        push_neg at k
        rw [eU, eV, val_filterL, val_filterL, List.filter_eq_nil_iff.2 fun u _ => k u, List.filter_eq_nil_iff.2 fun u _ => k u] at h
        exact h rfl
      obtain ⟨u, hu⟩ := this
      simp only [cuts, decide_eq_true_eq] at hu; omega
    rw [repairT]
    simp only [val_bind, cost_bind, cost_filterL, cost_tick]
    rw [← eU, ← eV]
    clear eU eV
    by_cases c : (U'.isEmpty && V'.isEmpty) = true
    · rw [if_pos c]
      rw [Bool.and_eq_true, List.isEmpty_iff, List.isEmpty_iff] at c
      obtain ⟨rfl, rfl⟩ := c
      refine ⟨Sw.Is.congr T x y hT h2 fun u v a b c d => ⟨fun i i1 i2 => ?_, fun p p1 p2 => ?_⟩, ?_⟩
      · have := (hm' u v a b c d).1 i i1 i2; simp only [nameLine, List.map_nil, List.sum_nil] at this; omega
      · have := (hm' u v a b c d).2 p p1 p2; simp only [nameLine, List.map_nil, List.sum_nil] at this; omega
      · simp only [cost_pure]; exact Nat.le_trans (by omega) (Nat.le_add_right _ _)
    · rw [if_neg c]
      have pos : 1 ≤ U'.length + V'.length := by
        rcases U' with _ | ⟨u, U'⟩
        · rcases V' with _ | ⟨v, V'⟩
          · exact absurd rfl c
          · simp only [List.length_cons]; omega
        · simp only [List.length_cons]; omega
      have hxy := some_cut (by omega)
      obtain ⟨o1, o2⟩ := openT_spec hP hX hC hA h1 h3 hxy T hT
      obtain ⟨N, eN⟩ : ∃ N, N = (openT X T).val := ⟨_, rfl⟩
      rw [← eN] at o1
      obtain ⟨-, k1, k2, ⟨F, k3, k4⟩, ⟨G, k5, k6⟩⟩ := o1
      have a := repairT_spec hP hX hC hA rise hf ha rise' rise'' d x ((x + y) / 2) N.2.2.1 U' V' k1 h1 (by omega) (by omega) (by omega) (by omega) (hm'.sub le_rfl (by omega)) mU mV
      have b := repairT_spec hP hX hC hA rise hf ha rise' rise'' d ((x + y) / 2 + 1) y N.2.2.2 U' V' k2 (by omega) (by omega) h3 (by omega) (by omega) (hm'.sub (by omega) le_rfl) mU mV
      have ts := fun tie => rightT_tests hP hX hC hA hf ha rise' rise'' h1 h3 hxy tie a.1 b.1 h4 (by omega)
      have q0 := half_spec hP hX hC hA rise h1 h3 hxy false (ts false) k3 k4 hm' mU mV
      have q1 := half_spec hP hX hC hA rise h1 h3 hxy true (ts true) k5 k6 hm' mU mV
      simp only [val_bind, val_pure, cost_bind, cost_pure, ← eN]
      refine ⟨⟨hxy, a.1, b.1, q0.1, q1.1⟩, ?_⟩
      have eU := endsL_halves (x := x) (m := (x + y) / 2) (y := y) (by omega) (by omega) U'
      have eV := endsL_halves (x := x) (m := (x + y) / 2) (y := y) (by omega) (by omega) V'
      have a2 := a.2; have b2 := b.2; have c0 := q0.2; have c1 := q1.2
      rw [fU.1] at eU; rw [fV.1] at eV
      have lU := fU.2; have lV := fV.2
      generalize endsL U' x ((x + y) / 2) = u1 at *
      generalize endsL U' ((x + y) / 2 + 1) y = u2 at *
      generalize endsL V' x ((x + y) / 2) = v1 at *
      generalize endsL V' ((x + y) / 2 + 1) y = v2 at *
      generalize endsL U x y = eu at *
      generalize endsL V x y = ev at *
      have e1 : levelC P X n κ * d * (u1 + v1) + levelC P X n κ * d * (u2 + v2) ≤ levelC P X n κ * d * (eu + ev) := by
        rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
      have e2 : levelC P X n κ * (d + 1) * (eu + ev) = levelC P X n κ * d * (eu + ev) + levelC P X n κ * (eu + ev) := by ring
      have e3 : levelC P X n κ * (U'.length + V'.length) ≤ levelC P X n κ * (eu + ev) := Nat.mul_le_mul_left _ (by omega)
      have e4 : levelC P X n κ * (U'.length + V'.length) = 2 * (markC P X n κ * (U'.length + V'.length)) + (2 * P.unit n 0) * (U'.length + V'.length) + 16 * (U'.length + V'.length) := by unfold levelC; ring
      have e5 : 2 * P.unit n 0 ≤ (2 * P.unit n 0) * (U'.length + V'.length) := Nat.le_mul_of_pos_right _ (by omega)
      omega

/-- **R2, two changing families with one restricted solver.** -/
def jointGood : {P // JointGood P} := by
  obtain ⟨P₁, h₁⟩ := RangeLIS.BelowHalf.Store.vecGood
  obtain ⟨P, hP⟩ : DynLIS.CubeBlock.K3.Cheap fun n κ => (2 * ((((P₁.unit n (lg n * (κ + 1) + 1)) + 1) * (lg n + 1) + 3 * κ + 2) * (1 + 4 * (lg n + 1)))) + 3 +
      (2 * (lg n * (2 * (((P₁.unit n (lg n * (κ + 1) + 1)) + 1) * (lg n + 1) + 3 * κ + 2) + 1) + lg n * (P₁.unit n (lg n * (κ + 1) + 1) + 1) + 2 * P₁.unit n (lg n * (κ + 1) + 1) + 3) + 2 * P₁.unit n 0 + 16) * (lg n + 1) * 2 := by cheap
  refine ⟨P, fun n κ X C f₀ A₀ hX hC hf₀ hA₀ => ⟨fun _ _ _ _ _ _ => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩, fun J f A rf ra hJ hf hA rf' ra' => ⟨fun i p s t h => ?_, fun f' A' sf sa U V hU hV hf' hA' q1 q2 q3 q4 => ?_⟩⟩⟩
  all_goals
    have h := hP n κ
    beta_reduce at h
    have nd : nodeC P₁ X n κ ≤ ((P₁.unit n (lg n * (κ + 1) + 1)) + 1) * (lg n + 1) + 3 * κ + 2 := by
      have := Nat.mul_le_mul_left (P₁.unit n (lg n * (κ + 1) + 1) + 1) hX.depth
      unfold nodeC thC; omega
  · have a := jointAskT_spec h₁ hX hC hA₀ rf' ra' hJ ‹X.Asks i p s t›
    refine ⟨a.1, a.2.1, a.2.2.1, a.2.2.2.trans (le_trans ?_ h)⟩
    have := Nat.mul_le_mul nd (show 1 + 4 * X.d ≤ 1 + 4 * (lg n + 1) by have := hX.depth; omega)
    unfold askC; omega
  · have a := repairT_spec h₁ hX hC hA₀ hf q1 q2 hf' hA' X.d X.x₀ X.x₁ J U V hJ le_rfl hX.sites.1 le_rfl hX.sites.2.2 le_rfl (fun u v u1 u2 v1 v2 => ⟨fun i i1 i2 => by
      rw [q3 i u (feas_full.2 ⟨⟨i1, i2⟩, u1, u2⟩), q3 i v (feas_full.2 ⟨⟨i1, i2⟩, v1, v2⟩)]; ring, fun p p1 p2 => by
      rw [q4 u p (feas_full.2 ⟨⟨u1, u2⟩, p1, p2⟩), q4 v p (feas_full.2 ⟨⟨v1, v2⟩, p1, p2⟩)]; ring⟩) hU hV
    refine ⟨a.1, a.2.trans ?_⟩
    have b1 := endsL_le X.x₀ X.x₁ U
    have b2 := endsL_le X.x₀ X.x₁ V
    have mk : markC P₁ X n κ ≤ lg n * (2 * (((P₁.unit n (lg n * (κ + 1) + 1)) + 1) * (lg n + 1) + 3 * κ + 2) + 1) + lg n * (P₁.unit n (lg n * (κ + 1) + 1) + 1) + 2 * P₁.unit n (lg n * (κ + 1) + 1) + 3 := by
      have := Nat.mul_le_mul_left (lg n) (show 2 * nodeC P₁ X n κ + 1 ≤ 2 * (((P₁.unit n (lg n * (κ + 1) + 1)) + 1) * (lg n + 1) + 3 * κ + 2) + 1 by omega)
      unfold markC lineC; omega
    set M := lg n * (2 * (((P₁.unit n (lg n * (κ + 1) + 1)) + 1) * (lg n + 1) + 3 * κ + 2) + 1) + lg n * (P₁.unit n (lg n * (κ + 1) + 1) + 1) + 2 * P₁.unit n (lg n * (κ + 1) + 1) + 3
    have b3 : levelC P₁ X n κ * X.d * (endsL U X.x₀ X.x₁ + endsL V X.x₀ X.x₁) ≤ (2 * M + 2 * P₁.unit n 0 + 16) * (lg n + 1) * (2 * (U.length + V.length)) :=
      Nat.mul_le_mul (Nat.mul_le_mul (by unfold levelC; omega) hX.depth) (by omega)
    have b4 : (3 + (2 * M + 2 * P₁.unit n 0 + 16) * (lg n + 1) * 2) * (U.length + V.length + 1) ≤ P.unit n κ * (U.length + V.length + 1) := Nat.mul_le_mul_right _ (by omega)
    have b5 : (3 + (2 * M + 2 * P₁.unit n 0 + 16) * (lg n + 1) * 2) * (U.length + V.length + 1) = 3 * (U.length + V.length + 1) + (2 * M + 2 * P₁.unit n 0 + 16) * (lg n + 1) * (2 * (U.length + V.length)) + (2 * M + 2 * P₁.unit n 0 + 16) * (lg n + 1) * 2 := by ring
    exact Nat.le_trans (by omega) b4

end RangeLIS.Curve
