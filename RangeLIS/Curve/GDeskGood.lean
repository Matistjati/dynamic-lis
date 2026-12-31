import RangeLIS.Curve.GProduct

/-!
# One group: **the desk is right** (`deskGood`): P2 and the first half of P3

**Paper:** `lem:group-points`, `lem:frozen`, `lem:group-line`.  `deskGood` belongs to `lem:frozen`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.One

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat Rising)
open RangeLIS.Curve.High (mx First mx_congr mx_mem le_mx mx_le zipL_spec)
open RangeLIS.Curve.Pass (Probe Hit Desk Row)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (Cheap)

variable {σ τ : Type} {R : Row} {n k r q miss κ B j m c φ ρ P₀ P₁ : ℕ} {K : Kit σ τ} {Φ₀ Φ : Family} {G₀ G : Stand σ τ} {f : Factor} {Note : Bool → ℤ → ℤ → Notes ℕ → Prop}

/-! ### The walker -/

/-- `Kit.pathT` at one date, from the list of answers. -/
theorem path_ans {L : List (ℤ × ℤ)} {A : Steps (List (Hit (Notes ℕ)))} {N : Bool → ℤ → ℤ → Notes ℕ → Prop} {d : Bool} (h : List.Forall₂ (fun x a => Iced R j (f.M d) (N d) x.1 x.2 a) L A.val) (hL : ∀ x ∈ L, R.l x.1 ≤ x.2) :
    let r := (do let A ← A; let Z ← High.zipL L A; mapL (fun x : (ℤ × ℤ) × Hit (Notes ℕ) => ([x.1.1, x.2.site, x.1.2], [[], x.2.note], x.2.val)) Z : Steps (List (List ℤ × List (Notes ℕ) × ℤ)))
    List.Forall₂ (PathAns 2 (fun d => iced R j (f.M d)) (cutsOf R j f) (notesOf N) d) L r.val ∧ r.cost ≤ A.cost + 2 * L.length + 2 := by
  intro r
  obtain ⟨z1, z2⟩ := zipL_spec L A.val
  constructor
  · show List.Forall₂ _ L (mapL _ (High.zipL L A.val).val).val
    rw [z1, val_mapL, List.forall₂_map_right_iff]
    have key : ∀ {L : List (ℤ × ℤ)} {A : List (Hit (Notes ℕ))}, List.Forall₂ (fun x a => Iced R j (f.M d) (N d) x.1 x.2 a) L A → (∀ x ∈ L, R.l x.1 ≤ x.2) →
        List.Forall₂ (fun x (z : (ℤ × ℤ) × Hit (Notes ℕ)) => z.1 = x ∧ R.l x.1 ≤ x.2 ∧ Iced R j (f.M d) (N d) x.1 x.2 z.2) L (L.zip A) := fun {L A} h => by
      induction h with
      | nil => exact fun _ => .nil
      | cons a _ ih => exact fun h => .cons ⟨rfl, h _ List.mem_cons_self, a⟩ (ih fun x hx => h x (List.mem_cons_of_mem _ hx))
    refine (key h hL).imp fun x z ⟨e, l, a⟩ => ?_
    have s : z.2.site = siteOf R j (f.M d) x.1 x.2 := a.site.unique (siteOf_first l)
    refine ⟨⟨?_, a.val⟩, rfl, fun k ν hk => ?_⟩
    · show [z.1.1, z.2.site, z.1.2] = [x.1, siteOf R j (f.M d) x.1 x.2, x.2]
      rw [e, s]
    · rcases k with _ | _ | k
      · exact trivial
      · have : z.2.note = ν := by simpa using hk
        subst this
        show N d (siteOf R j (f.M d) x.1 x.2) x.2 z.2.note
        rw [← s]; exact a.note
      · simp at hk
  · show A.cost + ((High.zipL L A.val).cost + (mapL _ (High.zipL L A.val).val).cost) ≤ _
    rw [cost_mapL, z1]
    have : (L.zip A.val).length ≤ L.length := by rw [List.length_zip]; exact min_le_left _ _
    omega

/-- **The walker of the desk is right.** -/
theorem walker_good [Inhabited σ] {P : Price} {E : ℕ} (hP : FrozenGood P E) (h : K.Ready B R j Φ₀ Φ G₀ G f Note m c r κ P₀ P₁ φ ρ) :
    (K.walker B).Good (pairOfFactors R j f) 2 (R.shape j) (fun d => iced R j (f.M d)) (cutsOf R j f) (notesOf Note) (fun k => if k = 0 then 0 else φ * c) (κ + 1) (P.unit (2 ^ K.b) κ * (κ + r + 1) ^ E * (P₀ + P₁)) (fun k => if k = 0 then 0 else ρ)
      (P.unit (2 ^ K.b) κ * (κ + r + 1) ^ E + 2) := by
  obtain ⟨⟨hR, hj⟩, ⟨s₀, s₁⟩, raw, -, ⟨q₀, miss₀, b₀, n₀⟩, ⟨q₁, miss₁, b₁, n₁⟩, low, -, test⟩ := h
  set X := P.unit (2 ^ K.b) κ * (κ + r + 1) ^ E with hX
  have names : ∀ i, Φ₀.Name i → Φ.Name i ∧ Φ₀.l i = Φ.l i := fun i h => by
    have : Φ.Name i := ⟨by rw [s₁.names.1, ← s₀.names.1]; exact h.1, by rw [s₁.names.2.1, ← s₀.names.2.1]; exact h.2⟩
    exact ⟨this, (s₀.clip i h).trans (s₁.clip i this).symm⟩
  refine ⟨(product_value hR hj fun x y => (raw x y).1).2.2, fun d L hL o => ?_, fun k hk => ?_, fun i hi => ?_⟩
  · have key : ∃ A : Steps (List (Hit (Notes ℕ))), (K.walker B).path d L = (do let A ← A; let Z ← High.zipL L A; mapL (fun x : (ℤ × ℤ) × Hit (Notes ℕ) => ([x.1.1, x.2.site, x.1.2], [[], x.2.note], x.2.val)) Z) ∧
        List.Forall₂ (fun x a => Iced R j (f.M d) (Note d) x.1 x.2 a) L A.val ∧ A.cost ≤ X * (L.length + (P₀ + P₁) + 1) := by
      cases d with
      | false =>
        obtain ⟨a1, a2⟩ := frozen_row hP b₀ s₀ hR hj (fun i h => ⟨(low i (names i h).1).1.trans (names i h).2.symm, (low i (names i h).1).2⟩) (Note := Note false) n₀ hL o
        exact ⟨_, rfl, a1, a2.trans (Nat.mul_le_mul_left _ (by omega))⟩
      | true =>
        obtain ⟨a1, a2⟩ := frozen_row hP b₁.still s₁ hR hj low (Note := Note true) n₁ hL o
        exact ⟨_, rfl, a1, a2.trans (Nat.mul_le_mul_left _ (by omega))⟩
    obtain ⟨A, e, a1, a2⟩ := key
    obtain ⟨p1, p2⟩ := path_ans a1 fun x hx => (hL x hx).2.1
    rw [e]
    refine ⟨p1, p2.trans ?_⟩
    have : X * (L.length + (P₀ + P₁) + 1) = X * (L.length + 1) + X * (P₀ + P₁) := by ring
    have : (X + 2) * (L.length + 1) = X * (L.length + 1) + 2 * L.length + 2 := by ring
    omega
  · rcases k with _ | k
    · intro L _ _
      show List.Forall₂ _ L (mapL (fun _ => true) L).val ∧ (mapL (fun _ => true) L).val.countP _ ≤ 0 ∧ (mapL (fun _ => true) L).cost ≤ (κ + 1) * (L.length + 1) + 0
      rw [val_mapL, cost_mapL]
      refine ⟨?_, by simp, ?_⟩
      · rw [List.forall₂_map_right_iff]
        exact List.forall₂_same.2 fun x _ _ => .plain fun d => ⟨0, fun _ _ _ _ => sub_self _⟩
      · exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    · intro L hL o
      obtain ⟨t1, t2, t3⟩ := test L (fun x hx => ⟨(hL x hx).1, (hL x hx).2, (hL x hx).3⟩) o
      exact ⟨t1, t2, t3.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_succ _)) _)⟩
  · have nm : Φ.Name i := ⟨by rw [s₁.names.1]; exact hi.1, by rw [s₁.names.2.1]; have : i < R.n₁ + 1 := hi.2; omega⟩
    obtain ⟨l1, l2⟩ := low i nm
    exact ⟨l1.trans (s₁.clip i nm), l2.trans (Nat.le_succ _)⟩

/-! ### The desk -/

/-- A request for the row is one for the family. -/
theorem Suits.listed (h : Suits Φ R j) (hR : R.Good m) (hj : j < R.g) {M : Mat} (raw : ∀ x y, R.pairs.Feas x y → M x y = R.M j true x y) {L : List Probe} (o : L.Pairwise Probe.Before) (hL : ∀ p ∈ L, R.Asked j p) : Listed Φ M L := by
  refine ⟨fun p hp => ?_, o.imp fun a => ⟨a.1, a.2.1⟩⟩
  obtain ⟨a1, a2, a3, a4⟩ := hL p hp
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := h.pair hR hj a1
  have e4 := h.names.2.2.2
  refine ⟨p1, ⟨by rw [p2]; exact p4, by rw [e4]; exact p5⟩, by rw [p2, e4]; exact a2, fun x hx => a3 x ?_, splits_congr (fun x x1 x2 => ?_) a4⟩
  · rw [p2] at hx
    refine hx.congr fun x x1 x2 => ?_
    show Φ.f₁ _ _ + _ = R.F j true _ _ + _
    rw [h.true_ _ _ (p6 x x1 x2).1, raw _ _ (p6 x x1 x2).2]
  · have f : (R.shape j).Feas p.i x := ⟨a1.1, a2.1.trans x1, by show x < R.e + 1; have := a2.2.2; omega⟩
    show Φ.f₁ _ _ - Φ.f₀ _ _ = R.F j true _ _ - R.F j false _ _
    rw [h.true_ _ _ f, h.frozen _ _ f]

theorem Suits.weight (h : Suits Φ R j) {L : List Probe} (hL : ∀ p ∈ L, R.Asked j p) : (L.map Φ.weight).sum = (L.map fun p => R.weight j p.i p.x₀ p.x₁ p.runs).sum := by
  refine congrArg _ (List.map_congr_left fun p hp => ?_)
  obtain ⟨a1, a2, -, -⟩ := hL p hp
  have e : ∀ x, p.x₀ ≤ x → x ≤ p.x₁ → Φ.turn p.i x = R.turn j p.i x := fun x x1 x2 => by
    have f : (R.shape j).Feas p.i x := ⟨a1.1, a2.1.trans x1, by show x < R.e + 1; have := a2.2.2; omega⟩
    show Φ.f₁ _ _ - Φ.f₀ _ _ = R.F j true _ _ - R.F j false _ _
    rw [h.true_ _ _ f, h.frozen _ _ f]
  unfold Family.weight Row.weight vary
  refine congrArg _ (Finset.sum_congr rfl fun x hx => ?_)
  obtain ⟨x1, x2⟩ := Finset.mem_Ico.1 hx
  rw [e x x1 x2.le, e (x + 1) (by omega) (by omega)]

/-- **P2 and the first half of P3 for one group** (`DeskGood`). -/
theorem deskGood (B : ℕ) : ∃ (Q : Price) (E : ℕ), DeskGood B Q E := by
  obtain ⟨Pf, Ef, hf⟩ := frozenGood
  obtain ⟨Pp, Ep, hp⟩ := pointsGood'
  obtain ⟨Q, hQ⟩ : Cheap fun n κ => 8 * Pf.unit n κ + Pp.unit n κ + (lg n + 9) * (κ + 6) + 40 := by cheap
  refine ⟨Q, Ef + Ep, fun σ τ _ K R j Φ₀ Φ G₀ G f Note m c r κ P₀ P φ ρ h => ?_⟩
  intro U
  have w := walker_good hf h
  obtain ⟨⟨hR, hj⟩, ⟨s₀, s₁⟩, raw, way, ⟨q₀, miss₀, b₀, n₀⟩, ⟨q₁, miss₁, b₁, n₁⟩, low, before, test⟩ := h
  set n := 2 ^ K.b with hn
  set X := Pf.unit n κ * (κ + r + 1) ^ Ef with hX
  set Y := Pp.unit n κ * (κ + r + 1) ^ Ep with hY
  have uf : 1 ≤ (κ + r + 1) ^ Ef := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have up : 1 ≤ (κ + r + 1) ^ Ep := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have ub : 1 ≤ (κ + r + 1) ^ (Ef + Ep) := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hU : 8 * X + Y + (lg n + 9) * (κ + 6) + 40 ≤ U := by
    have a1 : X ≤ Pf.unit n κ * (κ + r + 1) ^ (Ef + Ep) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
    have a2 : Y ≤ Pp.unit n κ * (κ + r + 1) ^ (Ef + Ep) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
    have a3 : (lg n + 9) * (κ + 6) + 40 ≤ ((lg n + 9) * (κ + 6) + 40) * (κ + r + 1) ^ (Ef + Ep) := Nat.le_mul_of_pos_right _ ub
    calc _ ≤ (8 * Pf.unit n κ + Pp.unit n κ + (lg n + 9) * (κ + 6) + 40) * (κ + r + 1) ^ (Ef + Ep) := by
          have : (8 * Pf.unit n κ + Pp.unit n κ + (lg n + 9) * (κ + 6) + 40) * (κ + r + 1) ^ (Ef + Ep) =
            8 * (Pf.unit n κ * (κ + r + 1) ^ (Ef + Ep)) + Pp.unit n κ * (κ + r + 1) ^ (Ef + Ep) + ((lg n + 9) * (κ + 6) + 40) * (κ + r + 1) ^ (Ef + Ep) := by ring
          omega
      _ ≤ U := Nat.mul_le_mul_right _ (hQ n κ)
  have rawT : ∀ x y, R.pairs.Feas x y → f.M true x y = R.M j true x y := fun x y h => (raw x y).2 h true
  constructor
  · -- the true values
    intro L o hL
    have ls := s₁.listed hR hj rawT o hL
    obtain ⟨a1, a2⟩ := hp σ τ (K.nums B) K.now G Φ (f.M true) n m r q₁ miss₁ κ P L b₁ ls
    constructor
    · refine (forall₂_mem a1).imp fun p a ⟨hp', t1, t2, t3⟩ => ?_
      obtain ⟨p1, p2, p3, p4, p5, p6⟩ := s₁.pair hR hj (hL p hp').1
      have e : ∀ x, R.l p.i ≤ x → x ≤ p.j → Φ.goal (f.M true) p.i p.j x = R.goal j true p.i p.j x := fun x x1 x2 => by
        show Φ.f₁ _ _ + _ = R.F j true _ _ + _
        rw [s₁.true_ _ _ (p6 x x1 x2).1, rawT _ _ (p6 x x1 x2).2]
      rw [p2] at t1 t2
      exact ⟨t1.trans ((mx_congr e).trans (hR.next j hj true _ _ (hL p hp').1).symm), t2.congr e, n₁ _ _ _ (p6 _ t2.1.1.1 t2.1.1.2).2 t3⟩
    · refine a2.trans ?_
      rw [s₁.weight hL]
      set W := (L.map fun p => R.weight j p.i p.x₀ p.x₁ p.runs).sum with hW
      calc _ ≤ U * ((L.length + W + m + c + 1) + (P₀ + P + ρ + 1)) := Nat.mul_le_mul (by omega) (by omega)
        _ = _ := by ring
  · -- the frozen values
    intro L o hL
    obtain ⟨a1, a2⟩ := frozen_row hf b₁.still s₁ hR hj low (Note := Note true) n₁ hL o
    constructor
    · refine (forall₂_mem a1).imp fun x a ⟨hx, t⟩ => ?_
      have e : ∀ y, R.l x.1 ≤ y → y ≤ x.2 → R.F j false x.1 y + f.M true y x.2 = R.iceGoal j x.1 x.2 y := fun y y1 y2 => by
        show _ = R.F j false _ _ + R.M j true _ _
        rw [rawT _ _ ((shape_pair hR hj (hL x hx)).2 y y1 y2).2]
      exact ⟨t.val.trans (mx_congr e), t.site.congr e, t.note⟩
    · refine a2.trans ?_
      calc _ ≤ U * ((L.length + c + 1) + (P₀ + P + ρ + 1)) := Nat.mul_le_mul (by omega) (by omega)
        _ = _ := by ring
  · -- the old values
    intro i y hy
    refine ⟨(before i y hy).1, (before i y hy).2.trans (le_trans ?_ hU)⟩
    have : κ + 6 ≤ (lg n + 9) * (κ + 6) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  · -- the change of the frozen values
    obtain ⟨v1, v2, -⟩ := product_value hR hj fun x y => (raw x y).1
    have size : (R.shape j).hi - (R.shape j).lo ≤ 2 ^ (K.b + 2) := by
      have a := b₁.family.small.1
      rw [s₁.names.1, s₁.names.2.1] at a
      have b : ((n : ℕ) : ℤ) = 2 ^ K.b := by rw [hn]; push_cast; rfl
      have c : (2 : ℤ) ^ (K.b + 2) = 4 * 2 ^ K.b := by ring
      have d : (0 : ℤ) < 2 ^ K.b := by positivity
      show R.n₁ + 1 - R.a j ≤ _
      omega
    have key := prodScreen_narrow (factors_good hR hj raw) v2 (shape_good hR hj) v1 (iced_masks hR hj way) size w
    have eN : (∑ k ∈ Finset.range 2, if k = 0 then 0 else φ * c) + 2 * c = (φ + 2) * c := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, if_pos rfl, if_neg one_ne_zero]; ring
    rw [eN] at key
    have eρ : prodρ 2 (X * (P₀ + P)) (fun k => if k = 0 then 0 else ρ) = 8 * (X * (P₀ + P)) + ρ := by
      unfold prodρ
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, if_pos rfl, if_neg one_ne_zero]; ring
    have bl : K.b + 2 ≤ lg n + 1 := by
      have := DynLIS.CubeBlock.K3.lt_two_pow_lg n
      have : 2 ^ K.b < 2 ^ lg n := by omega
      have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 this
      omega
    have eκ : prodκ 2 (K.b + 2) (κ + 1) (X + 2) ≤ U := by
      refine le_trans ?_ hU
      unfold prodκ
      have : (K.b + 2) * (κ + 1 + 1) ≤ (lg n + 1) * (κ + 6) := Nat.mul_le_mul bl (by omega)
      have e : (lg n + 9) * (κ + 6) = (lg n + 1) * (κ + 6) + 8 * κ + 48 := by ring
      omega
    have final := (key.congr (D' := fun i y => R.Ice j i y - R.F (j + 1) false i y) fun i y hy => ?_).mono eκ le_rfl
    · have rho : prodρ 2 (X * (P₀ + P)) (fun k => if k = 0 then 0 else ρ) ≤ U * c + U * (P₀ + P + ρ + 1) := by
        rw [eρ]
        have : 8 * (X * (P₀ + P)) ≤ U * (P₀ + P) := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
        have : ρ ≤ U * ρ := Nat.le_mul_of_pos_left _ (by omega)
        have : U * (P₀ + P + ρ + 1) = U * (P₀ + P) + U * ρ + U := by ring
        omega
      exact ⟨fun L a b => ⟨(final.points L a b).1, (final.points L a b).2.trans (Nat.add_le_add_left rho _)⟩, fun L a b => ⟨(final.test L a b).1, (final.test L a b).2.1, (final.test L a b).2.2.trans (Nat.add_le_add_left rho _)⟩⟩
    · show R.Ice j i y - R.F (j + 1) false i y = iced R j (f.M true) i y - iced R j (f.M false) i y
      have sp := (shape_pair hR hj hy).2
      rw [hR.next j hj false i y hy]
      refine congrArg₂ _ (mx_congr fun x x1 x2 => ?_) (mx_congr fun x x1 x2 => ?_)
      · show R.F j false _ _ + R.M j true _ _ = _
        rw [rawT _ _ (sp x x1 x2).2]
      · show R.F j false _ _ + R.M j false _ _ = _
        rw [(raw x y).2 (sp x x1 x2).2 false]

end RangeLIS.Curve.One
