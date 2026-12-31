import RangeLIS.Curve.GTold
import RangeLIS.Curve.GCallCost

/-!
# One group: **one batch of different requests** (`onceGood`), from the theorem on corrected maxima

**Paper:** `lem:group-points`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.One

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat Rising)
open RangeLIS.Curve.High (mx First Legs low sumL sumL_le sumL_const sumL_add Ans solve high_terms)
open RangeLIS.Curve.Pass (Probe Hit)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (Cheap)

variable {σ τ α : Type} {N : Nums} {V : View σ τ} {G : Stand σ τ} {Φ : Family} {M : Mat} {n k r q miss κ B : ℕ} {L : List Probe} {C : Call σ τ} {t : ℕ} {Ds : List (CellS σ τ)}

/-! ### The search -/

/-- The sum of the counts in the bound of H. -/
theorem count_fit {b w k F v e κ r E B : ℕ} (hF : F ≤ (r + 1) ^ E * (κ + 1) * (b + w + k + 1) + (r + 1) ^ E * B) (hv : v ≤ 2 * (r + 1) ^ 2 * b) (he : e ≤ κ * (2 * (r + 1) ^ 2 * b) + B) :
    1 + b + (b + w) + k + F + (v + e) ≤ 5 * (κ + 1) * (r + 1) ^ (E + 2) * (b + w + k + B + 1) := by
  set T := b + w + k + B + 1 with hT
  have r1 : 1 ≤ (r + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have r2 : 1 ≤ (r + 1) ^ E := Nat.one_le_pow _ _ (Nat.succ_pos _)
  set X := (κ + 1) * (r + 1) ^ (E + 2) * T with hX
  have a1 : T ≤ X := Nat.le_mul_of_pos_left _ (by positivity)
  have a2 : (κ + 1) * (2 * (r + 1) ^ 2 * b) ≤ 2 * ((κ + 1) * (r + 1) ^ (E + 2) * b) := by
    have : (r + 1) ^ 2 ≤ (r + 1) ^ (E + 2) := Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
    calc _ = 2 * ((κ + 1) * (r + 1) ^ 2 * b) := by ring
      _ ≤ _ := by gcongr
  have a3 : (r + 1) ^ E ≤ (κ + 1) * (r + 1) ^ (E + 2) := by
    calc (r + 1) ^ E = 1 * (r + 1) ^ E := by ring
      _ ≤ _ := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
  have a4 : (r + 1) ^ E * B ≤ (κ + 1) * (r + 1) ^ (E + 2) * B := Nat.mul_le_mul_right _ a3
  have a5 : (r + 1) ^ E * (κ + 1) * (b + w + k + 1) ≤ (κ + 1) * (r + 1) ^ (E + 2) * (b + w + k + 1) := by
    refine Nat.mul_le_mul_right _ ?_
    rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
  have a6 : (κ + 1) * (r + 1) ^ (E + 2) * b ≤ X := Nat.mul_le_mul_left _ (by omega)
  have a7 : (κ + 1) * (r + 1) ^ (E + 2) * (b + w + k + 1) + (κ + 1) * (r + 1) ^ (E + 2) * B = X := by rw [hX, hT]; ring
  have a8 : v + κ * (2 * (r + 1) ^ 2 * b) ≤ (κ + 1) * (2 * (r + 1) ^ 2 * b) := by rw [Nat.add_mul, Nat.one_mul]; omega
  have fin : 5 * (κ + 1) * (r + 1) ^ (E + 2) * T = 5 * X := by rw [hX]; ring
  rw [fin]
  have a9 : 1 + b + (b + w) + k + B ≤ 2 * T := by omega
  omega

/-- The price of H for one call. -/
theorem price_fit' {Cc U r E t l D s c T κ : ℕ} (h : s ≤ Cc * (U * (r + 1) ^ E) * (t + 1) ^ 3 * (l + 1) ^ 3 * (D + 1) ^ 3 * (r * (r * r) + 1) * c) (hc : c ≤ 5 * (κ + 1) * (r + 1) ^ (E + 2) * T) (ht : t ≤ r * r) (hl : l ≤ r) (hD : D ≤ r) :
    s ≤ 5 * Cc * U * (κ + r + 1) ^ (2 * E + 18) * T := by
  have t1 : t + 1 ≤ (r + 1) ^ 2 := by nlinarith
  have r3 : r * (r * r) + 1 ≤ (r + 1) ^ 3 := by nlinarith [Nat.zero_le (r ^ 2)]
  calc s ≤ Cc * (U * (r + 1) ^ E) * ((r + 1) ^ 2) ^ 3 * (r + 1) ^ 3 * (r + 1) ^ 3 * (r + 1) ^ 3 * (5 * (κ + 1) * (r + 1) ^ (E + 2) * T) := h.trans (by gcongr)
    _ = 5 * Cc * U * ((κ + 1) * (r + 1) ^ (2 * E + 17)) * T := by ring
    _ ≤ 5 * Cc * U * ((κ + r + 1) * (κ + r + 1) ^ (2 * E + 17)) * T := by gcongr <;> omega
    _ = _ := by ring

theorem num_range (l : List α) : ((l.zipIdx 0).map Prod.swap).map Prod.fst = List.range l.length := by
  rw [List.map_map]
  have : (Prod.fst ∘ Prod.swap : α × ℕ → ℕ) = Prod.snd := rfl
  rw [this, List.zipIdx_map_snd, List.range_eq_range']

/-- The search of one call. -/
def Call.search [Inhabited σ] (C : Call σ τ) (t : ℕ) (N : Nums) (V : View σ τ) : Steps (List (Ans ℕ)) :=
  solve C.reads C.box (fun i => (C.req i).j) N.L (fun i => (C.req i).x₀) (fun i => (C.req i).x₁) V.d V.e C.J.size (List.range C.A.size) N.D (t * (N.L + 2) + 1)

/-- The end of `onceT`, for the numbers `vis` of the visited layers. -/
def endT [Inhabited σ] (N : Nums) (V : View σ τ) (c : Call σ τ × ℕ) (vis : List ℕ) : Steps (List (Hit (Notes ℕ))) := do
  let R ← solve c.1.reads c.1.box (fun i => (c.1.req i).j) N.L (fun i => (c.1.req i).x₀) (fun i => (c.1.req i).x₁) V.d V.e c.1.J.size vis N.D (c.2 * (N.L + 2) + 1)
  let R ← sortT (fun a b : Ans ℕ => decide (a.i ≤ b.i)) R
  traverseL (hitT c.1) R

theorem onceT_end [Inhabited σ] (N : Nums) (V : View σ τ) (L : List Probe) : onceT N V L = (do
    let c ← callT N V L
    let vis ← numT 0 c.1.A.toList
    let vis ← mapL Prod.fst vis.1
    endT N V c vis) := rfl

theorem endT_eq [Inhabited σ] (N : Nums) (V : View σ τ) (c : Call σ τ × ℕ) : endT N V c (List.range c.1.A.size) = (do
    let R ← c.1.search c.2 N V
    let R ← sortT (fun a b : Ans ℕ => decide (a.i ≤ b.i)) R
    traverseL (hitT c.1) R) := rfl

theorem onceT_eq [Inhabited σ] (N : Nums) (V : View σ τ) (L : List Probe) :
    let c := (callT N V L).val
    let R := sortT (fun a b : Ans ℕ => decide (a.i ≤ b.i)) (c.1.search c.2 N V).val
    (onceT N V L).val = R.val.map (fun a => (hitT c.1 a).val) ∧
      (onceT N V L).cost = (callT N V L).cost + 2 * (c.1.A.size + 1) + (c.1.search c.2 N V).cost + R.cost + (traverseL (hitT c.1) R.val).cost := by
  intro c R
  have v : (mapL Prod.fst (numT 0 c.1.A.toList).val.1).val = List.range c.1.A.size := by rw [val_mapL, (numT_eq _ _).1]; exact num_range _
  have l : (mapL Prod.fst (numT 0 c.1.A.toList).val.1).cost = c.1.A.size + 1 := by rw [cost_mapL, (numT_eq _ _).1, List.length_map, List.length_zipIdx, Array.length_toList]
  have l' : (numT 0 c.1.A.toList).cost = c.1.A.size + 1 := by rw [(numT_eq _ _).2, Array.length_toList]
  rw [onceT_end]
  constructor
  · rw [val_bind, val_bind, val_bind, v, endT_eq, val_bind, val_bind, val_traverseL]
  · rw [cost_bind, cost_bind, cost_bind, v, l, l', endT_eq, cost_bind, cost_bind]
    ring

theorem reads_mono [Inhabited σ] {g : High.Group ℕ} {E : High.Reads ℕ σ} {I : ℕ → σ → (ℤ → ℤ) → Prop} {F p p' : ℕ} (h : E.Good g I F p) (le : p ≤ p') : E.Good g I F p' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨fun c h => (h1 c h).mono le, fun c h i a b => ⟨(h2 c h i a b).1, (h2 c h i a b).2.trans le⟩, fun c h i a b p x y => ⟨(h3 c h i a b p x y).1, (h3 c h i a b p x y).2.trans le⟩,
    fun c h i a b p x y => ⟨(h4 c h i a b p x y).1, (h4 c h i a b p x y).2.trans le⟩, fun c h i a b s s' x y z p u v => ⟨(h5 c h i a b s s' x y z p u v).1, (h5 c h i a b s s' x y z p u v).2.trans le⟩,
    fun qs h => ⟨(h6 qs h).1, (h6 qs h).2.1, (h6 qs h).2.2.trans (Nat.mul_le_mul_right _ le)⟩, fun qs h h' => ⟨(h7 qs h h').1, (h7 qs h h').2.trans (Nat.mul_le_mul_right _ le)⟩,
    fun qs h h' => ⟨(h8 qs h h').1, (h8 qs h h').2.trans (Nat.mul_le_mul_right _ le)⟩⟩

/-- What is known of the answers of the search. -/
structure Found (Φ : Family) (G : Stand σ τ) (M : Mat) (V : View σ τ) (N : Nums) (C : Call σ τ) (miss b : ℕ) (R : List (Ans ℕ)) : Prop where
  right : ∀ a ∈ R, 0 ≤ a.i ∧ a.i < (groupOf Φ G M V C).b ∧ (groupOf Φ G M V C).Right N.D miss a
  all : ∀ i, 0 ≤ i → i < (groupOf Φ G M V C).b → ∃ a ∈ R, a.i = i
  length : R.length = b

/-- **H for the group of a call**, with the reads given. -/
theorem search_spec : ∃ Cc : ℕ, ∀ (σ τ : Type) [Inhabited σ] (N : Nums) (V : View σ τ) (G : Stand σ τ) (Φ : Family) (M : Mat) (n k r q miss κ B : ℕ) (L : List Probe) (C : Call σ τ) (t : ℕ) (Ds : List (CellS σ τ)) (I : ℕ → σ → (ℤ → ℤ) → Prop) (F pr : ℕ),
    Base N V G Φ M n k r q miss κ B → Listed Φ M L → Called N G Φ n r L C t Ds → L.length < 2 ^ N.D → C.reads.Good (groupOf Φ G M V C) I F pr → 1 ≤ pr →
      Found Φ G M V N C miss L.length (C.search t N V).val ∧
      (C.search t N V).cost ≤ Cc * pr * (t + 1) ^ 3 * (N.L + 1) ^ 3 * (N.D + 1) ^ 3 * (r * (r * r) + 1) * (1 + L.length + (L.length + (L.map Φ.weight).sum) + k + F + (C.A.size + sumL (List.range C.A.size) (eventsOf G C))) := by
  obtain ⟨Cc, hH⟩ := high_terms
  refine ⟨Cc, fun σ τ _ N V G Φ M n k r q miss κ B L C t Ds I F pr hB hL hc hl hI hp => ?_⟩
  have hb : (groupOf Φ G M V C).b = L.length := by show ((C.J.size : ℕ) : ℤ) = _; rw [hc.size]
  have limits : ∀ x ∈ (groupOf Φ G M V C).vis, ((groupOf Φ G M V C).box x).p1 - ((groupOf Φ G M V C).box x).p0 + 2 ≤ 2 ^ N.L ∧ 100 * (N.D + 1) * (2 * k + 4 * eventsOf G C x + 1) ≤ 2 ^ N.L := fun x hx => by
    obtain ⟨Y, D, a⟩ := vis_at hc hx
    obtain ⟨l1, l2⟩ := hB.nums.limit
    have p := hB.view.pivots D a.mem Y.lay a.lay
    constructor
    · rw [a.box]
      have : ((n + 2 : ℕ) : ℤ) ≤ ((2 ^ N.L : ℕ) : ℤ) := by exact_mod_cast l1
      push_cast at this
      show Y.lay.p₁ - Y.lay.p₀ + 2 ≤ _
      omega
    · refine le_trans (Nat.mul_le_mul_left _ ?_) l2
      have : eventsOf G C x ≤ G.age := by unfold eventsOf; rw [a.at_]; exact min_le_right _ _
      omega
  have hb' : (groupOf Φ G M V C).b < 2 ^ N.D := by rw [hb]; exact_mod_cast hl
  obtain ⟨r1, r2, r3, r4⟩ := hH ℕ σ (groupOf Φ G M V C) C.reads I F (eventsOf G C) _ (clipOf Φ C) Φ.Λ _ t N.D N.L miss pr r (r * r) k _
    (group_ok hB hL hc) (group_dense hB hL hc) hI (group_tree hB hc) (group_low hB hL hc) (group_way hB hL hc) (group_shared hL hc) (group_events hB hc) hp hb' limits
  have e1 : max 0 (groupOf Φ G M V C).b = (L.length : ℤ) := by rw [hb]; exact max_eq_right (Int.natCast_nonneg _)
  have e2 : (groupOf Φ G M V C).b.toNat = L.length := by rw [hb]; exact Int.toNat_natCast _
  rw [e1] at r3
  have e : (sumL (groupOf Φ G M V C).vis fun x => 1 + eventsOf G C x) = C.A.size + sumL (List.range C.A.size) (eventsOf G C) := by
    rw [sumL_add, sumL_const, Nat.mul_one]
    exact congrArg (· + _) List.length_range
  rw [e, e2] at r4
  exact ⟨⟨r1, r2, Int.ofNat.inj r3⟩, r4⟩

/-- The counts of a call, for `count_fit`. -/
theorem search_counts (hB : Base N V G Φ M n k r q miss κ B) (hc : Called N G Φ n r L C t Ds) :
    C.A.size ≤ 2 * (r + 1) ^ 2 * L.length ∧ sumL (List.range C.A.size) (eventsOf G C) ≤ κ * (2 * (r + 1) ^ 2 * L.length) + B := by
  have ls := loads_sum hB hc
  obtain ⟨s1, s2⟩ := hc.short
  have s3 : C.A.size + C.O.size ≤ 2 * (r + 1) ^ 2 * L.length := by
    have : r * r + r ≤ 2 * (r + 1) ^ 2 := by nlinarith
    calc _ ≤ (r * r + r) * L.length := by rw [Nat.add_mul]; exact Nat.add_le_add s1 s2
      _ ≤ _ := Nat.mul_le_mul_right _ this
  have ev : sumL (List.range C.A.size) (eventsOf G C) ≤ sumL C.A.toList fun Y => G.w Y.lay.name :=
    (le_of_eq (range_sum C.A fun Y => min (G.w Y.lay.name) G.age)).trans (sumL_le fun Y _ => min_le_left _ _)
  have := Nat.mul_le_mul_left κ s3
  exact ⟨by omega, by omega⟩

/-- **The search is right**, and what it costs. -/
theorem search_good : ∃ (P : Price) (E : ℕ), ∀ (σ τ : Type) [Inhabited σ] (N : Nums) (V : View σ τ) (G : Stand σ τ) (Φ : Family) (M : Mat) (n k r q miss κ B : ℕ) (L : List Probe),
    Base N V G Φ M n k r q miss κ B → Listed Φ M L → L.IsChain (fun p p' => (p.i, p.j) ≠ (p'.i, p'.j)) →
      Found Φ G M V N (callT N V L).val.1 miss L.length ((callT N V L).val.1.search (callT N V L).val.2 N V).val ∧
      ((callT N V L).val.1.search (callT N V L).val.2 N V).cost ≤ P.unit n κ * (κ + r + 1) ^ E * (L.length + (L.map Φ.weight).sum + k + B + 1) := by
  obtain ⟨P₁, E, hR⟩ := readsGood
  obtain ⟨Cc, hH⟩ := search_spec
  obtain ⟨P, hP⟩ : Cheap fun n κ => 5 * Cc * (P₁.unit n κ + 1) := by cheap
  refine ⟨P, 2 * E + 18, fun σ τ _ N V G Φ M n k r q miss κ B L hB hL hne => ?_⟩
  have hc := called hB hL
  have hR := hR σ τ N V G Φ M n k r q miss κ B L hB hL hne
  dsimp only at hR hc
  generalize (callT N V L).val.1 = C at *
  generalize (callT N V L).val.2 = t at *
  obtain ⟨I, F, hI, hF⟩ := hR
  have hl := list_short hB.family hL hne
  obtain ⟨h1, h2⟩ := hH σ τ N V G Φ M n k r q miss κ B L C t _ I F ((P₁.unit n κ + 1) * (r + 1) ^ E) hB hL hc (by have := hB.nums.requests; omega) (reads_mono hI (Nat.mul_le_mul_right _ (Nat.le_succ _))) (Nat.mul_pos (Nat.succ_pos _) (by positivity))
  obtain ⟨c1, c2⟩ := search_counts hB hc
  refine ⟨h1, (price_fit' h2 (count_fit hF c1 c2) hc.top hB.nums.small.2 hB.nums.small.1).trans ?_⟩
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hP n κ))

/-! ### The answers in order -/

/-- The sorted answers are the answers to the requests, one by one. -/
theorem found_sorted (hc : Called N G Φ n r L C t Ds) {R S : List (Ans ℕ)} (h : Found Φ G M V N C miss L.length R) (hp : S.Perm R) (hs : S.Pairwise fun a b => decide (a.i ≤ b.i) = true) : L = S.map fun a => C.req a.i := by
  have hb : (groupOf Φ G M V C).b = L.length := by show ((C.J.size : ℕ) : ℤ) = _; rw [hc.size]
  have e : S.map Ans.i = (List.range L.length).map fun m : ℕ => (m : ℤ) := by
    have nd : ((List.range L.length).map fun m : ℕ => (m : ℤ)).Nodup := List.nodup_range.map fun a b h => by exact_mod_cast h
    have pm : ((List.range L.length).map fun m : ℕ => (m : ℤ)).Perm (S.map Ans.i) := by
      refine List.Subperm.perm_of_length_le (List.subperm_of_subset nd fun i hi => ?_) (by rw [List.length_map, List.length_map, List.length_range, hp.length_eq, h.length])
      obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hi
      obtain ⟨a, a1, a2⟩ := h.all (m : ℤ) (by omega) (by rw [hb]; have := List.mem_range.1 hm; omega)
      exact List.mem_map.2 ⟨a, hp.mem_iff.2 a1, a2⟩
    refine List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun a b _ _ => le_antisymm) (List.pairwise_map.2 (hs.imp fun h => of_decide_eq_true h)) (List.pairwise_map.2 (List.pairwise_lt_range.imp fun h => by exact_mod_cast h.le)) pm.symm
  have : (S.map fun a => C.req a.i) = (S.map Ans.i).map C.req := by rw [List.map_map]; rfl
  rw [this, e, List.map_map]
  refine List.ext_getElem? fun m => ?_
  by_cases hm : m < L.length
  · have := hc.get (m : ℤ) (by omega) (by omega)
    rw [Int.toNat_natCast] at this
    rw [this]; simp [hm]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]

/-! ### One batch -/

/-- The sum of the costs of one batch. -/
theorem once_fit {c g u κ r E U b w k B a t cs ss os hs ln : ℕ} (hu : u = κ + r + 1) (h1 : cs ≤ c * (g + 1) * u ^ 3 * (b + w + 1)) (h2 : a ≤ r * r * b) (h3 : ss ≤ U * u ^ E * (b + w + k + B + 1))
    (h4 : os ≤ (12 * ln + 13) * (b + 1)) (hl : ln ≤ g + 1) (h5 : hs ≤ (t + 2) * b + 1) (h6 : t ≤ r * r) :
    cs + 2 * (a + 1) + ss + os + hs ≤ (U + (c + 40) * (g + 1)) * u ^ (E + 3) * (b + w + k + B + 1) := by
  set T := b + w + k + B + 1 with hT
  have u1 : 1 ≤ u := by omega
  have ru : r ≤ u := by omega
  have rr : r * r ≤ u ^ 3 := by
    calc r * r ≤ u * u := Nat.mul_le_mul ru ru
      _ = u ^ 2 := by ring
      _ ≤ _ := Nat.pow_le_pow_right u1 (by norm_num)
  have e3 : u ^ 3 ≤ u ^ (E + 3) := Nat.pow_le_pow_right u1 (by omega)
  set X := (g + 1) * u ^ (E + 3) * T with hX
  have a0 : T ≤ X := Nat.le_mul_of_pos_left _ (by positivity)
  have a1 : cs ≤ c * X := by
    calc cs ≤ c * (g + 1) * u ^ 3 * (b + w + 1) := h1
      _ ≤ c * (g + 1) * u ^ (E + 3) * T := by gcongr; omega
      _ = c * X := by rw [hX]; ring
  have a2 : r * r * b ≤ X := by
    calc r * r * b ≤ u ^ (E + 3) * T := Nat.mul_le_mul (rr.trans e3) (by omega)
      _ ≤ X := by rw [hX, Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)
  have a3 : ss ≤ U * u ^ (E + 3) * T := h3.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right u1 (by omega))))
  have a4 : os ≤ 25 * X := by
    calc os ≤ (25 * (g + 1)) * T := h4.trans (Nat.mul_le_mul (by omega) (by omega))
      _ ≤ (25 * (g + 1)) * (u ^ (E + 3) * T) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by positivity))
      _ = 25 * X := by rw [hX]; ring
  have a5 : hs ≤ 4 * X := by
    have : (t + 2) * b ≤ (r * r + 2) * b := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul (r * r) 2 b] at this
    omega
  have fin : (U + (c + 40) * (g + 1)) * u ^ (E + 3) * T = U * u ^ (E + 3) * T + (c * X + 40 * X) := by rw [hX]; ring
  rw [fin]
  omega

/-- **One batch of different requests** (`OnceGood`). -/
theorem onceGood : ∃ (P : Price) (E : ℕ), OnceGood P E := by
  obtain ⟨P₁, E, hS⟩ := search_good
  obtain ⟨c, hc'⟩ := callT_cost
  obtain ⟨P, hP⟩ : Cheap fun n κ => P₁.unit n κ + (c + 40) * (lg n + 1) := by cheap
  refine ⟨P, E + 3, fun σ τ _ N V G Φ M n k r q miss κ B L hB hL hne => ?_⟩
  have hc := called hB hL
  have hl := list_short hB.family hL hne
  obtain ⟨f, s1⟩ := hS σ τ N V G Φ M n k r q miss κ B L hB hL hne
  have cc := hc' σ τ N V G Φ M n k r q miss κ B L hB hL hl
  obtain ⟨v, e⟩ := onceT_eq N V L
  dsimp only at hc ⊢
  rw [v, e]
  clear v e
  generalize (callT N V L).cost = cs at *
  generalize (callT N V L).val.1 = C at *
  generalize (callT N V L).val.2 = t at *
  obtain ⟨p1, p2, p3⟩ := sortT_spec (fun a b : Ans ℕ => decide (a.i ≤ b.i)) (C.search t N V).val
  have p2 := p2 (fun a b c h1 h2 => by rw [decide_eq_true_eq] at *; omega) (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
  have p3 := p3 (2 * n + 1) (by rw [f.length]; exact hl)
  have hS := found_sorted hc f p1 p2
  have lS : (sortT (fun a b : Ans ℕ => decide (a.i ≤ b.i)) (C.search t N V).val).val.length = L.length := by rw [p1.length_eq, f.length]
  have right : ∀ a ∈ (sortT (fun a b : Ans ℕ => decide (a.i ≤ b.i)) (C.search t N V).val).val, 0 ≤ a.i ∧ a.i < (groupOf Φ G M V C).b ∧ (groupOf Φ G M V C).Right N.D miss a := fun a ha => f.right a (p1.mem_iff.1 ha)
  rw [f.length] at p3
  generalize (sortT (fun a b : Ans ℕ => decide (a.i ≤ b.i)) (C.search t N V).val).cost = os at *
  generalize (sortT (fun a b : Ans ℕ => decide (a.i ≤ b.i)) (C.search t N V).val).val = S at *
  constructor
  · have key : List.Forall₂ (fun p a => Told Φ G M ((N.D + 1) * miss) p.i p.j a) (S.map fun a => C.req a.i) (S.map fun a => (hitT C a).val) := by
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact List.forall₂_same.2 fun a ha => told_of hB hL hc (right a ha).1 (right a ha).2.1 (right a ha).2.2
    rw [← hS] at key; exact key
  · have h5 : (traverseL (hitT C) S).cost ≤ (t + 2) * L.length + 1 := by
      rw [← lS]
      exact cost_traverseL_le _ _ _ fun a ha => by
        rw [(hitT_val C a).2]; exact Nat.succ_le_succ (con_short hB hL hc (right a ha).1 (right a ha).2.1 (right a ha).2.2)
    have ln : lg (2 * n + 1) ≤ lg n + 1 := DynLIS.CubeBlock.K3.lg_le_of_lt (by
      have := DynLIS.CubeBlock.K3.lt_two_pow_lg n
      have e : 2 ^ (lg n + 1) = 2 * 2 ^ lg n := by ring
      omega)
    exact (once_fit rfl cc hc.short.1 s1 p3 ln h5 hc.top).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hP n κ)))

end RangeLIS.Curve.One
