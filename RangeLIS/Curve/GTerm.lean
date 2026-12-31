import RangeLIS.Curve.GLayer

/-!
# One group: the reads of one layer and of one ordinary term (H3, steps 2 and 3)

**Paper:** `lem:peak`.

`Call.Right`: the arrays of the call hold right names and coalesced corrections.  `runsAtT_spec`, `sitesAtT_spec`: all boxes of one layer.
The price of each is a factor without `w` times questions, allowance and variation.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.One

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat Rising Top Wins)
open RangeLIS.BelowHalf.Store (Splits VecGood Vec)
open RangeLIS.Curve.High (mx mx_mem le_mx First Ask sumL sumL_add sumL_mul sumL_const sumL_le sumL_map sumL_cons)
open DynLIS.CubeOuter (Price lg)

variable {σ τ α β : Type}

/-- **The arrays of a call are right**, for old and new inputs `f`, `f'`. -/
def Call.Right (C : Call σ τ) (Name : ℤ → Prop) (f f' : Mat) (n : ℕ) : Prop := ∀ i : ℤ, 0 ≤ i → i < C.J.size → Name (C.req i).i ∧
  ∃ P : List Piece, C.corr i = P.toArray ∧ Runs (fun y => f' (C.req i).i y - f (C.req i).i y) (C.req i).x₀ (C.req i).x₁ P ∧ P.length ≤ n + 1

/-- A question to a layer, as an item. -/
def Call.item (C : Call σ τ) (q : Ask ℕ) : Item := ⟨(C.req q.i).i, C.corr q.i, q.s0, q.s1, q.lo, q.hi⟩

/-- A question lies in the box `z` and in the pivots `p₀ … p₁`, and in the site interval of its request. -/
structure Call.Fits (C : Call σ τ) (z : Box) (p₀ p₁ : ℤ) (q : Ask ℕ) : Prop where
  num : 0 ≤ q.i ∧ q.i < C.J.size
  exit_ : z.c₁ ≤ (C.req q.i).j ∧ (C.req q.i).j ≤ z.c₂
  own : (C.req q.i).x₀ ≤ q.s0 ∧ q.s1 ≤ (C.req q.i).x₁
  sites : z.r₁ ≤ q.s0 ∧ q.s0 ≤ q.s1 ∧ q.s1 ≤ z.r₂
  cols : p₀ ≤ q.lo ∧ q.lo ≤ q.hi ∧ q.hi ≤ p₁

/-- The questions to one layer are in order. -/
def Call.InTurn (C : Call σ τ) (q q' : Ask ℕ) : Prop := (C.req q.i).j ≤ (C.req q'.i).j ∧ q.s1 ≤ q'.s0 ∧ q.hi ≤ q'.lo

theorem sum_num (f : α → ℕ) (L : List α) (k : ℕ) : sumL ((L.zipIdx k).map Prod.swap) (fun q => f q.2) = sumL L f := by
  have := sumL_map (h := Prod.snd) (l := (L.zipIdx k).map Prod.swap) (f := f)
  rw [num_snd] at this
  exact this.symm

theorem many_map (g : α → List Piece) (L : List α) : many (L.map g) = sumL L fun x => (g x).length := by simp only [many, sumL, List.map_map, Function.comp_def]

theorem forall_zip {γ δ : Type} {R : α → β → Prop} {R' : α → δ → Prop} {F : α → γ} {H : γ × β → δ} (h : ∀ q b, R q b → R' q (H (F q, b))) : ∀ {L : List α} {A : List β}, List.Forall₂ R L A → List.Forall₂ R' L (((L.map F).zip A).map H)
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons a b => .cons (h _ _ a) (forall_zip h b)

theorem forall_num {R : α → β → Prop} {L : List α} {k : ℕ} {g : ℕ × α → β} (h : ∀ q ∈ (L.zipIdx k).map Prod.swap, R q.2 (g q)) : List.Forall₂ R L (((L.zipIdx k).map Prod.swap).map g) := by
  conv => arg 2; rw [← num_snd L k]
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
  exact h

variable {C : Call σ τ} {Name : ℤ → Prop} {f f' : Mat} {n d w m κ : ℕ}

theorem item_ok (hC : C.Right Name f f' n) {z : Box} {p₀ p₁ : ℤ} {q : Ask ℕ} (hq : C.Fits z p₀ p₁ q) (hz : z.r₂ - z.r₁ ≤ n) (hp : p₁ - p₀ ≤ n) : (C.item q).Ok (full z.r₁ z.r₂ p₀ p₁) Name f f' n := by
  obtain ⟨h1, P, h2, h3, h4⟩ := hC q.i hq.num.1 hq.num.2
  have a := hq.sites
  have b := hq.cols
  refine ⟨h1, box_full.2 ⟨⟨a.2.1, b.2.1⟩, ⟨a.1, a.2.2⟩, b.1, b.2.2⟩, ⟨P, _, _, h2, h3, h4, hq.own.1, hq.own.2⟩, ?_⟩
  simp only [Call.item]; omega

/-- Listing, allowance and variation of the questions to one layer. -/
def Call.load (C : Call σ τ) (f f' : Mat) (qs : List (Ask ℕ)) : ℕ := sumL qs fun q => (C.item q).move f f'

/-! ### All boxes of one layer -/

/-- The factor of one box in `oneT`. -/
def oneF (u d κ : ℕ) : ℕ := 2 * runsF (d + 1) (κ + 3 * u + 2) + 4 * u + 10

/-- The factor of `runsAtT`. -/
def layerF (u l d κ : ℕ) : ℕ := oneF u d κ + 4 * runsF (d + 1) κ + linesF d κ + 2 * l + 2 * κ + 6 * d + 50

/-- The program, with the private optimizers written as items. -/
theorem runsAtT_eq {c : ℕ} {Y : Seen σ τ} (hY : C.A[c]? = some Y) (qs : List (Ask ℕ)) :
    let N := (qs.zipIdx 0).map Prod.swap
    let X := manyRunsT Y.lay.first.change C.d (N.map fun q => (ownT Y.lay.first (q.1, C.item q.2)).val.job)
    let Z := N.map fun q => (oneT C.d (ownT Y.lay.first (q.1, C.item q.2)).val).val
    let E := linesT Y.lay.last C.d (qs.map fun q => (⟨q.lo, q.hi, (C.req q.i).j⟩ : Line))
    (C.runsAtT c qs).val = (sumT X.val Z E.val).val ∧
      (C.runsAtT c qs).cost = (qs.length + 1) + ((sumL N fun q => (ownT Y.lay.first (q.1, C.item q.2)).cost) + N.length + 1) +
        ((sumL N fun q => (oneT C.d (ownT Y.lay.first (q.1, C.item q.2)).val).cost) + N.length + 1) + (N.length + 1) + X.cost + (qs.length + 1) + E.cost + (sumT X.val Z E.val).cost := by
  intro N X Z E
  have hN : N = (qs.zipIdx 0).map Prod.swap := rfl
  constructor
  · simp only [Call.runsAtT, hY, val_bind, (numT_eq _ _).1, val_traverseL, val_mapL]
    rw [← hN]
    simp only [List.map_map]; rfl
  · simp only [Call.runsAtT, hY, cost_bind, val_bind, (numT_eq _ _).1, (numT_eq _ _).2, val_traverseL, cost_traverseL, val_mapL, cost_mapL]
    rw [← hN]
    simp only [X, Z, E, List.map_map, List.length_map, ownT, Call.item, sumL, Function.comp_def]
    omega

/-- The sum of all costs. -/
theorem layer_count {u l d κ q w v c x1 x2 x3 x4 y1 y2 y5 z : ℕ} (hc : c ≤ w) (t1 : x3 ≤ q * (2 * l + κ + 7) + v * (κ + 4)) (t2 : x4 ≤ (q + v) * oneF u d κ) (t3 : y5 ≤ q + 2 * v) (b2 : y1 ≤ q + 4 * c)
    (b3 : x1 ≤ runsF (d + 1) κ * (q + c + w + w + 1)) (e2 : y2 ≤ d * (q + 2 * w)) (e3 : x2 ≤ linesC d q κ w w) (hz : z ≤ 3 * (y1 + y5 + y2) + 4 * q + 1) :
    (q + 1) + (x3 + q + 1) + (x4 + q + 1) + (q + 1) + x1 + (q + 1) + x2 + z ≤ layerF u l d κ * (q + w + v + 1) := by
  obtain ⟨T, hT⟩ : ∃ T, T = q + w + v + 1 := ⟨_, rfl⟩
  have e3' := e3.trans (linesC_le (T := T) (by omega) (by omega) (by omega) (by omega))
  rw [← hT]
  have u1 : x3 ≤ T * (2 * l + κ + 7) + T * (κ + 4) := t1.trans (by gcongr <;> omega)
  have u2 : x4 ≤ T * oneF u d κ := t2.trans (by gcongr; omega)
  have u3 : x1 ≤ 2 * (runsF (d + 1) κ * (2 * T)) := b3.trans (by rw [← Nat.mul_assoc, Nat.mul_comm 2, Nat.mul_assoc]; gcongr; omega)
  have u4 : y2 ≤ d * (2 * T) := e2.trans (by gcongr; omega)
  have key : layerF u l d κ * T = T * oneF u d κ + 2 * (runsF (d + 1) κ * (2 * T)) + linesF d κ * T + (T * (2 * l + κ + 7) + T * (κ + 4)) + 3 * (d * (2 * T)) + 39 * T := by unfold layerF; ring
  rw [key]
  omega

set_option maxHeartbeats 800000 in
/-- **All boxes of one layer**: the runs of `C*_i - R_i + E_i` (H3, step 3). -/
theorem runsAtT_spec {P₁ : Price} (h₁ : VecGood Vec.Is P₁) {c : ℕ} {Y : Seen σ τ} {K : High.Legs} (hY : C.A[c]? = some Y) (good : Y.lay.Good Y.box Name f K κ w m) (hC : C.Right Name f f' n)
    (hd : 2 * n + 2 ≤ 2 ^ C.d ∧ C.d ≤ lg n + 1) (hz : Y.box.r₂ - Y.box.r₁ ≤ n) (hp : Y.lay.p₁ - Y.lay.p₀ ≤ n) {qs : List (Ask ℕ)} (hq : ∀ q ∈ qs, C.Fits Y.box Y.lay.p₀ Y.lay.p₁ q) (ord : qs.Pairwise C.InTurn) :
    List.Forall₂ (fun q R => Runs (fun p => (mx q.s0 q.s1 fun x => f' (C.req q.i).i x + K.A x p) - (mx q.s0 q.s1 fun x => f (C.req q.i).i x + K.A0 x p) + (K.C p (C.req q.i).j - K.C0 p (C.req q.i).j)) q.lo q.hi R) qs (C.runsAtT c qs).val ∧
      (C.runsAtT c qs).cost ≤ layerF (P₁.unit n 0) (lg n) C.d κ * (qs.length + w + C.load f f' qs + 1) := by
  have pow : ((2 * n + 2 : ℕ) : ℤ) ≤ (2 : ℤ) ^ C.d := by exact_mod_cast hd.1
  push_cast at pow
  obtain ⟨c', c1, -, pa⟩ := good.first.path
  set N := (qs.zipIdx 0).map Prod.swap with hN
  have mem : ∀ q ∈ N, q.2 ∈ qs := fun q h => List.mem_of_getElem? (mem_num h).2
  have ok : ∀ q ∈ qs, (C.item q).Ok (full Y.box.r₁ Y.box.r₂ Y.lay.p₀ Y.lay.p₁) Name f f' n := fun q h => item_ok hC (hq q h) hz hp
  have own := fun q (h : q ∈ N) => ownT_spec (d := C.d) good.first (ok _ (mem q h)) q.1
  -- the change of the first leg
  obtain ⟨b1, b2, b3⟩ := items_runs (L := qs.map C.item) (d := C.d) (f' := f') good.first good.first.change pa hd.1 (fun x hx => by obtain ⟨q, h, rfl⟩ := List.mem_map.1 hx; exact ok q h)
    (List.pairwise_map.2 (ord.imp fun h => ⟨h.2.1, h.2.2⟩))
  rw [num_map, List.map_map, List.forall₂_map_left_iff] at b1
  rw [num_map, List.map_map, List.length_map] at b2 b3
  -- the change of the weights
  have g0 := fun q (h : q ∈ N) => by
    have o := (ok _ (mem q h)).small
    have e := (ok _ (mem q h)).box.1
    exact oneT_spec h₁ (d := C.d) (n := n) (own q h).1 (rising_box pa.rising.1 (ok _ (mem q h)).box) ⟨e.1, o.1, by omega⟩ ⟨e.2, o.2, by omega⟩ hd.2
  -- the change of the second leg
  obtain ⟨e1, e2, e3⟩ := linesT_spec (d := C.d) (L := qs.map fun q => (⟨q.lo, q.hi, (C.req q.i).j⟩ : Line)) good.last
    (fun x hx => by
      obtain ⟨q, h, rfl⟩ := List.mem_map.1 hx
      have a := (hq q h).cols
      have b := (hq q h).exit_
      exact box_full.2 ⟨⟨a.2.1, le_rfl⟩, ⟨a.1, a.2.2⟩, b⟩)
    (fun x hx => by
      obtain ⟨q, h, rfl⟩ := List.mem_map.1 hx
      have a := (hq q h).cols
      dsimp only; omega)
    (List.pairwise_map.2 (List.pairwise_map.2 (ord.imp fun h => ⟨h.2.2, h.1⟩)))
  rw [List.forall₂_map_left_iff] at e1
  rw [List.length_map] at e2 e3
  obtain ⟨val, cost⟩ := runsAtT_eq hY qs
  rw [← hN] at val cost
  have hNl : N.length = qs.length := by simp [hN]
  obtain ⟨s1, s2⟩ := sumT_spec (α := Ask ℕ) (lo := Ask.lo) (hi := Ask.hi)
    (f₁ := fun q p => (mx q.s0 q.s1 fun x => f' (C.req q.i).i x + K.A x p) - mx q.s0 q.s1 fun x => f' (C.req q.i).i x + K.A0 x p)
    (f₂ := fun q p => (mx q.s0 q.s1 fun x => f' (C.req q.i).i x + K.A0 x p) - mx q.s0 q.s1 fun x => f (C.req q.i).i x + K.A0 x p)
    (f₃ := fun q p => K.C p (C.req q.i).j - K.C0 p (C.req q.i).j) qs _ _ _ (fun q h => (hq q h).cols.2.1)
    (b1.imp fun q R h => h.1) (forall_num (k := 0) fun q h => (g0 q h).1.1) e1
  rw [val, cost]
  refine ⟨s1.imp fun q R h => ⟨splits_congr (fun p _ _ => by ring) h.1, h.2⟩, ?_⟩
  -- the counts
  set v := C.load f f' qs with hv
  have hvN : (sumL N fun q => (C.item q.2).move f f') = v := sum_num (fun q => (C.item q).move f f') qs 0
  have t1 : (sumL N fun q => (ownT Y.lay.first (q.1, C.item q.2)).cost) ≤ qs.length * (2 * lg n + κ + 7) + v * (κ + 4) := by
    calc _ ≤ sumL N fun q => (2 * lg n + κ + 7) + (C.item q.2).move f f' * (κ + 4) := sumL_le fun q h => (own q h).2
      _ = _ := by rw [sumL_add, sumL_const, sumL_mul, hvN, hNl]
  have t2 : (sumL N fun q => (oneT C.d (ownT Y.lay.first (q.1, C.item q.2)).val).cost) ≤ (qs.length + v) * oneF (P₁.unit n 0) C.d κ := by
    calc _ ≤ sumL N fun q => oneF (P₁.unit n 0) C.d κ + (C.item q.2).move f f' * oneF (P₁.unit n 0) C.d κ := sumL_le fun q h => ((g0 q h).2.2.trans (le_of_eq (by unfold oneF Item.move; ring)))
      _ = _ := by rw [sumL_add, sumL_const, sumL_mul, hvN, hNl]; ring
  have t3 : many (N.map fun q => (oneT C.d (ownT Y.lay.first (q.1, C.item q.2)).val).val) ≤ qs.length + 2 * v := by
    rw [many_map]
    calc _ ≤ sumL N fun q => 1 + (C.item q.2).move f f' * 2 := sumL_le fun q h => ((g0 q h).2.1.trans (le_of_eq (by unfold Item.move; ring)))
      _ = _ := by rw [sumL_add, sumL_const, sumL_mul, hvN, hNl]; ring
  have b2' : many (manyRunsT Y.lay.first.change C.d (N.map fun q => (ownT Y.lay.first (q.1, C.item q.2)).val.job)).val ≤ qs.length + 4 * c' := b2
  have b3' : (manyRunsT Y.lay.first.change C.d (N.map fun q => (ownT Y.lay.first (q.1, C.item q.2)).val.job)).cost ≤ runsF (C.d + 1) κ * (qs.length + c' + w + w + 1) := b3
  have e2' : many (linesT Y.lay.last C.d (qs.map fun q => (⟨q.lo, q.hi, (C.req q.i).j⟩ : Line))).val ≤ C.d * (qs.length + 2 * w) := e2
  rw [hNl]
  exact layer_count c1 t1 t2 t3 b2' b3' e2' e3 s2

/-! ### The least sites of one layer -/

/-- The factor of `sitesAtT` and `lowAtT`. -/
def pointF (l d κ : ℕ) : ℕ := 3 * pointsF (d + 1) κ + 2 * l + 2 * κ + 20

/-- The sum of the costs of `sitesAtT` and `lowAtT`. -/
theorem point_count {l d κ q w v c x1 x3 : ℕ} (hc : c ≤ w) (t1 : x3 ≤ q * (2 * l + κ + 7) + v * (κ + 4)) (b3 : x1 ≤ pointsF (d + 1) κ * (2 * q + c + w + w + 1)) :
    x1 + x3 + 5 * q + 5 ≤ pointF l d κ * (q + w + v + 1) := by
  obtain ⟨T, hT⟩ : ∃ T, T = q + w + v + 1 := ⟨_, rfl⟩
  rw [← hT]
  have u1 : x3 ≤ T * (2 * l + κ + 7) + T * (κ + 4) := t1.trans (by gcongr <;> omega)
  have u3 : x1 ≤ pointsF (d + 1) κ * (3 * T) := b3.trans (by gcongr; omega)
  have key : pointF l d κ * T = pointsF (d + 1) κ * (3 * T) + (T * (2 * l + κ + 7) + T * (κ + 4)) + 9 * T := by unfold pointF; ring
  rw [key]
  omega

theorem sitesAtT_spec {c : ℕ} {Y : Seen σ τ} {K : High.Legs} (hY : C.A[c]? = some Y) (good : Y.lay.Good Y.box Name f K κ w m) (hC : C.Right Name f f' n)
    (hd : 2 * n + 2 ≤ 2 ^ C.d) (hz : Y.box.r₂ - Y.box.r₁ ≤ n) (hp : Y.lay.p₁ - Y.lay.p₀ ≤ n) {qs : List (Ask ℕ)} (hq : ∀ q ∈ qs, C.Fits Y.box Y.lay.p₀ Y.lay.p₁ q ∧ q.lo = q.hi) (ord : qs.Pairwise C.InTurn) :
    List.Forall₂ (fun q x => First q.s0 q.s1 (fun x => f' (C.req q.i).i x + K.A x q.lo) x) qs (C.sitesAtT c qs).val ∧
      (C.sitesAtT c qs).cost ≤ pointF (lg n) C.d κ * (qs.length + w + C.load f f' qs + 1) := by
  obtain ⟨c', c1, -, pa⟩ := good.first.path
  set N := (qs.zipIdx 0).map Prod.swap with hN
  have mem : ∀ q ∈ N, q.2 ∈ qs := fun q h => List.mem_of_getElem? (mem_num h).2
  have ok : ∀ q ∈ qs, (C.item q).Ok (full Y.box.r₁ Y.box.r₂ Y.lay.p₀ Y.lay.p₁) Name f f' n := fun q h => item_ok hC (hq q h).1 hz hp
  have own := fun q (h : q ∈ N) => ownT_spec (d := C.d) good.first (ok _ (mem q h)) q.1
  obtain ⟨b1, b3⟩ := items_points (L := qs.map C.item) (d := C.d) (f' := f') good.first good.first.change pa hd (fun x hx => by obtain ⟨q, h, rfl⟩ := List.mem_map.1 hx; exact ⟨ok q h, (hq q h).2⟩)
    (List.pairwise_map.2 (ord.imp fun h => ⟨h.2.1, h.2.2⟩))
  rw [num_map, List.forall₂_map_left_iff, List.map_map] at b1
  rw [num_map, List.map_map, List.length_map] at b3
  rw [← hN] at b1 b3
  have e : ∀ q ∈ N, privateT Y.lay.first q.1 (C.req q.2.i).i (C.corr q.2.i) q.2.s0 q.2.s1 q.2.lo q.2.lo = ownT Y.lay.first (q.1, C.item q.2) := fun q h => by
    simp only [ownT, Call.item, ← (hq _ (mem q h)).2]
  have hNl : N.length = qs.length := by simp [hN]
  have js : (N.map fun q : ℕ × Ask ℕ => ((privateT Y.lay.first q.1 (C.req q.2.i).i (C.corr q.2.i) q.2.s0 q.2.s1 q.2.lo q.2.lo).val.job, [q.2.lo])) = N.map ((fun q => ((ownT Y.lay.first q).val.job, [q.2.q])) ∘ fun q => (q.1, C.item q.2)) :=
    List.map_congr_left fun q h => by rw [e q h]; rfl
  have t1 : (sumL N fun q => (privateT Y.lay.first q.1 (C.req q.2.i).i (C.corr q.2.i) q.2.s0 q.2.s1 q.2.lo q.2.lo).cost) ≤ qs.length * (2 * lg n + κ + 7) + C.load f f' qs * (κ + 4) := by
    calc _ ≤ sumL N fun q => (2 * lg n + κ + 7) + (C.item q.2).move f f' * (κ + 4) := sumL_le fun q h => by rw [e q h]; exact (own q h).2
      _ = _ := by rw [sumL_add, sumL_const, sumL_mul, sum_num (fun q => (C.item q).move f f') qs 0, hNl]; rfl
  have val : (C.sitesAtT c qs).val = (manyPointsT Y.lay.first.change C.d false (N.map ((fun q => ((ownT Y.lay.first q).val.job, [q.2.q])) ∘ fun q => (q.1, C.item q.2)))).val.map fun a => (a.headD (0, 0)).2 := by
    simp only [Call.sitesAtT, hY, val_bind, val_pure, (numT_eq _ _).1, val_traverseL, val_mapL]
    rw [← hN, js]
  have cost : (C.sitesAtT c qs).cost = (qs.length + 1) + ((sumL N fun q => (privateT Y.lay.first q.1 (C.req q.2.i).i (C.corr q.2.i) q.2.s0 q.2.s1 q.2.lo q.2.lo).cost) + N.length + 1) +
      (manyPointsT Y.lay.first.change C.d false (N.map ((fun q => ((ownT Y.lay.first q).val.job, [q.2.q])) ∘ fun q => (q.1, C.item q.2)))).cost +
      ((manyPointsT Y.lay.first.change C.d false (N.map ((fun q => ((ownT Y.lay.first q).val.job, [q.2.q])) ∘ fun q => (q.1, C.item q.2)))).val.length + 1) := by
    simp only [Call.sitesAtT, hY, cost_bind, val_bind, val_pure, cost_pure, Nat.add_zero, (numT_eq _ _).1, (numT_eq _ _).2, val_traverseL, cost_traverseL, cost_mapL]
    rw [← hN, js]
    simp only [sumL]
    omega
  have len := (List.Forall₂.length_eq b1).symm
  rw [val, cost]
  constructor
  · have : List.Forall₂ (fun (q : ℕ × Ask ℕ) (P : List (ℤ × ℤ)) => First q.2.s0 q.2.s1 (fun x => f' (C.req q.2.i).i x + K.A x q.2.lo) (P.headD (0, 0)).2) N (manyPointsT Y.lay.first.change C.d false (N.map ((fun q => ((ownT Y.lay.first q).val.job, [q.2.q])) ∘ fun q => (q.1, C.item q.2)))).val :=
      b1.imp fun q P h => by obtain ⟨a, rfl, -, h2⟩ := h; exact h2
    rw [List.forall₂_map_right_iff]
    conv => arg 2; rw [← num_snd qs 0]
    exact List.forall₂_map_left_iff.2 this
  · rw [len, hNl]
    have := point_count (l := lg n) c1 t1 b3
    omega

end RangeLIS.Curve.One
