import RangeLIS.Short.HullCount
import RangeLIS.Short.OldRowText
import RangeLIS.Curve.GRuns

/-!
# The short proof, §11.3: lem:along (a), with explicit numbers

"Let `F°,F` and `σ°,σ` be as in §11.2, with live maxima for all `F°_i`. Suppose that one can get from the old to the present state by `k` signed patches of `F` and `σ`, through ordered states, and by adding one constant to all weights. Let `Δσ`
have a service with the price `P`, with at most `P` flags. … (a) If each `Z_j` is a single column, then all maxima `g_{i_j}` and their least best rows are found".

"We use lem:old-row with `D_j = ΔF_{i_j} + Δσ(·,z_j)`. The second part comes by runs from (eq:runs) … A constant has no variation, so `Θ ≤ 2k` by lem:patch-list."

| text | here |
|---|---|
| old state, present state, the change, the service of `Δσ` | `Moment` (without primes: old) |
| a request `(i_j, z_j)`, the rows `I_j`, the runs of `ΔF_{i_j}` on `I_j` | `OldRow.Req`; `Moment.Listed` |
| the program | `pointsT` |
| `Θ ≤ 2k` | `masks_sum`, `Moment.asked` |
| (a) | `Moment.points` |
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Steps
open RangeLIS.Curve
open RangeLIS.Curve.High (sumL sumL_cons sumL_add sumL_le)
open RangeLIS.Curve.Text (along lem_patch_list_b_sum)
open RangeLIS.Curve.One (plusT plusT_spec)
open RangeLIS.BelowHalf.Meet (Shape Mat Rising Top Wins)
open RangeLIS.BelowHalf.Store (Splits)
open OldRow (Old Req Asked oldRows Piece1)

/-! ### lem:patch-list for segments -/

theorem along_append (D : Mat) : ∀ A B : List (ℤ × ℤ), along D A + along D B ≤ along D (A ++ B)
  | [], _ => by simp [along]
  | [x], [] => by simp [along]
  | [x], y :: B => by simp [along]
  | x :: y :: A, B => by
    have := along_append D (y :: A) B
    simp only [List.cons_append, along] at this ⊢; omega

theorem along_steps (D : Mat) (pt : ℤ → ℤ × ℤ) : ∀ (n : ℕ) (u : ℤ), along D ((List.range (n + 1)).map fun t : ℕ => pt (u + t)) = vary (fun t => D (pt t).1 (pt t).2) u (u + n)
  | 0, u => by simp [along, vary]
  | n + 1, u => by
    have ih := along_steps D pt n (u + 1)
    have e : (List.range (n + 1 + 1)).map (fun t : ℕ => pt (u + t)) = pt u :: (List.range (n + 1)).map fun t : ℕ => pt (u + 1 + t) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      · simp
      · refine List.map_congr_left fun t _ => ?_
        simp only [Function.comp_apply, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one]; congr 1; ring
    have e2 : (List.range (n + 1)).map (fun t : ℕ => pt (u + 1 + t)) = pt (u + 1) :: (List.range n).map fun t : ℕ => pt (u + 1 + (t + 1 : ℕ)) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]; simp [Function.comp_def]
    rw [e, e2, along, ← e2, ih, ← vary_add (l := u) (m := u + 1) (h := u + (n + 1 : ℕ)) (by omega) (by push_cast; omega)]
    have one : vary (fun t => D (pt t).1 (pt t).2) u (u + 1) = (D (pt (u + 1)).1 (pt (u + 1)).2 - D (pt u).1 (pt u).2).natAbs := by rw [High.vary_succ le_rfl, High.vary_self, Nat.zero_add]
    rw [one]; push_cast; rw [show u + 1 + (n : ℤ) = u + (n + 1) by ring]

/-- **lem:patch-list (b) for an ordered list of segments**: a sum of `k` signed patches has the variation `2 k` on all of them together, not counting the steps from one segment to the next. -/
theorem masks_sum {α : Type} {S : Shape} {k : ℕ} {D : Mat} (h : Masks S k D) (u v : α → ℤ) (pt : α → ℤ → ℤ × ℤ) {Q : List α} (le : ∀ q ∈ Q, u q ≤ v q)
    (up : ∀ q ∈ Q, ∀ s t, u q ≤ s → s ≤ t → t ≤ v q → (pt q s).1 ≤ (pt q t).1 ∧ (pt q s).2 ≤ (pt q t).2) (ord : Q.Pairwise fun q q' => (pt q (v q)).1 ≤ (pt q' (u q')).1 ∧ (pt q (v q)).2 ≤ (pt q' (u q')).2)
    (sub : ∀ q ∈ Q, ∀ t, u q ≤ t → t ≤ v q → S.Feas (pt q t).1 (pt q t).2) : sumL Q (fun q => vary (fun t => D (pt q t).1 (pt q t).2) (u q) (v q)) ≤ 2 * k := by
  set P : α → List (ℤ × ℤ) := fun q => (List.range ((v q - u q).toNat + 1)).map fun t : ℕ => pt q (u q + t) with hP
  have mem : ∀ q ∈ Q, ∀ x ∈ P q, ∃ t, (u q ≤ t ∧ t ≤ v q) ∧ x = pt q t := fun q hq x hx => by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
    have := List.mem_range.1 ht
    have := le q hq
    exact ⟨_, ⟨by omega, by omega⟩, rfl⟩
  have o : OrderedPts (Q.flatMap P) := by
    refine List.pairwise_flatMap.2 ⟨fun q hq => List.pairwise_map.2 (List.pairwise_lt_range.imp_of_mem fun {a b} ha hb h => ?_), ord.imp_of_mem fun {q q'} hq hq' h x hx y hy => ?_⟩
    · have := List.mem_range.1 hb
      have := le q hq
      exact up q hq _ _ (by omega) (by omega) (by omega)
    · obtain ⟨s, s1, rfl⟩ := mem q hq x hx
      obtain ⟨t, t1, rfl⟩ := mem q' hq' y hy
      have a := up q hq s _ s1.1 s1.2 le_rfl
      have b := up q' hq' _ t le_rfl t1.1 t1.2
      exact ⟨(a.1.trans h.1).trans b.1, (a.2.trans h.2).trans b.2⟩
  have total := lem_patch_list_b_sum h o fun x hx => by
    obtain ⟨q, hq, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨t, t1, rfl⟩ := mem q hq x hx
    exact sub q hq t t1.1 t1.2
  refine le_trans ?_ total
  clear total o ord mem sub up h
  induction Q with
  | nil => simp [sumL]
  | cons q Q ih =>
    have ih := ih fun q hq => le q (List.mem_cons_of_mem _ hq)
    have a := along_append D (P q) (Q.flatMap P)
    have b := along_steps D (pt q) (v q - u q).toNat (u q)
    rw [show u q + ((v q - u q).toNat : ℤ) = v q by have := le q List.mem_cons_self; omega] at b
    have b : along D (P q) = vary (fun t => D (pt q t).1 (pt q t).2) (u q) (v q) := b
    rw [sumL_cons, List.flatMap_cons]
    omega

/-! ### The state -/

/-- **What lem:along assumes** of the two states: ordered families with ordered scores and their maxima (primes: present), `k` patches of `F`, `m` of `σ` and a constant between them, live maxima of the old state with the time `κ`, a service of `Δσ`
with the price `κ`, `ρ` and `φ` flags.  `d` and `W` are numbers of depths. -/
structure Moment {τ : Type} (E : Old τ) (X : Axis) (F σ g F' σ' g' : Mat) (I : ℤ → τ → (ℤ → ℤ) → Prop) (Q : Screen) (k m κ φ ρ d W : ℕ) : Prop where
  axes : X.Ok
  old : Product X F σ g
  new : Product X F' σ' g'
  change : Change X k m F σ F' σ'
  live : E.Good X.r₀ X.r₁ X.c₀ X.c₁ X.i₀ X.i₁ F σ I κ
  screen : Q.Good X.right (fun s z => σ' s z - σ s z) κ φ ρ
  deep : 2 * (X.r₁ - X.r₀) + 2 ≤ 2 ^ d
  wide : X.r₁ - X.r₀ ≤ 2 ^ W
  few : 18 * W * (2 * (k + m)) + 1 < 2 ^ W

/-- **What lem:along (a) assumes** of the requests: an ordered list of pairs and of intervals of rows, `I_j` contains the least best row, `ΔF_{i_j}` on `I_j` by runs. -/
structure Listed (X : Axis) (F F' σ' g' : Mat) (rs : List Req) : Prop where
  ord : rs.Pairwise fun R R' => R.i ≤ R'.i ∧ R.z ≤ R'.z ∧ R.hi ≤ R'.lo
  has : ∀ R ∈ rs, X.Has R.i R.z
  rows : ∀ R ∈ rs, X.r₀ ≤ R.lo ∧ R.hi ≤ X.r₁
  runs : ∀ R ∈ rs, Splits (fun s => F' R.i s - F R.i s) R.hi R.lo R.runs
  mem : ∀ R ∈ rs, ∀ s, First X F' σ' g' R.i R.z s → R.lo ≤ s ∧ s ≤ R.hi

/-! ### The program -/

/-- The runs of `Δσ` are added to those of `ΔF`. -/
def withT : List Req → List (List Piece) → Steps (List Req)
  | R :: rs, P :: Ps => do
    tick
    let V ← plusT R.runs P
    let r ← withT rs Ps
    return { R with runs := V } :: r
  | _, _ => do tick; return []

/-- **lem:along (a)**: for each request the least best row and the maximum in the present state. -/
def pointsT {τ : Type} (E : Old τ) (X : Axis) (Q : Screen) (d W : ℕ) (rs : List Req) : Steps (List (ℤ × ℤ)) := do
  let V ← mapL (fun R : Req => (⟨R.lo, R.hi, R.z⟩ : Line)) rs
  let P ← linesT Q d V
  let L ← withT rs P
  oldRows E X.r₀ X.r₁ X.c₀ X.c₁ W L

/-- All runs of a list of requests. -/
def runsOf (rs : List Req) : ℕ := (rs.map fun R => R.runs.length).sum

theorem withT_spec (G H : ℤ → ℤ → ℤ → ℤ) : ∀ {rs : List Req} {Ps : List (List Piece)}, (∀ R ∈ rs, R.lo ≤ R.hi ∧ Splits (G R.i R.z) R.hi R.lo R.runs) →
    List.Forall₂ (fun (R : Req) P => Splits (H R.i R.z) R.hi R.lo P) rs Ps →
    List.Forall₂ (fun R R' : Req => (R'.i = R.i ∧ R'.z = R.z ∧ R'.lo = R.lo ∧ R'.hi = R.hi) ∧ Splits (fun s => G R.i R.z s + H R.i R.z s) R.hi R.lo R'.runs) rs (withT rs Ps).val ∧
      runsOf (withT rs Ps).val ≤ runsOf rs + tot Ps ∧ (withT rs Ps).cost ≤ runsOf rs + tot Ps + 2 * rs.length + 1
  | [], [], _, _ => ⟨List.Forall₂.nil, by simp [withT, runsOf], by simp [withT]⟩
  | R :: rs, P :: Ps, h, List.Forall₂.cons a b => by
    obtain ⟨i1, i2, i3⟩ := withT_spec G H (fun R hR => h R (List.mem_cons_of_mem _ hR)) b
    obtain ⟨h1, h2⟩ := h R List.mem_cons_self
    obtain ⟨p1, p2, p3⟩ := plusT_spec _ R.runs P R.lo rfl (by omega) h2 a
    simp only [withT, val_bind, cost_bind, cost_tick, val_pure, cost_pure, runsOf, tot, List.map_cons, List.sum_cons, List.length_cons] at *
    exact ⟨List.Forall₂.cons ⟨⟨rfl, rfl, rfl, rfl⟩, p1⟩ i1, by omega, by omega⟩

/-! ### The proof -/

/-- The two names of a least best row. -/
theorem first_iff {X : Axis} {F σ g : Mat} (P : Product X F σ g) {i z s : ℤ} (p : X.Has i z) : First X F σ g i z s ↔ High.First X.r₀ X.r₁ (fun s => F i s + σ s z) s := by
  have b : ∀ t, Best X F σ g i z t ↔ High.Best X.r₀ X.r₁ (fun s => F i s + σ s z) t := fun t => by
    rw [best_iff]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1.1, fun y y1 y2 => by have := P.le p ⟨y1, y2⟩; simp only; omega⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨y, hy⟩ := P.hit p
      have hy := best_iff.1 hy
      have := h2 y hy.1.1.1 hy.1.1.2
      have := P.le p h1
      simp only at *
      exact ⟨⟨h1, p.2⟩, by omega⟩
  exact ⟨fun h => ⟨(b s).1 h.1, fun t ht => h.2 ((b t).2 ht)⟩, fun h => ⟨(b s).2 h.1, fun t ht => h.2 t ((b t).1 ht)⟩⟩

/-- The time of `pointsT` for `n` requests with `ν` runs. -/
def pointsN (k κ φ ρ d W n ν : ℕ) : ℕ :=
  linesC d n κ φ ρ + OldRow.fac κ W * (n + (ν + d * (n + 2 * φ)) + 2 * k + W * (W * (9 * (2 * k)))) + ν + d * (n + 2 * φ) + 4 * n + 4

section
variable {τ : Type} {E : Old τ} {X : Axis} {F σ g F' σ' g' : Mat} {I : ℤ → τ → (ℤ → ℤ) → Prop} {Q : Screen} {k m κ φ ρ d W : ℕ}

theorem Listed.le (P' : Product X F' σ' g') {rs : List Req} (L : Listed X F F' σ' g' rs) {R : Req} (h : R ∈ rs) : R.lo ≤ R.hi := by
  obtain ⟨s, hs⟩ := P'.first (L.has R h)
  have := L.mem R h s hs
  omega

/-- **lem:along (a)**, with explicit numbers. -/
theorem Moment.points (H : Moment E X F σ g F' σ' g' I Q k m κ φ ρ d W) {rs : List Req} (L : Listed X F F' σ' g' rs) (len : rs.length + 1 ≤ 2 ^ W) :
    List.Forall₂ (fun (R : Req) p => First X F' σ' g' R.i R.z p.1 ∧ p.2 = g' R.i R.z) rs (pointsT E X Q d W rs).val ∧
      (pointsT E X Q d W rs).cost ≤ pointsN (k + m) κ φ ρ d W rs.length (runsOf rs) := by
  have le : ∀ R ∈ rs, R.lo ≤ R.hi := fun R h => L.le H.new h
  obtain ⟨l1, l2, l3⟩ := linesT_spec H.screen (d := d) (L := rs.map fun R : Req => (⟨R.lo, R.hi, R.z⟩ : Line)) (fun s hs => by
      obtain ⟨R, hR, rfl⟩ := List.mem_map.1 hs
      have a := L.rows R hR
      have b := (L.has R hR).2
      exact box_full.2 ⟨⟨le R hR, le_rfl⟩, a, b⟩) (fun s hs => by
      obtain ⟨R, hR, rfl⟩ := List.mem_map.1 hs
      have := L.rows R hR
      have := H.deep
      simp only; omega) (by
      unfold Ordered; rw [List.map_map]
      exact List.pairwise_map.2 (L.ord.imp fun h => ⟨h.2.2, h.2.1⟩))
  obtain ⟨w1, w2, w3⟩ := withT_spec (fun i _ s => F' i s - F i s) (fun _ z s => σ' s z - σ s z) (fun R hR => ⟨le R hR, L.runs R hR⟩) (List.forall₂_map_left_iff.1 l1)
  rw [List.length_map] at l2 l3
  set rs' := (withT rs (linesT Q d (rs.map fun R : Req => (⟨R.lo, R.hi, R.z⟩ : Line))).val).val with hrs
  have ln : rs.length = rs'.length := w1.length_eq
  have at' : ∀ j (h : j < rs'.length), ((rs'[j].i = (rs[j]'(ln ▸ h)).i ∧ rs'[j].z = (rs[j]'(ln ▸ h)).z ∧ rs'[j].lo = (rs[j]'(ln ▸ h)).lo ∧ rs'[j].hi = (rs[j]'(ln ▸ h)).hi)) ∧
      Splits (fun s => (F' (rs[j]'(ln ▸ h)).i s - F (rs[j]'(ln ▸ h)).i s) + (σ' s (rs[j]'(ln ▸ h)).z - σ s (rs[j]'(ln ▸ h)).z)) (rs[j]'(ln ▸ h)).hi (rs[j]'(ln ▸ h)).lo rs'[j].runs := fun j h => by
    have := w1.get (i := j) (ln ▸ h) h
    simpa only [List.get_eq_getElem] using this
  -- `D_j`
  let D : ℕ → ℤ → ℤ := fun j s => match rs[j]? with | some R => (F' R.i s - F R.i s) + (σ' s R.z - σ s R.z) | none => 0
  have hD : ∀ j (h : j < rs.length), D j = fun s => (F' rs[j].i s - F rs[j].i s) + (σ' s rs[j].z - σ s rs[j].z) := fun j h => by
    funext s; simp only [D, List.getElem?_eq_getElem h]
  have key : ∀ j (h : j < rs.length) (h' : j < rs'.length), (fun x => F rs'[j].i x + σ x rs'[j].z + D j x) = fun x => F' rs[j].i x + σ' x rs[j].z := fun j h h' => by
    have := (at' j h').1
    funext x; rw [hD j h, this.1, this.2.1]; ring
  obtain ⟨ξ, mF, mσ, -⟩ := H.change.masks H.axes H.old H.new
  have asked : Asked rs' D F σ X.r₀ X.r₁ X.c₀ X.c₁ X.i₀ X.i₁ (2 * (k + m)) := by
    refine ⟨?_, fun R hR => ?_, fun j h => ?_, fun j h x hx => ?_, fun l pw hl => ?_⟩
    · refine List.pairwise_iff_getElem.2 fun a b ha hb hab => ?_
      have := List.pairwise_iff_getElem.1 L.ord a b (by omega) (by omega) hab
      have e1 := (at' a ha).1
      have e2 := (at' b hb).1
      omega
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hR
      have e := (at' j hj).1
      have a := L.has _ (List.getElem_mem (ln ▸ hj : j < rs.length))
      have b := L.rows _ (List.getElem_mem (ln ▸ hj : j < rs.length))
      unfold Axis.Has at a
      omega
    · have e := at' j h
      rw [hD j (by omega), e.1.2.2.1, e.1.2.2.2]; exact e.2
    · have e := (at' j h).1
      rw [key j (by omega) h] at hx
      have := L.mem _ (List.getElem_mem (by omega : j < rs.length)) x ((first_iff H.new (L.has _ (List.getElem_mem _))).2 hx)
      omega
    · -- `Θ ≤ 2 k`
      let R : Piece1 → Req := fun x => rs.getD x.j ⟨0, 0, 0, 0, []⟩
      have hR : ∀ x ∈ l, ∃ h : x.j < rs.length, R x = rs[x.j] := fun x hx => ⟨by have := (hl x hx).1; omega, by simp [R, List.getD, List.getElem?_eq_getElem (show x.j < rs.length by have := (hl x hx).1; omega)]⟩
      have has : ∀ x ∈ l, X.Has (R x).i (R x).z := fun x hx => by obtain ⟨h, e⟩ := hR x hx; rw [e]; exact L.has _ (List.getElem_mem h)
      have up : l.Pairwise fun x y => ((R x).i ≤ (R y).i ∧ (R x).z ≤ (R y).z) ∧ x.hi ≤ y.lo := pw.imp_of_mem fun {x y} hx hy h => by
        obtain ⟨a, e⟩ := hR x hx
        obtain ⟨b, e'⟩ := hR y hy
        have := List.pairwise_iff_getElem.1 L.ord x.j y.j a b h.1
        rw [e, e']; exact ⟨⟨this.1, this.2.1⟩, h.2⟩
      have s1 : sumL l (fun x => vary (fun s => F' (R x).i s - F (R x).i s - ξ) x.lo x.hi) ≤ 2 * k := masks_sum mF (fun x : Piece1 => x.lo) (fun x => x.hi) (fun x s => ((R x).i, s)) (Q := l) (fun x hx => (hl x hx).2.2.1) (fun x _ s t _ h _ => ⟨le_rfl, h⟩) (up.imp fun h => ⟨h.1.1, h.2⟩)
        (fun x hx t t1 t2 => feas_full.2 ⟨(has x hx).1, (hl x hx).2.1.trans t1, t2.trans (hl x hx).2.2.2⟩)
      have s2 : sumL l (fun x => vary (fun s => σ' s (R x).z - σ s (R x).z) x.lo x.hi) ≤ 2 * m := masks_sum mσ (fun x : Piece1 => x.lo) (fun x => x.hi) (fun x s => (s, (R x).z)) (Q := l) (fun x hx => (hl x hx).2.2.1) (fun x _ s t _ h _ => ⟨h, le_rfl⟩) (up.imp fun h => ⟨h.2, h.1.2⟩)
        (fun x hx t t1 t2 => feas_full.2 ⟨⟨(hl x hx).2.1.trans t1, t2.trans (hl x hx).2.2.2⟩, (has x hx).2⟩)
      refine (sumL_le (g := fun x => vary (fun s => F' (R x).i s - F (R x).i s - ξ) x.lo x.hi + vary (fun s => σ' s (R x).z - σ s (R x).z) x.lo x.hi) fun x hx => ?_).trans ?_
      · obtain ⟨h, e⟩ := hR x hx
        rw [hD x.j h, ← e]
        refine (vary_add_le _ _ _ _).trans (Nat.add_le_add_right (le_of_eq ?_) _)
        exact Finset.sum_congr rfl fun p _ => by congr 1; ring
      · rw [sumL_add]; omega
  obtain ⟨o1, o2, o3⟩ := OldRow.old_row (L := W) H.live H.axes.rows H.old.family H.old.scores asked H.wide (by omega) H.few
  have val : (pointsT E X Q d W rs).val = (oldRows E X.r₀ X.r₁ X.c₀ X.c₁ W rs').val := by simp only [pointsT, val_bind, val_mapL, ← hrs]
  rw [val]
  constructor
  · refine List.forall₂_iff_get.2 ⟨by omega, fun j h1 h2 => ?_⟩
    obtain ⟨x, x1, x2⟩ := o2 j (by omega)
    have p := L.has _ (List.getElem_mem h1)
    rw [key j h1 (by omega)] at x2
    have k' := congrFun (key j h1 (by omega)) x
    rw [List.getElem?_eq_getElem h2, Option.some.injEq] at x1
    simp only [List.get_eq_getElem, x1]
    have f := (first_iff H.new p).2 x2
    exact ⟨f, k'.trans (best_iff.1 f.1).2⟩
  · simp only [pointsT, cost_bind, val_bind, val_mapL, cost_mapL, ← hrs]
    have n1 : (rs'.map fun R => R.runs.length).sum ≤ runsOf rs + d * (rs.length + 2 * φ) := w2.trans (Nat.add_le_add_left l2 _)
    have n2 := Nat.mul_le_mul_left (OldRow.fac κ W) (show rs'.length + (rs'.map fun R => R.runs.length).sum + 2 * (k + m) + W * (W * (9 * (2 * (k + m)))) ≤
      rs.length + (runsOf rs + d * (rs.length + 2 * φ)) + 2 * (k + m) + W * (W * (9 * (2 * (k + m)))) by omega)
    unfold pointsN
    omega

end

end RangeLIS.Short
