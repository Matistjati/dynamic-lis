import RangeLIS.PaperText.FTimeTiling
import RangeLIS.PaperText.FTimeDivide

/-!
# A route with the division of `lem:tiling`, from its list of sources, and its times

`sideT`: the division, the arrays for the test "is this piece on the path of this source?", the numbers of the sources, and then the birth of `lem:route`.  Nothing but the points (by slots) and the sources (by heights) is given.
`Row`: what is asked of the sources.  `FTimeLayer.lean` proves it for the pivots of a layer, for the turned pivots, and for the source in slot 0.
-/

namespace RangeLIS.PaperText.Below
open Finset RangeLIS.Steps
open RangeLIS.BelowHalf.Route (Kit KitInv Wave Start back back_spec)
open DynLIS.CubeOuter (lg)

variable {ρ γ τ ν σ : Type} {R S n : ℕ} {lo hi X : ℤ} {vs : List Pt} {P : Finset Pt}

/-- The sources with their numbers. -/
def numT : ℕ → List Pt → Steps (List (ℕ × Pt))
  | _, [] => do tick; return []
  | i, v :: vs => do
    tick
    let r ← numT (i + 1) vs
    return (i, v) :: r

/-- **The birth of a route from its sources**, "listed by increasing heights". -/
def sideT (K : Kit ρ γ τ ν) (W : Start σ ρ) (R S : ℕ) (lo hi X : ℤ) (vs : List Pt) (Z : List Pt) : Steps (TRoute ρ γ ν) := do
  let a ← mapL Prod.fst vs
  let V ← back a []
  let d ← divideT R S X V
  let A ← toArrayL a
  let ns ← numT 0 vs
  buildT K W (onT d.1 A) lo hi X d.2 ns Z

/-- The slots of the sources. -/
def slotsOf (vs : List Pt) : Finset ℤ := (vs.map Prod.fst).toFinset

/-- The route with these sources and the paths of the division. -/
def rowD (R S : ℕ) (lo hi X : ℤ) (vs : List Pt) : RouteData vs.length := ⟨lo, hi, X, S, fun i => vs[i], fun i => divide R S X (slotsOf vs) vs[i].1⟩

/-- What is asked: the sources are grid vertices in the range, from south-east to north-west; at most `R³` and at most `S`; the sizes `X ≤ 12RS²`, and `n` bounds slots, heights and `S`. -/
structure Row (R S n : ℕ) (lo hi X : ℤ) (vs : List Pt) : Prop where
  one : 1 ≤ R
  scale : 1 ≤ S
  size : S ≤ n
  width : 0 ≤ X ∧ X ≤ 12 * (R * S ^ 2 : ℕ) ∧ X ≤ n
  range : 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ n
  few : vs.length ≤ R ^ 3 ∧ vs.length ≤ S
  order : vs.Pairwise fun p q => q.1 < p.1 ∧ p.2 < q.2
  slot : ∀ p ∈ vs, 0 ≤ p.1 ∧ p.1 ≤ X
  inside : ∀ p ∈ vs, lo ≤ p.2 ∧ p.2 ≤ hi

theorem numT_spec : ∀ (i : ℕ) (vs : List Pt), (numT i vs).val = (vs.zipIdx i).map Prod.swap ∧ (numT i vs).cost = vs.length + 1
  | i, [] => by simp [numT]
  | i, v :: vs => by
    obtain ⟨a, b⟩ := numT_spec (i + 1) vs
    simp only [numT, val_bind, cost_bind, cost_tick, val_pure, cost_pure, a, b, List.zipIdx_cons, List.map_cons, List.length_cons]
    exact ⟨rfl, by omega⟩

theorem nums_eq (vs : List Pt) : (vs.zipIdx 0).map Prod.swap = (nums vs.length).map fun i : Fin vs.length => ((i : ℕ), vs[i]) := by
  refine List.ext_getElem (by simp [nums]) fun i h1 h2 => ?_
  simp [nums]

namespace Row

theorem mono (h : Row R S n lo hi X vs) (i j : Fin vs.length) (hij : i < j) : (vs[j]).1 < (vs[i]).1 ∧ (vs[i]).2 < (vs[j]).2 :=
  List.pairwise_iff_getElem.1 h.order i j i.2 j.2 hij

theorem inj (h : Row R S n lo hi X vs) : Function.Injective fun i : Fin vs.length => (vs[i]).1 := fun i j e => by
  by_contra ne
  rcases lt_or_gt_of_ne ne with k | k
  · exact absurd e (h.mono _ _ k).1.ne'
  · exact absurd e (h.mono _ _ k).1.ne

theorem slots_eq : slotsOf vs = univ.image fun i : Fin vs.length => (vs[i]).1 := by
  ext t
  simp only [slotsOf, List.mem_toFinset, List.mem_map, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    exact ⟨⟨i, hi⟩, rfl⟩
  · rintro ⟨i, rfl⟩; exact ⟨_, List.getElem_mem i.2, rfl⟩

theorem slots_card (h : Row R S n lo hi X vs) : (slotsOf vs).card = vs.length := by
  rw [slots_eq, card_image_of_injective _ h.inj, card_univ, Fintype.card_fin]

theorem slots_range (h : Row R S n lo hi X vs) : ∀ t ∈ slotsOf vs, 0 ≤ t ∧ t ≤ X := fun t ht => by
  rw [slots_eq, mem_image] at ht
  obtain ⟨i, -, rfl⟩ := ht
  exact h.slot _ (List.getElem_mem i.2)

/-- The slots of the sources backwards are their slots in increasing order. -/
theorem slots_sort (h : Row R S n lo hi X vs) : (vs.map Prod.fst).reverse = (slotsOf vs).sort (· ≤ ·) := by
  refine eq_sort ?_ fun y => by rw [List.mem_reverse, slotsOf, List.mem_toFinset]
  rw [List.pairwise_reverse, List.pairwise_map]
  exact h.order.imp fun h => h.1

/-- `lem:tiling` for this route. -/
theorem tiling (h : Row R S n lo hi X vs) : let D := rowD R S lo hi X vs; let T := slotsOf vs;
    (slabs (mainCuts R S X T)).card ≤ 13 * R ∧ (finePieces R S X T).card ≤ vs.length ∧ (∀ c, ((slabs (mainCuts R S X T) ∪ finePieces R S X T).filter fun p => p.1 < c ∧ c ≤ p.2).card ≤ 2) ∧
    (∀ c, D.pairs c ≤ 14 * R ^ 4) ∧ (∀ i, PathOk D.S D.X (D.v i).1 (D.path i)) ∧ ∀ i, ∀ p ∈ D.path i, p ∈ slabs (mainCuts R S X T) ∪ finePieces R S X T :=
  lem_tiling (n := R * S ^ 2) h.one h.scale le_rfl h.width.1 (by exact_mod_cast h.width.2.1) h.few.1 (rowD R S lo hi X vs) rfl rfl h.inj
  (fun i => h.slot _ (List.getElem_mem i.2)) slots_eq fun _ => rfl

theorem ok (h : Row R S n lo hi X vs) : (rowD R S lo hi X vs).Ok where
  size := h.scale
  few := h.few.2
  range := h.range.2.1
  sources := ⟨fun i j hij => by
    rcases hij.eq_or_lt with rfl | hij
    · exact le_rfl
    · exact (h.mono _ _ hij).2.le, fun i j hij => (h.mono _ _ hij).1⟩
  inside i := h.inside _ (List.getElem_mem i.2)
  paths := h.tiling.2.2.2.2.1

/-- The pieces of the program are the pieces of the route. -/
theorem pieces (h : Row R S n lo hi X vs) {A : Array ℤ} {Ps : List (ℤ × ℤ)} (d : Divided R S X (slotsOf vs) A Ps) (L : ℤ × ℤ) : L ∈ Ps ↔ (rowD R S lo hi X vs).isPiece L := by
  have top : ∀ L : ℤ × ℤ, 0 ≤ L.1 → ∃ m ∈ mainCuts R S X (slotsOf vs), m ≤ L.1 ∧ ∀ c ∈ mainCuts R S X (slotsOf vs), c ≤ L.1 → c ≤ m := fun L hL => by
    have ne : ((mainCuts R S X (slotsOf vs)).filter (· ≤ L.1)).Nonempty := ⟨0, mem_filter.2 ⟨zero_mem, hL⟩⟩
    exact ⟨_, (mem_filter.1 (max'_mem _ ne)).1, (mem_filter.1 (max'_mem _ ne)).2, fun c hc h => le_max' _ _ (mem_filter.2 ⟨hc, h⟩)⟩
  rw [d.mem]
  constructor
  · rintro (⟨h1, s, hs, h2⟩ | h1)
    · rw [slots_eq, mem_image] at hs
      obtain ⟨i, -, rfl⟩ := hs
      exact ⟨i, (mem_divide (mem_union_left _ h1) (mem_slabs.1 h1).1 le_rfl fun c _ h => h).2 ⟨h2, .inl rfl⟩⟩
    · obtain ⟨k1, k2⟩ := mem_filter.1 h1
      have hs := (mem_union.1 (mem_slabs.1 k1).1).resolve_left k2
      have h0 := (h.slots_range _ hs).1
      rw [slots_eq, mem_image] at hs
      obtain ⟨i, -, e⟩ := hs
      obtain ⟨m, m1, m2, m3⟩ := top L h0
      refine ⟨i, (mem_divide (mem_union_right _ h1) m1 m2 m3).2 ⟨e.le, .inr ?_⟩⟩
      change m < (vs[i]).1
      rw [e]
      exact lt_of_le_of_ne m2 fun e => k2 (e ▸ m1)
  · rintro ⟨i, hi⟩
    rcases divide_piece hi with ⟨h1, h2⟩ | ⟨h1, -, -⟩
    · exact .inl ⟨h1, _, by rw [slots_eq]; exact mem_image_of_mem _ (mem_univ i), h2⟩
    · exact .inr h1

/-- **All conditions of `lem_route_time` hold** for these sources. -/
theorem given (h : Row R S n lo hi X vs) {A : Array ℤ} {Ps : List (ℤ × ℤ)} (d : Divided R S X (slotsOf vs) A Ps) (hP : OneEach P) (hs : ∀ c ∈ P, 0 ≤ c.1 ∧ c.1 ≤ n) :
    Given (rowD R S lo hi X vs) n 2 Ps P (onT A (vs.map Prod.fst).toArray) ∧ Ps.length ≤ 14 * R ^ 3 ∧ ∀ c, (rowD R S lo hi X vs).pairs c ≤ 14 * R ^ 4 := by
  obtain ⟨t1, t2, t3, t4, -, t6⟩ := h.tiling
  have sub : ∀ L ∈ Ps, L ∈ slabs (mainCuts R S X (slotsOf vs)) ∪ finePieces R S X (slotsOf vs) := fun L hL => by
    rcases (d.mem L).1 hL with h | h
    · exact mem_union_left _ h.1
    · exact mem_union_right _ h
  have R3 : R ≤ R ^ 3 := Nat.le_self_pow (by norm_num) R
  have w := h.width
  refine ⟨⟨⟨h.ok, h.range.1, h.range.2.2, d.nodup, h.pieces d, fun L hL => ?_, fun c => ?_⟩, d.order, h.size, hP, ⟨hs, fun i => (h.slot _ (List.getElem_mem i.2)).1, w.2.2, fun i j hij => (h.mono _ _ hij).2⟩, ?_⟩,
    ?_, t4⟩
  · obtain ⟨i, hi⟩ := (h.pieces d L).1 hL
    have a := back_right (back_of_path (h.ok.paths i)) L (List.mem_reverse.2 hi)
    have b := RouteData.pathOk_ge (h.ok.paths i) L hi
    have s0 := (h.slot _ (List.getElem_mem i.2)).1
    have a2 : L.2 ≤ X := a.2.2
    have b1 : (vs[i]).1 ≤ L.1 := b.1
    change 0 ≤ (vs[i]).1 at s0
    omega
  · rw [← List.toFinset_card_of_nodup (d.nodup.filter _), List.toFinset_filter]
    refine (card_le_card ?_).trans (t3 c)
    intro L hL
    rw [mem_filter] at hL ⊢
    exact ⟨sub L (List.mem_toFinset.1 hL.1), by simpa using hL.2⟩
  · have := onT_spec (D := rowD R S lo hi X vs) (Ps := Ps) (R := R) (S := S) (X := X) (T := slotsOf vs) w.1 w.2.2 h.slots_range (fun _ => rfl) sub
    rw [d.cuts]
    have e : (nums vs.length).map (fun i => ((rowD R S lo hi X vs).v i).1) = vs.map Prod.fst := by
      refine List.ext_getElem (by simp [nums]) fun i h1 h2 => ?_
      simp [nums, rowD]
    rwa [e] at this
  · rw [← List.toFinset_card_of_nodup d.nodup]
    refine (card_le_card fun L hL => sub L (List.mem_toFinset.1 hL)).trans ((card_union_le _ _).trans ?_)
    have := h.few.1
    omega

end Row

/-- **The program is the birth of `lem:route`** for the division of the text, and `2010 R⁴` steps more. -/
theorem sideT_spec (K : Kit ρ γ τ ν) (W : Start σ ρ) (h : Row R S n lo hi X vs) (Z : List Pt) : ∃ A Ps, Divided R S X (slotsOf vs) A Ps ∧
    let D := rowD R S lo hi X vs; let q := sideT K W R S lo hi X vs Z; let b := buildT K W (onT A (vs.map Prod.fst).toArray) D.xm D.xp D.X Ps ((nums vs.length).map fun i : Fin vs.length => ((i : ℕ), D.v i)) Z;
    q.val = b.val ∧ q.cost ≤ b.cost + 2010 * R ^ 4 := by
  obtain ⟨d1, d2⟩ := divideT_spec h.one h.scale h.width.1 h.width.2.1 (h.slots_card.trans_le h.few.1) h.slots_range
  obtain ⟨r1, r2⟩ := back_spec (vs.map Prod.fst) []
  obtain ⟨n1, n2⟩ := numT_spec 0 vs
  rw [List.append_nil, h.slots_sort] at r1
  rw [nums_eq] at n1
  refine ⟨_, _, d1, ?_, ?_⟩
  · simp only [sideT, val_bind, val_mapL, val_toArrayL, r1, n1]; rfl
  · have R34 : R ^ 3 ≤ R ^ 4 := Nat.pow_le_pow_right h.one (by norm_num)
    have R04 : 1 ≤ R ^ 4 := Nat.one_le_pow _ _ h.one
    have := h.few.1
    simp only [sideT, cost_bind, val_mapL, val_toArrayL, cost_mapL, cost_toArrayL, r1, r2, n1, n2, List.length_map]
    change _ ≤ (buildT K W _ lo hi X _ _ Z).cost + _
    dsimp only [rowD]
    omega

end RangeLIS.PaperText.Below
