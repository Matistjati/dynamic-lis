module

public import RangeLIS.CubeBlock.LegsToggle

/-!
# The pieces of `T` ranks

`lv Z z`: the rank minus one, read as the score from `(0, 0)` to the vertex before `z`. `piecesS_ok`: piece `a` of the array holds the points with
`lv / T = a`, in the order of the grid, in `Õ(|Z|)` steps for all pieces together. `layerS_ok`: the points of rank `a T + 1`.
`cutAt a` is the cut below piece `a`, for `a ≥ 1`; `cut_past`: past it are the points of the pieces from `a` on. So the strip between two
neighbouring cuts is one piece (`between_cuts`, `between_low`), and its height is at most `T` (`piece_height`).
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock.K8

open WaveLIS CubeOuter RangeLIS Steps K3
open DirectLIS (Grid)

variable {γ τ σ δ : Type} {A : Parts γ τ σ δ} {K : Kit A} {X Y : ℤ} {Z : Grid} {z : Point} {T n : ℕ}

/-- The rank, from zero. -/
def lv (Z : Grid) (z : Point) : ℕ := rank Z z - 1

theorem rank_lv (Z : Grid) (z : Point) : rank Z z = lv Z z + 1 := by unfold lv rank; omega

theorem score_lv (h : InGrid X Y Z) (z : Point) : score Z (0, 0) (z.1 - 1, z.2 - 1) = lv Z z := by
  have : Z.filter (WaveLIS.interior (0, 0) (z.1 - 1, z.2 - 1)) = Z.filter fun p => decide (p.1 < z.1 ∧ p.2 < z.2) := List.filter_congr fun p hp => by
    have := h.box p hp
    simp only [WaveLIS.interior, decide_eq_decide]; omega
  unfold score lv rank; rw [this]; omega

theorem lv_lt (h : InGrid X Y Z) (hz : z ∈ Z) : lv Z z + 1 ≤ lis (Z.map Prod.snd) := by
  obtain ⟨C, hc, sub, len⟩ := K2.rank_ex h.sorted z
  have := K2.chain_le (C := C ++ [z]) h.sorted (List.pairwise_append.2 ⟨hc, List.pairwise_singleton _ _, fun a ha b hb => by
    rw [List.mem_singleton] at hb; exact hb ▸ (sub a ha).2⟩) fun a ha => by
      rcases List.mem_append.1 ha with ha | ha
      · exact (sub a ha).1
      · rw [List.mem_singleton] at ha; exact ha ▸ hz
  rw [List.length_append, List.length_singleton, len, rank_lv] at this
  exact this

/-! ### Lists and arrays -/

theorem topS_ok (l : List Ranked) : (∀ r ∈ l, r.1 ≤ (topS l).val) ∧ (∀ m, (∀ r ∈ l, r.1 ≤ m) → (topS l).val ≤ m) ∧ (topS l).cost = l.length + 1 := by
  induction l with
  | nil => simp [topS]
  | cons r l ih =>
    obtain ⟨a, b, c⟩ := ih
    simp only [topS, val_bind, val_pure, cost_bind, cost_tick, cost_pure, c, List.length_cons, List.mem_cons, forall_eq_or_imp]
    exact ⟨⟨le_max_left _ _, fun x hx => (a x hx).trans (le_max_right _ _)⟩, fun m h => max_le h.1 (b m h.2), by omega⟩

theorem fillS_ok (T : ℕ) (B : Array (List Ranked)) (l : List Ranked) (h : ∀ r ∈ l, r.1 / T < B.size) : (fillS T l B).val.size = B.size ∧
    (∀ a, (fillS T l B).val.getD a [] = l.filter (fun r => decide (r.1 / T = a)) ++ B.getD a []) ∧ (fillS T l B).cost = 2 * l.length + 1 := by
  induction l with
  | nil => simp [fillS]
  | cons r l ih =>
    obtain ⟨s, v, c⟩ := ih fun x hx => h x (by simp [hx])
    have hr := h r (by simp)
    simp only [fillS, val_bind, val_writeA, cost_bind, cost_tick, cost_writeA, c, List.length_cons, Array.size_setIfInBounds]
    refine ⟨s, fun a => ?_, by omega⟩
    have va := v a
    rw [Array.getD_eq_getD_getElem?] at va ⊢
    rw [Array.getElem?_setIfInBounds, s]
    by_cases ra : r.1 / T = a
    · rw [ite_eq_left ra, ite_eq_left hr, Option.getD_some, v, List.filter_cons_of_pos (by simpa using ra), List.cons_append, ra]
    · rw [ite_eq_right ra, va, List.filter_cons_of_neg (by simpa using ra)]

/-- The points of piece `a`. -/
def piece (T : ℕ) (Z : Grid) (a : ℕ) : Grid := Z.filter fun z => decide (lv Z z / T = a)

/-- What the array of pieces holds. -/
def Pieces (T : ℕ) (Z : Grid) (B : Array (List Ranked)) : Prop :=
  ∀ a, B.getD a [] = (Z.map fun z => (lv Z z, z)).filter fun r => decide (r.1 / T = a)

theorem Pieces.pts {B : Array (List Ranked)} (h : Pieces T Z B) (a : ℕ) : (B.getD a []).map Prod.snd = piece T Z a := by
  rw [h a, List.filter_map, List.map_map]; exact List.map_id' _

theorem Pieces.len {B : Array (List Ranked)} (h : Pieces T Z B) (a : ℕ) : (B.getD a []).length = (piece T Z a).length := by
  rw [← h.pts a, List.length_map]

/-- The points of the first rank of piece `a`. -/
def layer (T : ℕ) (Z : Grid) (a : ℕ) : Grid := Z.filter fun z => decide (rank Z z = a * T + 1)

theorem layerS_ok (hT : 1 ≤ T) {B : Array (List Ranked)} (h : Pieces T Z B) (a : ℕ) :
    (layerS T B a).val.toList = layer T Z a ∧ (layerS T B a).cost ≤ 3 * ((piece T Z a).length + 1) := by
  constructor
  · simp only [layerS, val_bind, val_filterL, val_mapL, val_toArrayL]
    rw [h a, List.filter_filter, List.filter_map, List.map_map]
    refine (List.map_id' _).trans (List.filter_congr fun z _ => ?_)
    simp only [Function.comp, rank_lv, Nat.add_right_cancel_iff]
    by_cases c : lv Z z = a * T
    · simp [c, Nat.mul_div_cancel a (show 0 < T by omega)]
    · simp [c]
  · have := List.length_filter_le (fun r : Ranked => decide (r.1 = a * T)) (B.getD a [])
    simp only [layerS, cost_bind, val_filterL, val_mapL, cost_filterL, cost_mapL, cost_toArrayL, List.length_map]
    rw [← h.len a]; omega

theorem piecesS_ok (h : InGrid X Y Z) (hn : X + Y ≤ n) (hX : 0 ≤ X) (hY : 0 ≤ Y) {H : ℕ} (hH : lis (Z.map Prod.snd) ≤ H) :
    Pieces T Z (piecesS A n T Z).val.2 ∧ (piecesS A n T Z).val.1 ≤ H / T ∧ (∀ z ∈ Z, lv Z z / T ≤ (piecesS A n T Z).val.1) ∧
      (piecesS A n T Z).cost ≤ (3 * K.pN.unit n 0 + 10) * (Z.length + 1 + H / T) := by
  have sn := K.snap n [(0, 0)] Z h.sorted h.keys (List.pairwise_singleton _ _) (fun z hz => by
    rcases List.mem_append.1 hz with hz | hz
    · have := h.box z hz; omega
    · rw [List.mem_singleton] at hz; subst hz; dsimp only; omega) (fun z hz p hp => by
      rw [List.mem_singleton] at hp; subst hp; have := h.box z hz; dsimp only; omega)
  have rd := fun z (hz : z ∈ Z) => by
    have b := h.box z hz
    exact sn.2 0 (0, 0) (z.1 - 1, z.2 - 1) rfl ⟨by dsimp only; omega, by dsimp only; omega⟩ (by dsimp only; omega) (by dsimp only; omega)
  simp only [piecesS, val_bind, val_pure, val_traverseL, val_replicateL, val_toArrayL, cost_bind, cost_pure, cost_replicateL, cost_toArrayL,
    List.length_replicate]
  set f : Point → Steps Ranked := fun z => do
    let r ← A.snap.read (A.snap.build n [(0, 0)] Z).val 0 (z.1 - 1, z.2 - 1)
    return (r.toNat, z) with hf
  have fv : Z.map (fun z => (f z).val) = Z.map fun z => (lv Z z, z) := List.map_congr_left fun z hz => by
    simp only [hf, val_bind, val_pure, (rd z hz).1, score_lv h, Int.toNat_natCast]
  have fc := cost_traverseL_le f Z (K.pN.unit n 0) fun z hz => by simpa [hf] using (rd z hz).2
  have e1 : (fun x => (((A.snap.read (A.snap.build n [(0, 0)] Z).val 0 (x.1 - 1, x.2 - 1)).val.toNat, x) : Ranked)) = fun z => (f z).val := rfl
  simp only [e1, fv]
  set l : List Ranked := Z.map fun z => (lv Z z, z) with hl
  have ll : l.length = Z.length := by rw [hl, List.length_map]
  obtain ⟨t1, t2, t3⟩ := topS_ok l
  have tH : (topS l).val ≤ H := t2 H fun r hr => by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hr
    have := lv_lt h hz; dsimp only; omega
  have small : ∀ r ∈ l, r.1 / T ≤ (topS l).val / T := fun r hr => Nat.div_le_div_right (t1 r hr)
  have fl := fillS_ok T (List.replicate ((topS l).val / T + 1) []).toArray l fun r hr => by
    simp only [List.size_toArray, List.length_replicate]; exact Nat.lt_succ_of_le (small r hr)
  have dv := Nat.div_le_div_right (c := T) tH
  refine ⟨fun a => ?_, dv, fun z hz => small (lv Z z, z) (List.mem_map_of_mem hz), ?_⟩
  · rw [fl.2.1 a]
    have : (List.replicate ((topS l).val / T + 1) ([] : List Ranked)).toArray.getD a [] = [] := by
      rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_replicate]; split_ifs <;> rfl
    rw [this, List.append_nil]
  · have s1 := sn.1
    simp only [List.length_singleton] at s1
    rw [t3, fl.2.2, ll]
    generalize K.pN.unit n 0 = u at *
    generalize (topS l).val / T = q at *
    generalize H / T = q' at *
    have : (3 * u + 10) * (Z.length + 1 + q') = 3 * (u * Z.length) + 3 * u + 3 * (u * q') + 10 * Z.length + 10 + 10 * q' := by ring
    have : u * (Z.length + 1 + 1) = u * Z.length + 2 * u := by ring
    have : (u + 1) * Z.length = u * Z.length + Z.length := by ring
    omega

/-! ### The cuts between the pieces -/

/-- The cut below piece `a ≥ 1`. -/
def cutAt (X Y : ℤ) (T : ℕ) (Z : Grid) (a : ℕ) : ℤ → ℤ := above X Y (layer T Z a)

section

variable (R : RankCutStmt) (h : InGrid X Y Z) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hT : 1 ≤ T)

include R h hX hY

theorem cut_ok (a : ℕ) : IsCut X Y (cutAt X Y T Z a) ∧ Tight X Y (cutAt X Y T Z a) (layer T Z a) :=
  ⟨(R X Y Z (a * T) hX hY h).1, (R X Y Z (a * T) hX hY h).2.1⟩

include hT

theorem cut_past (a : ℕ) (hz : z ∈ Z) : Past (cutAt X Y T Z a) z ↔ a ≤ lv Z z / T := by
  have r := (R X Y Z (a * T) hX hY h).2.2 z hz
  rw [rank_lv] at r
  rw [Nat.le_div_iff_mul_le (by omega)]
  exact r.trans (by omega)

theorem between_cuts (a : ℕ) : between (cutAt X Y T Z a) (cutAt X Y T Z (a + 1)) Z = piece T Z a := List.filter_congr fun z hz => by
  rw [decide_eq_decide, cut_past R h hX hY hT a hz, cut_past R h hX hY hT (a + 1) hz]; omega

theorem between_low {V : ℤ → ℤ} (hV : ∀ z ∈ Z, Past V z) : between V (cutAt X Y T Z 1) Z = piece T Z 0 := List.filter_congr fun z hz => by
  rw [decide_eq_decide, cut_past R h hX hY hT 1 hz]
  have := hV z hz
  simp only [this, true_and]
  generalize lv Z z / T = q
  omega

omit R hX hY in
theorem cut_under {V : ℤ → ℤ} (hV : IsCut X Y V) (a : ℕ) (past : ∀ z ∈ Z, a ≤ lv Z z / T → Past V z) : Under X Y V (cutAt X Y T Z a) :=
  K2.under_above hV (fun w hw => h.box w (List.mem_filter.1 hw).1) fun w hw => by
    obtain ⟨m, r⟩ := List.mem_filter.1 hw
    refine past w m ?_
    rw [decide_eq_true_eq, rank_lv] at r
    rw [show lv Z w = a * T by omega, Nat.mul_div_cancel _ (by omega)]

end

theorem piece_height (S : HeightStmt) (h : InGrid X Y Z) (hT : 1 ≤ T) (a : ℕ) : lis ((piece T Z a).map Prod.snd) ≤ T := by
  have := S X Y Z (a * T) T h
  rwa [show Z.filter (fun z => decide (a * T < rank Z z ∧ rank Z z ≤ a * T + T)) = piece T Z a from List.filter_congr fun z _ => by
    rw [decide_eq_decide, rank_lv, Nat.div_eq_iff (by omega)]
    omega] at this

/-- Beyond the last piece. -/
theorem layer_nil (hT : 1 ≤ T) {a : ℕ} (h : ∀ z ∈ Z, lv Z z / T < a) : layer T Z a = [] := List.filter_eq_nil_iff.2 fun z hz r => by
  have := h z hz
  rw [decide_eq_true_eq, rank_lv] at r
  rw [show lv Z z = a * T by omega, Nat.mul_div_cancel _ (by omega)] at this
  omega

end DynLIS.CubeBlock.K8
