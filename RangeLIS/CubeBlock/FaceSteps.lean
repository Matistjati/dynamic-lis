module

public import RangeLIS.CubeBlock.FaceTurn

/-!
# The programs for the legs of a layer: their values and steps, one by one

* Rounding: `ceil_le` (`Frame.ceil` is the adjoint of `Frame.key`), `jump_spec`, `band_spec` (intervals of keys as intervals of values).
* `sideS_val`: the first pivot to the left of the point has the least value of all of these, so one comparison is enough.
* `splitS_val`, `backS_val`, `cutS_val`, `turnS_val`, `bandsS_val`: the lists and cuts of `FaceTurn.lean`; and the steps of each program.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock

open WaveLIS CubeOuter

namespace K9

open RangeLIS Steps K3

variable {F : Frame}

/-! ### From keys to values -/

theorem key_eq (i : ℤ) : F.key i = (4 * F.M + 2) * (i + F.U + 1) := codeValue_eq i

theorem ceil_le (hM : 0 ≤ F.M) (x i : ℤ) : F.ceil x ≤ i ↔ x ≤ F.key i := by
  have h := Int.le_ediv_iff_mul_le (a := -(i + F.U + 1)) (b := -x) (c := 4 * F.M + 2) (by omega)
  have e : -(i + F.U + 1) * (4 * F.M + 2) = -F.key i := by rw [key_eq]; ring
  rw [e] at h
  unfold Frame.ceil; omega

theorem key_top : F.key F.U = F.Y := slot_top

theorem key_mono (hM : 0 ≤ F.M) {i j : ℤ} (h : i ≤ j) : F.key i ≤ F.key j := by
  rw [key_eq, key_eq]; exact mul_le_mul_of_nonneg_left (by omega) (by omega)

theorem key_nonneg (hM : 0 ≤ F.M) {i : ℤ} (h : -F.U ≤ i) : 0 ≤ F.key i := by
  rw [key_eq]; exact mul_nonneg (by omega) (by omega)

theorem key_le_top (hM : 0 ≤ F.M) {i : ℤ} (h : i ≤ F.U) : F.key i ≤ F.Y := key_top (F := F) ▸ key_mono hM h

/-- A span of keys, as a set. -/
def In' (o : Span) (x : ℤ) : Prop := ∃ I ∈ o, I.1 ≤ x ∧ x ≤ I.2

instance (o : Span) (x : ℤ) : Decidable (In' o x) := inferInstanceAs (Decidable (∃ I ∈ o, _))

theorem jump_spec (hM : 0 ≤ F.M) (hU : 0 ≤ F.U) (o : Span) {j : ℤ} (hj : -F.U ≤ j) :
    bump (F.jump o) j = if In' o (F.key (F.clamp j)) then 1 else 0 := by
  unfold bump
  congr 1
  rw [eq_iff_iff]
  rcases o with _ | I
  · simp [In', Frame.jump]
  · have h1 := ceil_le hM I.1 (F.clamp j)
    have h2 := ceil_le hM (I.2 + 1) (F.clamp j)
    unfold Frame.clamp at h1 h2 ⊢
    simp only [In', Frame.jump, Option.mem_def, Option.some.injEq, exists_eq_left']
    split_ifs with h3 h4 <;> simp [Jump.At] <;> omega

theorem band_spec (hM : 0 ≤ F.M) (o : Span) {y i : ℤ} (hy : y ≤ F.U) (hy' : -F.U < y) :
    (∃ b ∈ F.band y o, b.Row i) ↔ i < y ∧ In' o (F.Y - F.key (F.clamp i)) := by
  rcases o with _ | I
  · simp [In', Frame.band]
  · have h1 := ceil_le hM (F.Y - I.2) (F.clamp i)
    have h2 := ceil_le hM (F.Y - I.1 + 1) (F.clamp i)
    unfold Frame.clamp at h1 h2 ⊢
    simp only [In', Frame.band, Option.mem_def, Option.some.injEq, exists_eq_left']
    split_ifs with h3 h4 <;> simp [Band.Row] <;> omega

/-! ### The side of a point -/

theorem getD_of {α : Type} {l : List α} {t : ℕ} {x d : α} (h : l[t]? = some x) : l.toArray.getD t d = x := by
  simp [h]

variable {ps : List Point} {z : Point}

theorem sideS_val (hs : Stairs ps) (z : Point) : (sideS ps.toArray z).val = decide (High ps z) := by
  simp only [sideS, val_bind, val_pure, List.size_toArray]
  set p : ℤ → Steps Bool := fun i => do
    tick
    return decide ((ps.toArray.getD i.toNat (0, 0)).1 < z.1) with hp
  have pv : ∀ (t : ℕ) (q : Point), ps[t]? = some q → (p t).val = decide (q.1 < z.1) := fun t q h => by
    simp only [hp, val_bind, val_pure, Int.toNat_natCast, getD_of h]
  have get : ∀ i : ℤ, 0 ≤ i → i < ps.length → ∃ q, ps[i.toNat]? = some q := fun i h1 h2 => ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have mono : ∀ (s t : ℕ) (a b : Point), s ≤ t → ps[s]? = some a → ps[t]? = some b → a.2 ≤ b.2 ∧ b.1 ≤ a.1 := fun s t a b h ha hb => by
    rcases h.eq_or_lt with rfl | h
    · rw [ha] at hb; cases hb; exact ⟨le_rfl, le_rfl⟩
    · obtain ⟨h1, e1⟩ := List.getElem?_eq_some_iff.1 ha
      obtain ⟨h2, e2⟩ := List.getElem?_eq_some_iff.1 hb
      have := List.pairwise_iff_getElem.1 hs s t h1 h2 h
      rw [e1, e2] at this; exact ⟨this.1, this.2.le⟩
  have up : Up 0 (ps.length - 1) p := fun i j h1 h2 h3 h => by
    obtain ⟨a, ha⟩ := get i h1 (by omega)
    obtain ⟨b, hb⟩ := get j (by omega) (by omega)
    have e1 := pv _ a ha; have e2 := pv _ b hb
    rw [Int.toNat_of_nonneg (by omega)] at e1 e2
    rw [e1, decide_eq_true_eq] at h
    rw [e2, decide_eq_true_eq]
    have := mono _ _ a b (Int.toNat_le_toNat h2) ha hb; omega
  obtain ⟨e1, e2, e3, _⟩ := first_edge p _ 0 (ps.length - 1) le_rfl (by omega)
  generalize hr : (first 0 (ps.length - 1) p).val = r at e1 e2 e3
  rw [decide_eq_decide]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨a, ha⟩ := get r e1 h1
    have t := e3 (by omega)
    have e := pv _ a ha
    rw [Int.toNat_of_nonneg e1, t, eq_comm, decide_eq_true_eq] at e
    rw [getD_of ha] at h2
    exact ⟨a, List.mem_of_getElem? ha, e, h2⟩
  · rintro ⟨q, hq, h1, h2⟩
    obtain ⟨t, ht⟩ := List.getElem?_of_mem hq
    have lt := (List.getElem?_eq_some_iff.1 ht).1
    have := (first_iff up (i := t) (by omega) (by omega)).1 (by rw [pv t q ht]; exact decide_eq_true h1)
    rw [hr] at this
    obtain ⟨a, ha⟩ := get r e1 (by omega)
    refine ⟨by omega, ?_⟩
    rw [getD_of ha]
    exact (mono _ t a q (by omega) ha ht).1.trans_lt h2

theorem sideS_cost {n : ℕ} (h : ps.length ≤ n) (z : Point) : (sideS ps.toArray z).cost ≤ 2 * lg n + 1 := by
  simp only [sideS, cost_bind, cost_pure, List.size_toArray, add_zero]
  exact (first_cost_le (N := n) (κ := 1) (by omega) fun i _ _ => by simp).trans (by omega)

/-! ### Lists -/

theorem splitS_val (hs : Stairs ps) (Z acc : List Point) : (splitS F ps.toArray Z acc).val = (upper F ps Z, lower F ps Z ++ acc) := by
  induction Z generalizing acc with
  | nil => simp [splitS, upper, lower, turned]
  | cons z Z ih =>
    simp only [splitS, val_bind, val_ite, sideS_val hs, decide_eq_true_eq]
    split_ifs with h
    · simp [ih, upper, lower, h]
    · simp [ih, upper, lower, turned, h]

theorem splitS_cost {n : ℕ} (h : ps.length ≤ n) (Z acc : List Point) : (splitS F ps.toArray Z acc).cost ≤ (2 * lg n + 2) * (Z.length + 1) := by
  induction Z generalizing acc with
  | nil => simp [splitS]
  | cons z Z ih =>
    have := sideS_cost h z
    simp only [splitS, cost_bind, cost_tick, cost_ite, cost_pure, List.length_cons]
    have e : (2 * lg n + 2) * (Z.length + 1 + 1) = (2 * lg n + 2) * (Z.length + 1) + (2 * lg n + 2) := by ring
    have a := ih acc; have b := ih (F.turn (F.point z) :: acc)
    split_ifs <;> omega

theorem backS_run (ps acc : List Point) : (backS F ps acc).val = (ps.map fun p => F.back (F.pivot p)).reverse ++ acc ∧
    (backS F ps acc).cost = ps.length + 1 := by
  induction ps generalizing acc with
  | nil => simp [backS]
  | cons p ps ih => simp [backS, ih]; omega

theorem roofS_run (s : ℤ) (src : List Point) : (roofS F s src).val = K2.roof F.X F.Y (src.map fun p => (p.1 + 1, p.2 + 1)) s ∧
    (roofS F s src).cost = src.length + 1 := by
  induction src with
  | nil => simp [roofS, K2.roof]
  | cons p ps ih =>
    constructor
    · simp only [roofS, val_bind, val_pure, ih.1]; simp [K2.roof]
    · simp only [roofS, cost_bind, cost_tick, cost_pure, ih.2, List.length_cons]; omega

theorem cutS_reads (src : List Point) : Reads (cutV F src) (cutS F src) (src.length + 1) := fun s => by
  simp only [cutS, val_bind, val_pure, cost_bind, cost_pure, roofS_run]
  exact ⟨rfl, le_rfl⟩

theorem turnS_reads (src : List Point) : Reads (cutT F src) (turnS F src) (src.length + 1) := fun s => by
  have := cutS_reads (F := F) src (F.Y - F.X - s)
  simp only [turnS, val_bind, val_pure, cost_bind, cost_pure, this.1]
  exact ⟨rfl, this.2⟩

theorem bandsS_val (a : Array Point) (os : List Span) (acc : List (Option Band × Option Jump)) :
    (bandsS F a os os.length acc).val = os.reverse.zipIdx.map (fun x => (F.band (a.getD x.2 (0, 0)).2 x.1, none)) ++ acc := by
  induction os generalizing acc with
  | nil => simp [bandsS]
  | cons o os ih =>
    simp only [bandsS, val_bind, List.length_cons, Nat.add_sub_cancel, ih]
    simp [List.zipIdx_append]

theorem bandsS_cost (a : Array Point) (os : List Span) (t : ℕ) (acc : List (Option Band × Option Jump)) :
    (bandsS F a os t acc).cost = os.length + 1 := by
  induction os generalizing t acc with
  | nil => simp [bandsS]
  | cons o os ih => simp [bandsS, ih]; omega

end K9

end DynLIS.CubeBlock
