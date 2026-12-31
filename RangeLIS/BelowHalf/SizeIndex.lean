module

public import RangeLIS.BelowHalf.PieceCGeo
public import RangeLIS.BelowHalf.SizeCells
public import RangeLIS.BelowHalf.SizeSnap

/-!
# The readings of the imported indices, right after an installation

`BirthSmall` (`SizeTerm.lean`) asks for a bound for what the short and leg indices of an installation return, for **all** arguments. Here it is proved for the programs of `innerK`, for any
points, windows and marks, right or wrong. `w` bounds the width of the strip, `n` is the bound for the coordinates that the index is given.

* **`new_short_reads`**: at most `7 L + 6 w + 4 (d + 2) ^ 2 |Z|`, with `L = 2 (2 w + 1) (2 n + 3)` and `d` the logarithm of `26 n ^ 2 + 6`. The thresholds are clamped (`Frame.clamp`), so their codes are at
  most `L`; the store of the kernel has had at most two additions of 1 or -1 for each of at most `2 |Z|` cells (`stat_length`).
* **`new_leg_reads`**: at most `3 m (26 n ^ 2 + 8)` for at most `m` points and `m` marks: right after the installation the log is empty, so this is a reading of the static oracle.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock.K6

open DynLIS.CubeOuter RangeLIS RangeLIS.Steps WaveLIS DirectLIS

theorem glue_length (B : ℕ) (X : ℤ) (x y : Cells) : (glue B X x y).val.length = x.length := by
  simp only [glue, val_bind, val_mapL, val_lenL, val_ofPair, List.length_map, (ant_length ..).1, msort_length]

theorem ids_length (X Y : ℤ) (p q : Eye) : ∀ Z : List Point, (ids X Y p q Z).val.length = 2 * Z.length
  | [] => rfl
  | z :: Z => by simp only [ids, val_bind, val_pure, List.length_cons, ids_length X Y p q Z]; omega

/-- **At most two cells for each point.** -/
theorem stat_length (B : ℕ) (X Y : ℤ) (p q : Eye) : ∀ (k : ℕ) (l r : ℤ) (Z : List Point), (r - l).toNat ≤ k → (stat B X Y p q l r Z).val.length ≤ 2 * Z.length
  | k, l, r, [], _ => by simp [stat]
  | k, l, r, [z], _ => by rw [stat]; simp [oneCells]
  | k, l, r, a :: b :: Z, h => by
    rw [stat]
    simp only [val_bind]
    split_ifs with hl
    · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      simp only [val_bind, val_filterL, val_appendL, glue_length, List.length_append, ids_length]
      have u := stat_length B X Y p q k l ((l + r) / 2) ((a :: b :: Z).filter fun z => decide (z.1 ≤ (l + r) / 2)) (by omega)
      have s := List.length_eq_length_filter_add (l := a :: b :: Z) fun z => decide (z.1 ≤ (l + r) / 2)
      have e : ((a :: b :: Z).filter fun z => !decide (z.1 ≤ (l + r) / 2)) = (a :: b :: Z).filter fun z => decide ((l + r) / 2 < z.1) :=
        List.filter_congr fun z _ => by by_cases h : z.1 ≤ (l + r) / 2 <;> simp [h, not_lt.2, not_le.1]
      rw [e] at s
      omega
    · exact Nat.zero_le _
    · simp
    · simp

theorem fill_adds {n : ℕ} (X Y : ℤ) (p q : Eye) : ∀ (cs : Cells) (k : ℕ) (w : CellSum), CellSum.Adds n k w → CellSum.Adds n (k + 2 * cs.length) (fill domOps X Y p q cs w).val
  | [], k, w, h => h
  | x :: cs, k, w, h => by
    have := fill_adds X Y p q cs (k + 2) _ ((h.add x.1 x.2 1 (by simp)).add x.1 (twin X Y p q x.1).val (-1) (by simp))
    rw [show k + 2 * (x :: cs).length = k + 2 + 2 * cs.length by simp only [List.length_cons]; omega]
    exact this

theorem kerB_adds (n B : ℕ) (X Y : ℤ) (p q : Eye) (Z : List Point) : ∃ k ≤ 4 * Z.length, CellSum.Adds n k (kerB domOps n B X Y p q Z).val :=
  ⟨0 + 2 * (stat B X Y p q 0 X Z).val.length, by have := stat_length B X Y p q _ 0 X Z le_rfl; omega, by
    have := fill_adds (n := n) X Y p q (stat B X Y p q 0 X Z).val 0 _ .empty
    exact this⟩

theorem adds_k {n k : ℕ} {d : CellSum} (h : CellSum.Adds n k d) : d.k = (K3.wide n).val.1 := by
  induction h with
  | empty => rfl
  | add _ _ _ _ _ ih => exact ih

/-- **A reading of a new strip**, for any arguments. -/
theorem strip_reads (n : ℕ) (X Y : ℤ) (p q : ℤ → Steps ℤ) (Z : List Point) {Q : ℤ} (hQ : 0 ≤ Q) {s t : ℤ} (h : ∀ a b, a = (p s).val → b = (q t).val → max 0 (a - b) + max 0 (a + s - (b + t)) ≤ Q) :
    |((stripOps domOps).read ((stripOps domOps).build n X Y p q Z).val.1 s t).val| ≤ Q + ((K3.wide n).val.1 + 1) ^ 2 * (4 * Z.length) := by
  have h := h _ _ rfl rfl
  have pos : 0 ≤ (((K3.wide n).val.1 : ℤ) + 1) ^ 2 * (4 * Z.length) := by positivity
  simp only [stripOps, val_bind, val_pure, kread]
  cases hw : (buildT domOps n (bits n).val X Y p q 0 X Z).val.pq with
  | none => simp only [val_pure]; rw [abs_le]; constructor <;> omega
  | some w =>
    have hk : ∃ k ≤ 4 * Z.length, CellSum.Adds n k w := by
      rw [buildT] at hw
      simp only [val_bind, val_ite] at hw
      split_ifs at hw
      · simp [Tree.pq, Tree.kers] at hw
      all_goals
        simp only [val_bind, val_pure, Tree.pq, Tree.kers, Option.map_some, Option.some.injEq] at hw
        exact hw ▸ kerB_adds ..
    obtain ⟨k, k1, k2⟩ := hk
    have b := k2.size.2 s t
    rw [adds_k k2] at b
    have b' : (((K3.wide n).val.1 : ℤ) + 1) ^ 2 * k ≤ (((K3.wide n).val.1 : ℤ) + 1) ^ 2 * (4 * Z.length) := mul_le_mul_of_nonneg_left (by exact_mod_cast k1) (by positivity)
    simp only [val_bind, val_pure]
    change |_ + (domOps.sum w s t).val| ≤ _
    have b : |(domOps.sum w s t).val| ≤ (((K3.wide n).val.1 : ℤ) + 1) ^ 2 * (4 * Z.length) := b.trans b'
    rw [abs_le] at b ⊢
    constructor <;> omega

end DynLIS.CubeBlock.K6

namespace DynLIS.CubeBlock.K9

open DynLIS.CubeOuter RangeLIS RangeLIS.Steps WaveLIS

/-- The bound for the codes of a strip of width at most `w`. -/
def code (w n : ℕ) : ℤ := 2 * (2 * w + 1) * (2 * n + 3)

theorem code_pos (w n : ℕ) : 0 ≤ code w n := by unfold code; positivity

/-- The code of a clamped threshold, for any threshold. -/
theorem key_size {w n : ℕ} {l r : ℤ} (hw : |r - l| ≤ w) (i : ℤ) : |(frame n l r).key ((frame n l r).clamp i)| ≤ code w n := by
  obtain ⟨c, hc, e⟩ : ∃ c : ℤ, (0 ≤ c ∧ c ≤ 2 * (n + 1)) ∧ (frame n l r).clamp i + (n + 1) = c := ⟨_, by unfold Frame.clamp frame; dsimp only; omega, rfl⟩
  have h1 : |c * (2 * (r - l) + 1) + 2 * (r - l)| ≤ 2 * (n + 1) * (2 * w + 1) + 2 * w := by
    refine (abs_add_le _ _).trans (add_le_add ?_ (by rw [abs_mul]; simpa using hw))
    rw [abs_mul, abs_of_nonneg hc.1]
    exact mul_le_mul hc.2 ((abs_add_le _ _).trans (by rw [abs_mul]; simpa using hw)) (abs_nonneg _) (by positivity)
  have e' : (frame n l r).key ((frame n l r).clamp i) = 2 * (c * (2 * (r - l) + 1) + 2 * (r - l)) + 2 := by rw [← e]; rfl
  have e2 : code w n = 2 * (2 * (n + 1) * (2 * w + 1) + 2 * w) + 2 := by unfold code; ring
  rw [e', e2]
  rw [abs_le] at h1 ⊢
  constructor <;> omega

theorem box_size {w n : ℕ} {l r : ℤ} (hw : |r - l| ≤ w) : |(frame n l r).X| ≤ 2 * w ∧ |(frame n l r).Y| ≤ code w n := by
  refine ⟨by simp only [frame, Frame.X, abs_mul]; simpa using hw, ?_⟩
  simp only [frame, Frame.Y, code, abs_mul]
  refine mul_le_mul (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by rw [abs_mul]; simpa using hw)) (by norm_num)) ?_ (abs_nonneg _) (by positivity)
  rw [abs_of_nonneg (by positivity)]; push_cast; omega

/-- **The bound for all readings of a new short index**, for at most `m` points. -/
def shortCap (w n m : ℕ) : ℤ := 7 * code w n + 6 * w + ((K3.wide (size n)).val.1 + 1) ^ 2 * (4 * m)

theorem new_short_reads {w n m : ℕ} {l r : ℤ} (hw : |r - l| ≤ w) (W : Win) {Z : List Point} (hZ : Z.length ≤ m) (i j : ℤ) :
    |((shortsAt n l r).read ((shortsAt n l r).build W Z).val i j).val| ≤ shortCap w n m := by
  have a := key_size (n := n) hw i
  have b := key_size (n := n) hw j
  obtain ⟨c, d⟩ := box_size (n := n) hw
  have c0 := code_pos w n
  have := K6.strip_reads (size n) (frame n l r).X (frame n l r).Y lowS (highS (frame n l r)) (Z.map (frame n l r).point) (Q := 7 * code w n + 6 * w) (by positivity)
    (s := (frame n l r).key ((frame n l r).clamp i)) (t := (frame n l r).key ((frame n l r).clamp j) - (frame n l r).X) (fun x y hx hy => by
      simp only [lowS, highS, val_bind, val_pure] at hx hy
      rw [abs_le] at a b c d
      omega)
  rw [List.length_map] at this
  refine this.trans ?_
  unfold shortCap
  have : (((K3.wide (size n)).val.1 : ℤ) + 1) ^ 2 * (4 * Z.length) ≤ ((K3.wide (size n)).val.1 + 1) ^ 2 * (4 * m) := mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.mul_le_mul_left 4 hZ) (by positivity)
  omega

/-- **The bound for all readings of a new leg index**, for at most `m` points and `m` marks. -/
def legCap (n m : ℕ) : ℤ := 3 * m * (size n + 2)

/-- The static oracle inside. -/
theorem side_reads (n T : ℕ) (X Y : ℤ) (cut : ℤ → Steps ℤ) (src Z : List Point) (i : ℕ) (j : ℤ) :
    |(sideOps.read (sideOps.build n T X Y cut src Z).val i j).val| ≤ (src.length + 2 * Z.length) * (n + 2) := by
  have e : (sideOps.read (sideOps.build n T X Y cut src Z).val i j).val = (snapOps.read (snapOps.build n src Z).val i (X, j)).val + 0 := rfl
  obtain ⟨a, b⟩ := K4.read_size n src Z i (X, j)
  have c : (K4.build n src Z).val.spots.size ≤ (src.length + 2 * Z.length) * (n + 2) := by
    simp only [K4.build, val_bind, val_pure, val_toArrayL, val_ofPair, List.size_toArray, msort_length]
    refine (K4.gather_cost (k := n + 2) ?_ _).2.trans (le_of_eq ?_)
    · have := Nat.lt_two_pow_self (n := n + 1)
      rw [show n + 2 = (n + 1) + 1 by omega, pow_succ]; omega
    · simp only [K4.terminals, val_bind, val_mapL, val_appendL, List.length_append, List.length_map]; ring
  rw [e, add_zero]
  change |(K4.read (K4.build n src Z).val i (X, j)).val| ≤ _
  rw [abs_of_nonneg a]
  exact b.trans (by exact_mod_cast c)

theorem split_length (F : Frame) (a : Array Point) : ∀ (Z acc : List Point), (splitS F a Z acc).val.1.length + (splitS F a Z acc).val.2.length = Z.length + acc.length
  | [], acc => by simp [splitS]
  | z :: Z, acc => by
    simp only [splitS, val_bind, val_ite]
    split_ifs
    · have := split_length F a Z acc
      simp only [val_bind, val_pure, List.length_cons]; omega
    · have := split_length F a Z (F.turn (F.point z) :: acc)
      simp only [List.length_cons] at this ⊢; omega

theorem back_length (F : Frame) : ∀ (ps acc : List Point), (backS F ps acc).val.length = ps.length + acc.length
  | [], acc => by simp [backS]
  | p :: ps, acc => by
    simp only [backS, val_bind, back_length F ps, List.length_cons]; omega

/-- **The readings of a new leg index**, for any arguments. -/
theorem new_leg_reads {n m : ℕ} (T : ℕ) (l r : ℤ) (W : Win) {Z ps : List Point} (hZ : Z.length ≤ m) (hp : ps.length ≤ m) (t : ℕ) (i : ℤ) :
    |((legsAt T n l r).readF ((legsAt T n l r).build W Z ps).val t i).val| ≤ legCap n m ∧ |((legsAt T n l r).readB ((legsAt T n l r).build W Z ps).val t i).val| ≤ legCap n m := by
  have s := split_length (frame n l r) ps.toArray Z []
  have b := back_length (frame n l r) ps []
  have key : ∀ a c : ℕ, a ≤ m → c ≤ m → ((a : ℤ) + 2 * c) * (size n + 2) ≤ legCap n m := fun a c ha hc => by
    unfold legCap
    exact mul_le_mul_of_nonneg_right (by omega) (by positivity)
  constructor
  · simp only [legsAt, legOps, legFrontS, legBuildS, val_bind, val_pure, val_ite, val_toArrayL]
    split_ifs
    · simp only [val_pure, abs_zero]; unfold legCap; positivity
    · refine (side_reads ..).trans (key _ _ ?_ ?_)
      · simp only [List.length_nil] at b; omega
      · simp only [List.length_nil] at s; omega
  · simp only [legsAt, legOps, legBackS, legBuildS, val_bind, val_pure, val_toArrayL, val_mapL]
    refine (side_reads ..).trans (key _ _ ?_ ?_)
    · rw [List.length_map]; exact hp
    · simp only [List.length_nil] at s; omega

end DynLIS.CubeBlock.K9
