import RangeLIS.Machine.BlocksSafeEvent
import RangeLIS.Machine.BlocksSafeK4
import RangeLIS.Machine.BlocksSafeK6h

/-!
# The numbers of an operation fit (12): the build of the legs on one side

* `corners_safe`, `live_safe`, `pieces_safe`, `layer_safe`: the parts of the build. `pieces_top`: the number of pieces times `T` is at most the greatest rank plus `T`, so the first rank of each piece fits.
* `stages_safe`: all strips but the first.
* **`legs_build`**: the hypotheses are those of `K8.build_held`, and `T ≤ B`. Nothing is asked of the sum `X + Y`.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.BlocksSafe

open DynLIS DynLIS.CubeBlock DynLIS.CubeOuter WaveLIS C.DynLIS.CubeBlock RangeLIS.Steps
open DynLIS.CubeBlock.K8 (real)

variable {σ : Setting} {A B C : ℤ} {m n T : ℕ} {E : DynLIS.CubeBlock.K8.Env DynLIS.CubeBlock.K4.Snap}

/-! ### The parts -/

theorem corners_safe (R : Room σ B A) (hC : C ≤ B) {ps : List Point} {y : ℤ} {acc : List Point} (hp : ∀ p ∈ ps, Nums.pt C p) (hy : |y| ≤ C) : K8.cornersS.Safe σ ps y acc := by
  refine ⟨fun ps y _ => (∀ p ∈ ps, Nums.pt C p) ∧ |y| ≤ C, ⟨hp, hy⟩, ?_⟩
  rintro ps y acc ⟨hp, hy⟩
  have l := R.lin; have f := far_top σ; have o := R.one; have y' := abs_le.1 hy
  refine ⟨fun _ => by far, ?_, ?_, fun _ _ _ => by far⟩
  · rintro p xs rfl; exact ⟨fun q hq => hp q (List.mem_cons_of_mem _ hq), (hp p List.mem_cons_self).2⟩
  · rintro p xs rfl; have := abs_le.1 (hp p List.mem_cons_self).1; far

theorem live_safe (hB : 2 * B + 1 ≤ Top σ) (hA : 0 ≤ A) {Z : List Point} {d : CellSum} (h : Nums.cellSum B A d) (hT : A + Z.length ≤ Top σ) : Own.K8.liveS σ Z d := by
  refine ⟨fun Z d => ∃ A, 0 ≤ A ∧ Nums.cellSum B A d ∧ A + Z.length ≤ Top σ, ⟨A, hA, h, hT⟩, ?_⟩
  rintro Z d ⟨A, hA, h, hT⟩
  constructor
  · rintro z xs rfl _ _ _
    rw [List.length_cons] at hT; push_cast at hT
    exact add_safe hA hB h _ _ (by rw [abs_one]; omega)
  · rintro z xs rfl _ rfl
    rw [List.length_cons] at hT; push_cast at hT
    exact ⟨A + |1|, by positivity, Nums.add_cells hA h z.1 z.2 1, by rw [abs_one]; omega⟩

theorem top_le {V : ℕ} : ∀ {l : List DynLIS.CubeBlock.K8.Ranked}, (∀ r ∈ l, r.1 ≤ V) → (DynLIS.CubeBlock.K8.topS l).val ≤ V
  | [], _ => Nat.zero_le _
  | r :: l, h => by
    simp only [DynLIS.CubeBlock.K8.topS, val_bind, val_pure]
    exact max_le (h r List.mem_cons_self) (top_le fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- What the build of the pieces needs: the points, and one snapshot with the source `(0, 0)`. -/
structure Pieces (B C : ℤ) (n : ℕ) (Z : List Point) : Prop where
  num : (n : ℤ) ≤ C
  pts : ∀ z ∈ Z, Nums.pt C z
  big : 2 * C + 2 ≤ B
  few : ((1 + 2 * Z.length : ℕ) : ℤ) * (n + 2) ≤ B

theorem Pieces.one {Z : List Point} (h : Pieces B C n Z) (Q : Point) (hQ : Q ∈ [((0 : ℤ), (0 : ℤ))]) : Nums.pt C Q := by
  have : (0 : ℤ) ≤ C := (Nat.cast_nonneg n).trans h.num
  rw [List.mem_singleton.1 hQ]; exact ⟨by simpa using this, by simpa using this⟩

theorem Pieces.snap {Z : List Point} (h : Pieces B C n Z) : Nums.snap B (DynLIS.CubeBlock.K4.build n [(0, 0)] Z).val :=
  DynLIS.CubeBlock.K4.build_nums h.num (fun p hp => (List.mem_append.1 hp).elim (h.one p) (h.pts p)) h.big (by have := h.few; simpa using this)

/-- Every rank is at most `(B + 1) ^ 2`. -/
theorem pieces_top (R : Room σ B A) {Z : List Point} (h : Pieces B C n Z) (T : ℕ) : (((DynLIS.CubeBlock.K8.piecesS real n T Z).val.1 : ℕ) : ℤ) ≤ (B + 1) ^ 2 ∧ (((DynLIS.CubeBlock.K8.piecesS real n T Z).val.1 * T : ℕ) : ℤ) ≤ (B + 1) ^ 2 := by
  have b := R.one
  have key : ∀ r ∈ (traverseL (fun z => (do
      let r ← real.snap.read (real.snap.build n [(0, 0)] Z).val 0 (z.1 - 1, z.2 - 1)
      return (r.toNat, z) : Run DynLIS.CubeBlock.K8.Ranked)) Z).val, r.1 ≤ ((B + 1) ^ 2).toNat := fun r hr => by
    rw [val_traverseL] at hr
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 hr
    exact Int.toNat_le_toNat ((le_abs_self _).trans (snap_read_near (by omega) h.snap 0 _))
  have top := top_le key
  have sq := sq_nonneg (B + 1)
  have q : (DynLIS.CubeBlock.K8.piecesS real n T Z).val.1 ≤ ((B + 1) ^ 2).toNat ∧ (DynLIS.CubeBlock.K8.piecesS real n T Z).val.1 * T ≤ ((B + 1) ^ 2).toNat := by
    simp only [DynLIS.CubeBlock.K8.piecesS, val_bind, val_pure]
    exact ⟨(Nat.div_le_self _ _).trans top, (Nat.div_mul_le_self _ _).trans top⟩
  omega

theorem pieces_safe (R : Room σ B A) {Z : List Point} (h : Pieces B C n Z) (T : ℕ) : Own.K8.piecesS σ n T Z := by
  have l := R.lin; have f := far_top σ; have b := R.one; have c := h.big
  have C0 : 0 ≤ C := (Nat.cast_nonneg n).trans h.num
  refine ⟨snap_build R (m := Z.length) (s := 1) C0 h.num h.one h.pts le_rfl le_rfl h.big (by have := h.few; push_cast at this ⊢; exact this), ?_, ?_⟩
  · rintro _ rfl
    refine traverseL_safe σ fun z hz => ?_
    have z1 := abs_le.1 (h.pts z hz).1; have z2 := abs_le.1 (h.pts z hz).2
    exact ⟨by far, by far, snap_read R h.snap 0 (abs_le.2 (by dsimp only; omega)) (abs_le.2 (by dsimp only; omega))⟩
  · rintro _ rfl _ rfl _ rfl
    have t := (pieces_top R h T).1
    simp only [DynLIS.CubeBlock.K8.piecesS, val_bind, val_pure] at t
    refine fit_nat ?_
    push_cast at t ⊢
    omega

theorem layer_safe {R : Array (List DynLIS.CubeBlock.K8.Ranked)} {a : ℕ} (h : ((a * T : ℕ) : ℤ) ≤ Top σ) : K8.layerS.Safe σ T R a := ⟨filterL_safe σ fun _ _ => fit_nat h, fun _ _ => mapL_safe σ fun _ _ => trivial⟩

/-! ### The strips -/

/-- What all strips of the build have in common. -/
structure Whole8 (B : ℤ) (m : ℕ) (E : DynLIS.CubeBlock.K8.Env DynLIS.CubeBlock.K4.Snap) (P : Array (List DynLIS.CubeBlock.K8.Ranked)) : Prop where
  env : Nums.env B E
  num : 2 * (E.n : ℤ) + 5 ≤ B
  x : |E.X| + 1 ≤ B
  y : |E.Y| + 1 ≤ B
  room : 2 * max (E.X + E.Y) E.src.length + 3 ≤ B
  few : 2 * (m : ℤ) ≤ B
  part : ∀ a, (P.getD a []).length ≤ m ∧ ∀ r ∈ P.getD a [], Nums.pt B r.2

variable {P : Array (List DynLIS.CubeBlock.K8.Ranked)}

theorem Whole8.cut (h : Whole8 B m E P) (T a : ℕ) : Nums.cut B (DynLIS.CubeBlock.K8.layerS T P a).val :=
  DynLIS.CubeBlock.K8.layer_cut T P a (by have : ((P.getD a []).length : ℤ) ≤ m := (by exact_mod_cast (h.part a).1); have := h.few; omega) (h.part a).2

/-- One strip between two cuts. -/
theorem Whole8.strip (R : Room σ B (4 * m)) (h : Whole8 B m E P) {lo hi : DynLIS.CubeBlock.K8.Cut} (h1 : Nums.cut B lo) (h2 : Nums.cut B hi) (a : ℕ) :
    Own.stripBuild σ E.n E.X E.Y (DynLIS.CubeBlock.K8.cutS E.X E.Y lo) (DynLIS.CubeBlock.K8.cutS E.X E.Y hi) (mapL Prod.snd (P.getD a [])).val ∧
      DynLIS.CubeBlock.K6.Held B (4 * m) ((stripOps domOps).build E.n E.X E.Y (DynLIS.CubeBlock.K8.cutS E.X E.Y lo) (DynLIS.CubeBlock.K8.cutS E.X E.Y hi) (mapL Prod.snd (P.getD a [])).val).val.1 ∧
      (((stripOps domOps).build E.n E.X E.Y (DynLIS.CubeBlock.K8.cutS E.X E.Y lo) (DynLIS.CubeBlock.K8.cutS E.X E.Y hi) (mapL Prod.snd (P.getD a [])).val).val.2.length : ℤ) ≤ Top σ := by
  have l := R.lin; have f := far_top σ; have n1 := h.num; have m1 := h.few
  have len : (mapL Prod.snd (P.getD a [])).val.length ≤ m := by rw [val_mapL, List.length_map]; exact (h.part a).1
  have len' : ((mapL Prod.snd (P.getD a [])).val.length : ℤ) ≤ m := by exact_mod_cast len
  have e1 := cut_eye h.env.2.1 h.env.2.2.1 h1
  have e2 := cut_eye h.env.2.1 h.env.2.2.1 h2
  refine ⟨strip_build R (by omega) h.env.2.1 h.env.2.2.1 e1 e2 (by omega), DynLIS.CubeBlock.K6.build_held (by omega) (Nums.wide_of (by omega)) h.env.2.1 h.env.2.2.1 e1 e2 len, ?_⟩
  have := Int.ofNat_le.2 (build_few E.n E.X E.Y (DynLIS.CubeBlock.K8.cutS E.X E.Y lo) (DynLIS.CubeBlock.K8.cutS E.X E.Y hi) (mapL Prod.snd (P.getD a [])).val)
  push_cast at this
  omega

theorem Whole8.log (R : Room σ B (4 * m)) (h : Whole8 B m E P) : CellSum.empty.Safe σ (E.n + 1) ∧ Nums.cellSum B (4 * m) (domOps.empty (E.n + 1)).val := by
  have l := R.lin; have f := far_top σ; have n1 := h.num
  exact ⟨empty_safe (by push_cast; omega), Nums.cellSum_mono (A := 0) le_rfl (by positivity) (Nums.empty_cells (Nums.wide_of (by push_cast; omega)))⟩

theorem stages_safe (R : Room σ B (4 * m)) (h : Whole8 B m E P) {c a : ℕ} {lo : DynLIS.CubeBlock.K8.Cut} (hl : Nums.cut B lo) (h1 : ((a + c : ℕ) : ℤ) ≤ Far σ) (h2 : (((a + c) * T : ℕ) : ℤ) ≤ Far σ) : Own.K8.stagesS σ E T P c a lo := by
  refine ⟨fun E' T' P' c a lo => E' = E ∧ T' = T ∧ P' = P ∧ Nums.cut B lo ∧ ((a + c : ℕ) : ℤ) ≤ Far σ ∧ (((a + c) * T : ℕ) : ℤ) ≤ Far σ, ⟨rfl, rfl, rfl, hl, h1, h2⟩, ?_⟩
  rintro _ T P c a lo ⟨rfl, rfl, rfl, hl, h1, h2⟩
  have l := R.lin; have f := far_top σ; have n1 := h.num
  have hh := h.cut T (a + 1)
  have up : ∀ x : ℕ, c = x + 1 → ((a + 1 : ℕ) : ℤ) ≤ Far σ ∧ (((a + 1) * T : ℕ) : ℤ) ≤ Far σ := by
    rintro x rfl
    exact ⟨le_trans (by push_cast; omega) h1, le_trans (Int.ofNat_le.2 (Nat.mul_le_mul_right T (by omega))) h2⟩
  have fine : ∀ x : ℕ, c = x + 1 → σ.fits ((a + 1 : ℕ) : ℤ) = true := fun x e => fit_nat (by have := (up x e).1; omega)
  obtain ⟨s1, s2, s3⟩ := h.strip R hl hh a
  obtain ⟨g1, g2⟩ := h.log R
  obtain ⟨p1, p2, p3, p4⟩ := parts_safe R h.env hl hh s2 g2
  refine ⟨fine, fun x e => layer_safe (by have := (up x e).2; omega), fun _ _ => mapL_safe σ fun _ _ => trivial, fun _ _ _ _ _ => p1, ?_, ?_, fun _ _ => fit_nat (by push_cast; omega), fun _ _ => g1, fun _ _ => p1, ?_, ?_, ?_, ?_, ?_, fine⟩
  · rintro _ _ _ rfl _ _ _; exact p2
  · rintro _ _ _ rfl _ rfl; exact s1
  · rintro _ _ _ rfl; exact p2
  · rintro _ _ _ rfl; exact p3
  · rintro _ _ _ rfl _ rfl _ rfl; exact p4
  · rintro _ _ _ rfl _ rfl _ rfl _ rfl; exact sel_build R (parts_see R h.env hl hh s2 g2) _ h.x h.y h.room h.env.2.2.2.1 s3
  · rintro x rfl _ rfl
    exact ⟨rfl, rfl, rfl, hh, by rw [show a + 1 + x = a + (x + 1) by omega]; exact h1, by rw [show a + 1 + x = a + (x + 1) by omega]; exact h2⟩

/-- **All legs, new.** -/
theorem legs_build (R : Room σ B (4 * m)) {X Y : ℤ} (cut : ℤ → Run ℤ) {src Z : List WaveLIS.Point} (hn : (n : ℤ) ≤ C) (hX : |X| ≤ C) (hY : |Y| ≤ C) (hp : ∀ p ∈ src ++ Z, Nums.pt C p) (hs : src.length ≤ m) (hZ : Z.length ≤ m)
    (h1 : 4 * C + 2 * m + 8 ≤ B) (h2 : ((3 * m * (n + 2) : ℕ) : ℤ) ≤ B) (hT : (T : ℤ) ≤ B) : Own.K8.buildS σ n T X Y cut src Z := by
  have l := R.lin; have f := far_top σ
  have hs' : (src.length : ℤ) ≤ m := by exact_mod_cast hs
  have hZ' : (Z.length : ℤ) ≤ m := by exact_mod_cast hZ
  have C0 := (abs_nonneg X).trans hX
  have xs := le_abs_self X
  have ys := le_abs_self Y
  have CB : C ≤ B := by omega
  have p1 : ∀ p ∈ src, Nums.pt C p := fun p h => hp p (List.mem_append_left _ h)
  have p2 : ∀ p ∈ Z, Nums.pt C p := fun p h => hp p (List.mem_append_right _ h)
  have few : ((1 + 2 * Z.length : ℕ) : ℤ) * (n + 2) ≤ B := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [Nat.le_zero.1 hZ]; push_cast; omega
    · refine le_trans ?_ h2; exact_mod_cast Nat.mul_le_mul_right (n + 2) (by omega)
  have pc : Pieces B C n Z := ⟨hn, p2, by omega, few⟩
  have held := DynLIS.CubeBlock.K8.build_held (B := B) T cut hn hX hY hp hs hZ h1 h2
  have snap := DynLIS.CubeBlock.K4.build_nums (B := B) hn hp (by omega) (le_trans (by exact_mod_cast Nat.mul_le_mul_right (n + 2) (by omega)) h2)
  have w : Whole8 B m ⟨n, X, Y, src, (DynLIS.CubeBlock.K4.build n src Z).val⟩ (DynLIS.CubeBlock.K8.piecesS real n T Z).val.2 :=
    ⟨⟨by omega, by omega, by omega, fun p h => Nums.pt_mono CB (p1 p h), snap⟩, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by omega, fun a =>
      ⟨(DynLIS.CubeBlock.K8.pieces_part n T Z a).1.trans hZ, fun r hr => Nums.pt_mono CB (p2 _ ((DynLIS.CubeBlock.K8.pieces_part n T Z a).2 r hr))⟩⟩
  have hlo : Nums.cut B (toArrayL (DynLIS.CubeBlock.K8.cornersS src 0 []).val).val := by
    rw [val_toArrayL]
    exact ⟨by rw [List.size_toArray, DynLIS.CubeBlock.K8.cornersS_length]; push_cast; simp only [List.length_nil]; omega, fun v hv =>
      DynLIS.CubeBlock.K8.corners_nums (C := C) (by omega) (by omega) src 0 [] (by simpa using C0) p1 (fun p h => by simp at h) v (by simpa using hv)⟩
  have hh := w.cut T 1
  obtain ⟨g1, g2⟩ := w.log R
  obtain ⟨t1, t2⟩ := pieces_top R pc T
  have T2 : ((1 * T : ℕ) : ℤ) ≤ Top σ := by rw [one_mul]; omega
  refine ⟨corners_safe R CB p1 (by simpa using C0), pieces_safe R pc T, snap_build R (m := m) (s := m) C0 hn p1 p2 hs hZ (by omega) (le_trans (le_of_eq (by push_cast; ring)) h2), fit_nat (by push_cast; omega), g1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fit_nat (by push_cast; omega), g1⟩
  · rintro _ rfl; exact live_safe (by omega) (by positivity) g2 (by omega)
  · rintro _ rfl; exact layer_safe T2
  · rintro _ rfl; exact mapL_safe σ fun _ _ => trivial
  · rintro _ rfl _ rfl _ _ _ a ha; exact cut_safe R X w.env.2.2.1 hlo (R.half.1 ha)
  · rintro _ rfl _ rfl _ _ _ a ha; exact cut_safe R X w.env.2.2.1 hh (R.half.1 ha)
  · rintro _ rfl _ rfl _ rfl _ rfl _ rfl; exact (w.strip R hlo hh 0).1
  · rintro q hq _ rfl _ rfl _ hi
    have a1 : (q.1 : ℤ) ≤ (B + 1) ^ 2 := by rw [hq]; exact t1
    have a2 : ((q.1 * T : ℕ) : ℤ) ≤ (B + 1) ^ 2 := by rw [hq]; exact t2
    have a3 : Whole8 B m ⟨n, X, Y, src, (DynLIS.CubeBlock.K4.build n src Z).val⟩ q.2 := by rw [hq]; exact w
    rw [hi]
    refine stages_safe R a3 (a3.cut T 1) (by push_cast; omega) ?_
    rw [Nat.add_mul]; push_cast at a2 ⊢; omega

end RangeLIS.Machine.BlocksSafe
