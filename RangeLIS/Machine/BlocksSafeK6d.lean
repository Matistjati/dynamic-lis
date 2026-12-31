import RangeLIS.Machine.BlocksSafeK6c
import RangeLIS.Machine.HandBounds

/-!
# The numbers of an operation fit: the kernels of a strip, one node

`Side σ B N V`: the bounds for the tables at a node. `Idx m I`: `I` is a product index that was made from two lists of length at most `m`. For any two tables `C`, `U` with `Reads`:

* `sideB_safe`, `sideB_idx`: the build of the index of one side is safe, and gives such an index.
* `nodeE_reads`: the new entry at a node is safe, and at most `Far σ`.

The product index asks that a square fits (`Hand.PBuildOk`, `PQueryOk`); this is where words have to be twice as long as `Far σ`. Nothing is asked about the number of steps.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.BlocksSafe

open DynLIS.CubeBlock DynLIS.CubeOuter RangeLIS RangeLIS.Steps Hand
open C.DynLIS.CubeBlock

variable {σ : Setting} {A B E N V : ℤ}

/-! ### A square that fits -/

def Eighth (σ : Setting) : ℕ := 2 ^ (σ.L / 2) / 8

theorem eighth (σ : Setting) : (Eighth σ : ℤ) * 8 = Far σ := by
  have h : 2 ^ (σ.L / 2) = 2 ^ (σ.L / 2 - 3) * 8 := by rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add]; congr 1; have := σ.pos; omega
  have : Eighth σ * 8 = 2 ^ (σ.L / 2) := by unfold Eighth; omega
  unfold Far
  exact_mod_cast this

theorem far_big (σ : Setting) : 2 ^ 500 ≤ Far σ := pow_le_pow_right₀ (by norm_num) (by have := σ.pos; omega)

theorem far_sq (σ : Setting) : Far σ * Far σ ≤ 2 * Top σ := by
  have := σ.pos
  unfold Far Top
  rw [← pow_add, ← pow_succ']
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem square_small (σ : Setting) : Small σ ((Eighth σ + 2) ^ 2) := by
  refine Tiny.small ?_
  have e := eighth σ
  have b := far_big σ
  have s := far_sq σ
  have big : (2 : ℤ) ^ 10 ≤ 2 ^ 500 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have x2 : (2 : ℤ) ≤ Eighth σ := by omega
  have h1 : ((Eighth σ : ℤ) + 2) ^ 2 ≤ 4 * ((Eighth σ : ℤ) * Eighth σ) :=
    (pow_le_pow_left₀ (by omega) (show (Eighth σ : ℤ) + 2 ≤ 2 * Eighth σ by omega) 2).trans (le_of_eq (by ring))
  have h2 : Far σ * Far σ = 64 * ((Eighth σ : ℤ) * Eighth σ) := by rw [← e]; ring
  have h : ((Eighth σ : ℤ) + 2) ^ 2 ≤ Top σ := by have := mul_nonneg (show (0 : ℤ) ≤ Eighth σ by omega) (show (0 : ℤ) ≤ Eighth σ by omega); omega
  unfold Top at h
  show _ ≤ 2 ^ (σ.L - 1)
  exact_mod_cast h

def Idx (m : ℕ) (I : _root_.RangeLIS.KP.PIdx) : Prop := ∃ Ls Ds : List ℕ, I = (_root_.RangeLIS.KP.pBuild Ls Ds).1 ∧ Ls.length ≤ m ∧ Ds.length ≤ m

theorem pQuery_near {m : ℕ} {I : _root_.RangeLIS.KP.PIdx} (h : Idx m I) (a b : ℕ) : |(_root_.RangeLIS.KP.pQuery I a b).1| ≤ m := by
  obtain ⟨Ls, Ds, rfl, h1, h2⟩ := h
  obtain ⟨-, e2, e3⟩ := pBuild_sizes Ls Ds
  have q := mtQuery_room (_root_.RangeLIS.KP.pBuild Ls Ds).1.tree ((a + 1) * ((_root_.RangeLIS.KP.pBuild Ls Ds).1.q + 1) - 1) 0
  have s := bsearch_le (fun j => decide (b < (_root_.RangeLIS.KP.pBuild Ls Ds).1.dv.getD j 0)) 0 (_root_.RangeLIS.KP.pBuild Ls Ds).1.dv.size
  simp only [_root_.RangeLIS.KP.pQuery]
  rw [abs_le]; omega

/-! ### The index of one side -/

/-- The bounds for the tables at a node. -/
structure Side (σ : Setting) (B N V : ℤ) (n : ℕ) : Prop where
  one : 1 ≤ B
  size : (n : ℤ) ≤ B
  wide : Nums.Wide B n
  near : B ≤ N
  far1 : 2 ^ 10 * (B + 1) ^ 2 ≤ Far σ
  far2 : 16 * N ≤ Far σ
  far3 : 16 * V ≤ Far σ

variable {C U : ℤ → ℤ → Run ℤ} {ok : ℤ → ℤ → Run Bool} {DC DU DK : ℤ → ℤ → Prop} {n : ℕ}

/-- The rows of the steps. -/
theorem steps_near (C : ℤ → ℤ → Run ℤ) {b K top : ℤ} (hK : |K| + 2 ≤ N) (ht : |top| + 2 ≤ N) (m : ℕ) (x : ℤ) : ∀ r ∈ (DynLIS.CubeBlock.K6.climb (C b) top m x (K + 1)).val, |r| + 1 ≤ N := by
  intro r hr
  have k' := abs_le.1 (show |K| ≤ N - 2 by omega)
  have t' := abs_le.1 (show |top| ≤ N - 2 by omega)
  have := (climb6_near (C b) top (min (K + 1) (top + 1)) (by omega) m x (K + 1) (by omega)).1 r hr
  have : |r| ≤ N - 1 := abs_le.2 (by omega)
  omega

theorem steps_few (hC : Reads N V C DC) {b K top : ℤ} (hK : |K| + 2 ≤ N) (ht : |top| + 2 ≤ N) (hb : |b| ≤ N) :
    (((C b top).val - (C b K).val).toNat : ℤ) ≤ 2 * V ∧ (C b K).val + (((C b top).val - (C b K).val).toNat : ℤ) ≤ 2 * V ∧ -(2 * V) ≤ (C b K).val := by
  have a := abs_le.1 (hC.near b top hb (by omega))
  have c := abs_le.1 (hC.near b K hb (by omega))
  omega

theorem sideB_idx (S : Side σ B N V n) (hC : Reads N V C DC) {K top a b c d : ℤ} (hK : |K| + 2 ≤ N) (ht : |top| + 2 ≤ N) (hb : |b| ≤ N) : Idx (Eighth σ) (DynLIS.CubeBlock.K6.sideB domOps n C U ok K top a b c d).val := by
  have few := steps_few hC hK ht hb
  have e := eighth σ
  have v := S.far3
  simp only [DynLIS.CubeBlock.K6.sideB, val_bind, val_ofPair]
  refine ⟨_, _, rfl, ?_, ?_⟩
  · rw [val_mapL, List.length_map, val_traverseL, List.length_map, (climb6_near (C b) top (min (K + 1) (top + 1)) (by omega) _ _ (K + 1) (by omega)).2]; omega
  · have l : ∀ rs i w, (DynLIS.CubeBlock.K6.beatCols domOps U ok K c d rs i w).val.length = rs.length := by
      intro rs
      induction rs with
      | nil => intro i w; simp [DynLIS.CubeBlock.K6.beatCols]
      | cons r rs ih => intro i w; simp only [DynLIS.CubeBlock.K6.beatCols, val_bind, val_pure, List.length_cons, ih]
    rw [val_mapL, List.length_map, l, (climb6_near (C b) top (min (K + 1) (top + 1)) (by omega) _ _ (K + 1) (by omega)).2]; omega

theorem sideB_safe (S : Side σ B N V n) (hC : Reads N V C DC) (hU : Reads N V U DU) (hD : ∀ k t, |k| ≤ N → |t| ≤ N → DK k t) {K top a b c d : ℤ} (hK : |K| + 2 ≤ N) (ht : |top| + 2 ≤ N) (ha : |a| ≤ N)
    (hb : |b| + 1 ≤ N) (hc : |c| ≤ N) (hd : |d| + 1 ≤ N) : Own.K6.sideB σ n C U ok K top a b c d DC DU DK := by
  have b1 : |b| ≤ N := by omega
  have few := steps_few hC hK ht b1
  have e := eighth σ
  have l := far_top σ
  have hB := S.one; have f1 := S.far1; have f2 := S.far2; have f3 := S.far3; have nB := S.size; have near := S.near
  have B1 : B + 1 ≤ (B + 1) ^ 2 := by nlinarith
  have k' := abs_le.1 (show |K| ≤ N - 2 by omega)
  have vk := abs_le.1 (hC.near b K b1 (by omega))
  have vt := abs_le.1 (hC.near b top b1 (by omega))
  have big : (B + 1) ^ 2 * (2 * V) + V ≤ Top σ := by
    have h1 : (B + 1) ^ 2 * (2 * V) ≤ (B + 1) ^ 2 * Far σ := mul_le_mul_of_nonneg_left (by omega) (by positivity)
    have h2 : 2 ^ 10 * (B + 1) ^ 2 * Far σ ≤ Far σ * Far σ := mul_le_mul_of_nonneg_right f1 (by omega)
    have h3 := far_sq σ
    have h4 : 2 ^ 10 * (B + 1) ^ 2 * Far σ = 2 ^ 10 * ((B + 1) ^ 2 * Far σ) := by ring
    omega
  have rows := fun m x => steps_near C (b := b) hK ht m x
  have len := fun m x => (climb6_near (C b) top (min (K + 1) (top + 1)) (by omega) m x (K + 1) (by omega)).2
  have low : ∀ x ∈ (traverseL (DynLIS.CubeBlock.K6.firstRow C a b) (DynLIS.CubeBlock.K6.climb (C b) top ((C b top).val - (C b K).val).toNat (C b K).val (K + 1)).val).val, |x| ≤ N := by
    intro x hx
    rw [val_traverseL] at hx
    obtain ⟨r, -, rfl⟩ := List.mem_map.1 hx
    exact firstRow_near C ha b1 r
  have cols := (beat_near U ok K hc hd (DynLIS.CubeBlock.K6.climb (C b) top ((C b top).val - (C b K).val).toNat (C b K).val (K + 1)).val 0 (domOps.empty n).val)
  refine ⟨hC.ok _ _ b1 (by omega), hC.ok _ _ b1 (by omega), ?_, by fits, ?_, ?_, empty_safe (by omega), ?_, ?_, ?_, ?_⟩
  · rintro _ rfl _ rfl; fits
  · rintro _ rfl _ rfl
    exact climb6_safe (fun x hx => hC.ok _ _ b1 hx) (by omega) (W := 2 * V) (by omega) ht (abs_le.2 (by omega)) few.2.2 few.2.1
  · rintro _ rfl _ rfl _ rfl
    exact traverseL_safe σ fun r hr => firstRow_safe hC (by omega) ha hb (rows _ _ r hr)
  · rintro _ rfl _ rfl _ rfl _ rfl
    exact beat_safe hU hD (by omega) (by omega) (by omega) (W := 2 * V) big (by omega) (by omega) hc (by omega) (fun r hr => by have := rows _ _ r hr; omega) le_rfl (by rw [len]; omega) (Nums.empty_cells S.wide)
  · rintro _ rfl _ rfl _ rfl _ rfl
    exact mapL_safe σ fun x hx => by have := abs_le.1 (low x hx); fits
  · rintro _ rfl _ rfl _ rfl _ rfl _ rfl
    exact mapL_safe σ fun x hx => by have := abs_le.1 (cols.1 x hx); fits
  · rintro _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl
    refine pBuildOk_of (X := Eighth σ) (square_small σ) ?_ ?_ ?_
    · rw [val_mapL, List.length_map, val_traverseL, List.length_map, len]; omega
    · rw [val_mapL, List.length_map, cols.2, len]; omega
    · intro v hv
      rw [val_mapL, val_mapL] at hv
      rcases List.mem_append.1 hv with hv | hv
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv
        have := abs_le.1 (low x hx); omega
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv
        have := abs_le.1 (cols.1 x hx); omega

/-! ### An entry at a node -/

theorem sideQ_safe (S : Side σ B N V n) (hC : Reads N V C DC) (hU : Reads N V U DU) {K s t : ℤ} (hK : |K| ≤ N) (hs : |s| ≤ N) (ht : |t| ≤ N) {I : _root_.RangeLIS.KP.PIdx} (hI : Idx (Eighth σ) I) :
    K6.sideQ.Safe σ n C U K I s t DC DU ∧ |(DynLIS.CubeBlock.K6.sideQ n C U K I s t).val| ≤ Far σ := by
  have e := eighth σ
  have l := far_top σ
  have hB := S.one; have f1 := S.far1; have f2 := S.far2; have f3 := S.far3; have nB := S.size; have near := S.near
  have s' := abs_le.1 hs
  have t' := abs_le.1 ht
  have v1 := abs_le.1 (hC.near s K hs hK)
  have v2 := abs_le.1 (hU.near K t hK ht)
  have q := abs_le.1 (pQuery_near hI (s + n).toNat (t + n).toNat)
  refine ⟨⟨hC.ok _ _ hs hK, hU.ok _ _ hK ht, by fits, by fits, ?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨Ls, Ds, rfl, h1, h2⟩ := hI
    exact pQueryOk_of (X := Eighth σ) ((square_small σ).mono (Nat.pow_le_pow_left (by omega) 2)) h1 h2 (by omega) (by omega)
  · rintro _ rfl _ rfl; fits
  · rintro _ rfl _ rfl _ rfl; rw [val_ofPair]; fits
  · simp only [DynLIS.CubeBlock.K6.sideQ, val_bind, val_pure, val_ofPair]
    rw [abs_le]; omega

variable {p q : ℤ → Run ℤ} {P Q : ℤ → Prop} {L R : Option CellSum}

theorem nodeE_reads (S : Side σ B N V n) (hL : Reads N V (DynLIS.CubeBlock.K6.kread domOps p q L) fun s t => Own.K6.kread σ p q L s t P Q) (hR : Reads N V (DynLIS.CubeBlock.K6.kread domOps p q R) fun s t => Own.K6.kread σ p q R s t P Q)
    (hC : Reads N V C DC) (hU : Reads N V U DU) {K : ℤ} (hK : |K| ≤ N) (a c : ℤ) {hi lo : _root_.RangeLIS.KP.PIdx} (h1 : Idx (Eighth σ) hi) (h2 : Idx (Eighth σ) lo) :
    Reads N (Far σ) (DynLIS.CubeBlock.K6.nodeE domOps n p q L R C U K a c hi lo) fun s t => Own.K6.nodeE σ n p q L R C U K a c hi lo s t P Q DC DU := by
  have f3 := S.far3
  have other : ∀ {s t : ℤ}, |s| ≤ N → |t| ≤ N → _ := fun {s t} hs ht => sideQ_safe S hU.flip hC.flip (K := -K) (s := -t) (t := -s) (by rwa [abs_neg]) (by rwa [abs_neg]) (by rwa [abs_neg]) h2
  refine ⟨fun s t hs ht => ⟨fun _ => hL.ok s t hs ht, fun _ _ => hR.ok s t hs ht, fun _ _ => (sideQ_safe S hC hU hK hs ht h1).1, fun _ _ => (other hs ht).1⟩, fun s t hs ht => ?_⟩
  have V0 : 0 ≤ V := (abs_nonneg _).trans (hL.near s t hs ht)
  simp only [DynLIS.CubeBlock.K6.nodeE, val_bind, val_ite]
  split_ifs
  · exact (hL.near s t hs ht).trans (by omega)
  · exact (hR.near s t hs ht).trans (by omega)
  · rw [val_pure]
    exact abs_max_le_max_abs_abs.trans (max_le (sideQ_safe S hC hU hK hs ht h1).2 (other hs ht).2)

end RangeLIS.Machine.BlocksSafe
