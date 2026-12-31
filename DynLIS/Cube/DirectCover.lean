module

public import DynLIS.Cube.DirectOdds

/-!
# Short and sampled terms for one block

A window's tag identifies its frozen rank choices. The history bound is
local to the position block. All old and current score calls use the actual
physical endpoints. There is no assumption on equality of adjacent keys.
-/

@[expose] public section

set_option autoImplicit false

namespace DirectLIS

open DynLIS WaveLIS

/-- Among positive scales of the form T times a power of two choose the
greatest one whose 52-fold multiple is strictly below H. -/
theorem dyadic {T H : ℕ} (ht : 0 < T) (long : 52*T < H) :
    ∃ k : ℕ, 52 * (T * 2^k) < H ∧ H ≤ 104 * (T * 2^k) := by
  let a := 52*T
  let b := (H-1)/a
  have ha : 0 < a := by unfold a; omega
  have hb : 0 < b := Nat.div_pos (by unfold a; omega) ha
  let k := Nat.log 2 b
  have first : 2^k * a ≤ H-1 :=
    (Nat.le_div_iff_mul_le ha).mp (Nat.pow_log_le_self _ hb.ne')
  have last : H-1 < 2^(k+1) * a :=
    (Nat.div_lt_iff_lt_mul ha).mp (Nat.lt_pow_succ_log_self (by decide : 1 < 2) b)
  refine ⟨k, ?_, ?_⟩
  · rw [show 52 * (T * 2^k) = 2^k * a by unfold a; ring]
    omega
  · rw [show 104 * (T * 2^k) = 2^(k+1) * a by unfold a; ring]
    omega

/-- The first power of two at least 800 times the scale. -/
def alphabet (ℓ : ℕ) : ℕ := 2 ^ Nat.clog 2 (800 * ℓ)

theorem alphabet_bound {ℓ : ℕ} (h : 0 < ℓ) :
    800 * ℓ ≤ alphabet ℓ ∧ alphabet ℓ < 1600 * ℓ := by
  have l := Nat.le_pow_clog (by decide : 1 < 2) (800*ℓ)
  have r := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) (by omega : 1 < 800*ℓ)
  refine ⟨l,?_⟩
  unfold alphabet
  cases eq : Nat.clog 2 (800*ℓ) with
  | zero => simp; omega
  | succ k =>
    rw [eq, Nat.pred_succ] at r
    rw [pow_succ]
    omega

structure Window (κ : Type) where
  a : ℤ
  b : ℤ
  scale : ℕ
  tag : κ
  deriving DecidableEq

structure Block (κ : Type) where
  l : ℤ
  r : ℤ
  old : Grid
  windows : Finset (Window κ)
  deriving DecidableEq

variable {κ : Type}

namespace Block

variable (B : Block κ)

def H (X : Grid) (i j : ℤ) : ℕ := height X (B.l,i) (B.r,j)

/-- An unweighted leg sum. This score uses neither the sampled rank nor
the old point set once the pivot vertex has been specified. -/
def viaPoint (X : Grid) (i j : ℤ) (z : Point) : ℤ :=
  route X (B.l,i) (B.r,j) z

def anchors (w : Window κ) (c k : ℕ) : Finset Point :=
  kept B.old (B.l,w.a) (B.r,w.b) w.scale c k

def visible (i j : ℤ) (Z : Finset Point) : Finset Point :=
  Z.filter (fun z => (B.l,i) ≤ z ∧ z ≤ (B.r,j))

def offered {R : ℕ} (T c : ℕ) (X : Grid) (ω : Tape κ R) (i j : ℤ) : Finset ℤ :=
  B.windows.biUnion (fun w => if w.a ≤ i ∧ j ≤ w.b then
    (if w.scale = T then {(B.H X i j : ℤ)} else ∅) ∪
    Finset.univ.biUnion (fun r : Fin R =>
      (B.visible i j (B.anchors w c (ω w.tag r))).image (B.viaPoint X i j))
    else ∅)

def Attains {R : ℕ} (T c : ℕ) (X : Grid) (ω : Tape κ R) (i j : ℤ) : Prop :=
  (B.H X i j : ℤ) ∈ B.offered T c X ω i j

/-- These are deterministic requirements on the state before any rank
draws are read. They mention only the old window cover, its population
of ranks, and the number of point differences in the block. -/
structure Valid (P : κ → ℕ) (T : ℕ) (X : Grid) (S : Finset ℤ) : Prop where
  sorted : Sorted B.old
  order : B.l ≤ B.r
  age : ∀ i j, edits B.old X (B.l,i) (B.r,j) ≤ T ∧ edits X B.old (B.l,i) (B.r,j) ≤ T
  ranges : ∀ w ∈ B.windows, T ≤ w.scale ∧
    B.H B.old w.a w.b ≤ P w.tag ∧ P w.tag ≤ 1600 * w.scale
  cover : ∀ i ∈ S, ∀ j ∈ S, i ≤ j → ∀ k : ℕ, T * 2^k ≤ max T (B.r - B.l).toNat →
    B.H B.old i j < 400 * (T * 2^k) →
    ∃ w ∈ B.windows, w.a ≤ i ∧ j ≤ w.b ∧ w.scale = T * 2^k

variable {B} {P : κ → ℕ} {S : Finset ℤ} {T c R : ℕ} {X : Grid}
  {ω : Tape κ R} {i j : ℤ} {w : Window κ}

theorem short_attains (hw : w ∈ B.windows) (l : w.a ≤ i) (r : j ≤ w.b) (t : w.scale = T)
    (X : Grid) (c : ℕ) (ω : Tape κ R) : B.Attains T c X ω i j := by
  refine Finset.mem_biUnion.mpr ⟨w, hw, ?_⟩
  rw [ite_eq_left (And.intro l r), ite_eq_left t]
  exact Finset.mem_union_left _ (Finset.mem_singleton_self _)

def successful (B : Block κ) (P : κ → ℕ) (c : ℕ) (X : Grid) (i j : ℤ) (w : Window κ) :
    Finset ℕ :=
  hits B.old X (B.l,w.a) (B.r,w.b) (B.l,i) (B.r,j) w.scale c (P w.tag)

theorem hit_attains (hw : w ∈ B.windows) (l : w.a ≤ i) (r : j ≤ w.b)
    {s : Fin R} (hit : ω w.tag s ∈ B.successful P c X i j w) (T : ℕ) :
    B.Attains T c X ω i j := by
  obtain ⟨_, z, hz, a, b, eq⟩ := mem_hits.mp hit
  refine Finset.mem_biUnion.mpr ⟨w, hw, ?_⟩
  rw [ite_eq_left (And.intro l r)]
  apply Finset.mem_union_right
  refine Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _, ?_⟩
  refine Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hz,a,b⟩, ?_⟩
  rw [H, cast_height]
  exact eq

theorem selected (hX : Sorted X) (v : B.Valid P T X S) (ht : 0 < T)
    (hc : 1 ≤ c) (im : i ∈ S) (jm : j ∈ S) (ij : i ≤ j) :
    (∀ ω : Tape κ R, B.Attains T c X ω i j) ∨
    ∃ w ∈ B.windows, w.a ≤ i ∧ j ≤ w.b ∧ P w.tag ≤ 32 * (B.successful P c X i j w).card := by
  have clos : B.H B.old i j ≤ B.H X i j + T :=
    (height_stable v.sorted hX (B.l,i) (B.r,j)).trans
      (Nat.add_le_add_left (v.age i j).1 _)
  rcases le_or_gt (B.H X i j) (52*T) with sh | lg
  · obtain ⟨w, hw, a, b, e⟩ := v.cover i im j jm ij 0 (by simp) (by simp; omega)
    exact Or.inl (short_attains hw a b (by simpa using e) X c)
  obtain ⟨k, lower, upper⟩ := dyadic ht lg
  have slots : B.H X i j ≤ (B.r - B.l).toNat := slice_slots hX (B.l,i) (B.r,j)
  obtain ⟨w, hw, a, b, e⟩ := v.cover i im j jm ij k
    (by omega) (by have := Nat.le_mul_of_pos_right T (by positivity : 0 < 2^k); omega)
  obtain ⟨t, h, span⟩ := v.ranges w hw
  refine Or.inr ⟨w,hw,a,b,?_⟩
  exact hit_fraction v.sorted hX (show (B.l,w.a) ≤ (B.l,i) from ⟨le_rfl,a⟩)
    (show (B.r,j) ≤ (B.r,w.b) from ⟨le_rfl,b⟩) h span (by rw [e]; exact lower)
    ((v.age w.a w.b).2.trans t) hc

/-- An upper bound for missing one exact pair, including all short cases. -/
theorem pair_risk {Ω : Finset (Tape κ R)} (law : Sampling P Ω) (hX : Sorted X) (v : B.Valid P T X S)
    (ht : 0 < T) (hc : 1 ≤ c) (im : i ∈ S) (jm : j ∈ S) (ij : i ≤ j) :
    (event Ω (fun ω => ¬ B.Attains T c X ω i j)).card * 32 ^ R ≤
      Ω.card * 31 ^ R := by
  rcases selected (R := R) hX v ht hc im jm ij with sure | ⟨w,hw,a,b,h⟩
  · have empty : event Ω (fun ω => ¬ B.Attains T c X ω i j) = ∅ := by
      exact Finset.eq_empty_iff_forall_notMem.mpr (fun ω he => (mem_event.mp he).2 (sure ω))
    simp [empty]
  · have bd := law w.tag (B.successful P c X i j w)
      (Finset.filter_subset _ _) h
    apply le_trans _ bd
    apply Nat.mul_le_mul_right
    exact dominated _ (fun ω _ no s hs => no (hit_attains hw a b hs T))

end Block

end DirectLIS
