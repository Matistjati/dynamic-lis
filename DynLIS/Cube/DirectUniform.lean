module

public import DynLIS.Cube.DirectUniverse

/-!
# Uniform coverage under arbitrary reuse of historical copies

The trajectory contains every array before and after each assignment
and every intermediate deletion. One event covers every pair of such
arrays, all admissible position strips and all integer thresholds.
Its count is independent of the number and order of replays.
-/

@[expose] public section

set_option autoImplicit false

namespace DirectLIS.Fixed

open DynLIS WaveLIS Shared

variable {a b : Arr} {X Y : Grid} {T M c R n : ℕ} {l r : ℤ}
    {ω : Tape (Scale M) R} {Ω : Finset (Tape (Scale M) R)}

def Close (T M : ℕ) (X Y : Grid) (l r : ℤ) :=
  l ≤ r ∧ (r-l).toNat ≤ M ∧
  ∀ i j, edits Y X (l,i) (r,j) ≤ T ∧ edits X Y (l,i) (r,j) ≤ T

def Complete (T c : ℕ) (X Y : Grid) (l r : ℤ) (ω : Tape (Scale M) R) :=
  ∀ lo hi i j, lo ≤ i → i ≤ j → j ≤ hi →
    (block T M Y l r lo hi).Attains T c X ω i j

theorem finite_controls_all {lo hi : ℤ}
    (all : (block T M Y l r lo hi).All T c X ω (keyset X Y)) :
    Complete T c X Y l r ω := by
  intro u v i j ui ij jv
  exact lift_attainment ui jv (all _ (project_mem (universe_ne _ _) i) _
    (project_mem (universe_ne _ _) j) (project_order (universe_ne _ _) ij))

theorem complete_risk (law : Sampling (P T M) Ω) (hY : Sorted Y) (hX : Sorted X)
    (ht : 0 < T) (tm : T ≤ M) (hc : 1 ≤ c) (valid : Close T M X Y l r) :
    (event Ω (fun ω => ¬ Complete T c X Y l r ω)).card * 32 ^ R ≤
      (X.length + 2*Y.length + 4)^2 * (Ω.card * 31 ^ R) := by
  let S := keyset X Y
  let B := block T M Y l r (left S) (right S)
  have spans : S ⊆ Finset.Icc (left S) (right S) :=
    fun _ m => Finset.mem_Icc.mpr ⟨left_le m,le_right m⟩
  have good : B.Valid (P T M) T X S :=
    block_valid ht tm valid.1 valid.2.1 spans hY valid.2.2
  let pairs := S ×ˢ S
  let miss (z : ℤ × ℤ) (ω : Tape (Scale M) R) :=
    z.1 ≤ z.2 ∧ ¬ B.Attains T c X ω z.1 z.2
  have one (z : ℤ × ℤ) (m : z ∈ pairs) :
      (event Ω (miss z)).card * 32 ^ R ≤ Ω.card * 31 ^ R := by
    obtain ⟨i,j⟩ := Finset.mem_product.mp m
    by_cases h : z.1 ≤ z.2
    · exact (Nat.mul_le_mul_right _ (dominated Ω (fun _ _ bad => bad.2))).trans
        (Block.pair_risk law hX good ht hc i j h)
    · have e : event Ω (miss z) = ∅ := by
        ext ω
        simp [miss,h]
      simp [e]
  have sub (ω : Tape (Scale M) R) (_ : ω ∈ Ω) (bad : ¬ Complete T c X Y l r ω) :
      ∃ z ∈ pairs, miss z ω := by
    by_contra! h
    apply bad
    apply finite_controls_all (lo := left S) (hi := right S)
    intro i mi j mj ij
    exact not_not.mp (fun no => h (i,j) (Finset.mem_product.mpr ⟨mi,mj⟩) ⟨ij,no⟩)
  apply (union_bound Ω pairs miss sub one).trans
  apply Nat.mul_le_mul_right
  rw [Finset.card_product,← sq]
  exact Nat.pow_le_pow_left (universe_size X Y) _

def cuts (n : ℕ) : Finset ℤ := Finset.Icc (-1) n

def Supports (T c n : ℕ) (A : Finset Arr) (ω : Tape (Scale M) R) :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ l ∈ cuts n, ∀ r ∈ cuts n,
    Close T M (points a) (points b) l r →
      Complete T c (points a) (points b) l r ω

theorem size_points (a : Arr) : (points a).length ≤ a.length := by
  rw [← List.length_map (f := Prod.snd), point_values]
  exact List.length_filterMap_le _ _

theorem supports_risk (law : Sampling (P T M) Ω) (ht : 0 < T) (tm : T ≤ M)
    (hc : 1 ≤ c) (A : Finset Arr) (size : ∀ a ∈ A, a.length ≤ n) :
    (event Ω (fun ω => ¬ Supports T c n A ω)).card * 32 ^ R ≤
      (A.card^2 * (n+2)^2 * (3*n+4)^2) * (Ω.card * 31 ^ R) := by
  let jobs := (A ×ˢ A) ×ˢ (cuts n ×ˢ cuts n)
  let missed (z : (Arr × Arr) × (ℤ × ℤ)) (ω : Tape (Scale M) R) :=
    Close T M (points z.1.1) (points z.1.2) z.2.1 z.2.2 ∧
      ¬ Complete T c (points z.1.1) (points z.1.2) z.2.1 z.2.2 ω
  have one (z) (m : z ∈ jobs) :
      (event Ω (missed z)).card * 32 ^ R ≤ (3*n+4)^2 * (Ω.card * 31 ^ R) := by
    obtain ⟨ma,mb⟩ := Finset.mem_product.mp (Finset.mem_product.mp m).1
    let a := z.1.1
    let b := z.1.2
    by_cases v : Close T M (points a) (points b) z.2.1 z.2.2
    · have ba : (points a).length ≤ n := (size_points a).trans (size a ma)
      have bb : (points b).length ≤ n := (size_points b).trans (size b mb)
      have total : (points a).length + 2*(points b).length + 4 ≤ 3*n+4 := by omega
      exact (Nat.mul_le_mul_right _ (dominated Ω (fun _ _ bad => bad.2))).trans
        ((complete_risk law (point_sorted b 0) (point_sorted a 0) ht tm hc v).trans
          (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left total _)))
    · have e : event Ω (missed z) = ∅ := by
        ext ω
        exact iff_of_false (fun m => v (mem_event.mp m).2.1) (Finset.notMem_empty _)
      simp [e]
  have sub (ω : Tape (Scale M) R) (_ : ω ∈ Ω) (bad : ¬ Supports T c n A ω) :
      ∃ z ∈ jobs, missed z ω := by
    unfold Supports at bad
    push Not at bad
    obtain ⟨a,ma,b,mb,l,ml,r,mr,close,no⟩ := bad
    exact ⟨((a,b),(l,r)),Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨ma,mb⟩,
      Finset.mem_product.mpr ⟨ml,mr⟩⟩,close,no⟩
  have count : (cuts n).card = n+2 := by rw [cuts,Int.card_Icc]; omega
  apply (union_bound Ω jobs missed sub one).trans
  simp only [jobs,Finset.card_product,count,sq,Nat.mul_assoc]
  exact le_rfl

def history (adv : Adversary) (a : Arr) (h : List ℕ) : ℕ → Finset Arr
  | 0 => {a}
  | steps+1 =>
    let o := adv h
    let b := apply a o
    insert a (insert (clear a o.1) (history adv b (lis (vals b) :: h) steps))

theorem history_size (adv : Adversary) (a : Arr) (h : List ℕ) (s : ℕ) :
    let A := history adv a h s
    A.card ≤ 2*s+1 ∧ ∀ b ∈ A, b.length ≤ a.length := by
  induction s generalizing a h with
  | zero => simp [history]
  | succ s ih =>
    let o := adv h
    let b := apply a o
    obtain ⟨num,size⟩ := ih b (lis (vals b) :: h)
    have len : b.length = a.length := by simp [b,apply,assign]
    rw [len] at size
    refine ⟨?_,?_⟩
    · let A := history adv b (lis (vals b) :: h) s
      have inside := Finset.card_insert_le (clear a o.1) A
      have outside := Finset.card_insert_le a (insert (clear a o.1) A)
      change A.card ≤ 2*s+1 at num
      rw [history]
      exact outside.trans (by omega)
    · intro u m
      rw [history] at m
      rcases Finset.mem_insert.mp m with rfl | m
      · exact le_rfl
      rcases Finset.mem_insert.mp m with rfl | m
      · simp [clear]
      exact size u m

/-- All fresh old/current pairs and every integer key range are covered
at once. Even a choice of historical copies made after reading the tape
cannot leave the event provided it satisfies these deterministic bounds. -/
theorem historical (adv : Adversary) (a₀ : Arr) (ht : 0 < T) (tm : T ≤ M)
    (hc : 1 ≤ c) {s power : ℕ} (many : s ≤ (a₀.length + 3)^power)
    (exponent : ℕ) :
    let n := a₀.length + 3
    let R := repetitions n (2*power + 8 + exponent)
    let Ω := tapes (P T M) (2 ^ width T M) R
    let A := history adv a₀ [] s
    (event Ω (fun ω => ¬ Supports T c a₀.length A ω)).card * n ^ exponent ≤ Ω.card := by
  intro n R Ω A
  obtain ⟨num,size⟩ := history_size adv a₀ [] s
  have bd := supports_risk (tight_law T M R) ht tm hc A size
  have arrays : A.card ≤ n^(power+1) := by
    have pos : 0 < n^power := by unfold n; positivity
    have three : 3 ≤ n := by unfold n; omega
    rw [pow_succ]
    apply le_trans _ (Nat.mul_le_mul_left _ three)
    change A.card ≤ 2*s+1 at num
    change s ≤ n^power at many
    omega
  have strips : a₀.length+2 ≤ n := by unfold n; omega
  have keys : 3*a₀.length + 4 ≤ n^2 := by
    rw [sq]
    exact le_trans (show 3*a₀.length + 4 ≤ 3*n by unfold n; omega)
      (Nat.mul_le_mul_right _ (by unfold n; omega))
  have total : A.card^2 * (a₀.length+2)^2 * (3*a₀.length+4)^2 ≤ n^(2*power+8) := by
    apply (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left arrays 2)
      (Nat.pow_le_pow_left strips 2)) (Nat.pow_le_pow_left keys 2)).trans
    rw [← pow_mul,← pow_mul,← pow_add,← pow_add]
    exact le_of_eq (congrArg (n ^ ·) (by ring))
  rw [← Nat.mul_assoc] at bd
  exact scaled_bound n (2*power+8) exponent _ _ _ total bd

end DirectLIS.Fixed
