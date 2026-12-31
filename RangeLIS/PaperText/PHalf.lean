import RangeLIS.PaperText.PDefs
import RangeLIS.BelowHalf.SelTwo

/-!
# One sublist and its tree

`Half`: what `lem:pick` needs of one sublist, in the words of `lem:shared`: names `v`, sites (the pivots), arguments `u`, every site has every argument.

* `Half.rise`: "At any tree depth the sum of the rises of `g_N` is at most the root rise … at most `H`": the oscillations of all neighbouring differences have the sum `≤ H`.
* `halfT_does`: the build takes `1 + (number of pivots) + H` prices, and the tree answers every question for a name, an argument and an interval of pivots.
* `read_wins`: the first best site that the tree returns is a feasible pivot of the interval with the greatest sum.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below.Pick

open RangeLIS.Steps RangeLIS.BelowHalf.Ord RangeLIS.BelowHalf.Sel
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (Cheap)

variable {B : Frame} {F M : PMat} {lo : ℤ → ℤ} {u0 : ℤ} {H n κ : ℕ} {S : Src}

/-- One sublist. `F`: names against pivots; `M`: pivots against the common variable, in `u0 … B.x1`. -/
structure Half (B : Frame) (F M : PMat) (lo : ℤ → ℤ) (u0 : ℤ) (H : ℕ) : Prop where
  okF : ∀ i z, F.ok i z ↔ (B.n0 ≤ i ∧ i ≤ B.n1) ∧ (B.s0 ≤ z ∧ z ≤ B.s1) ∧ lo i ≤ z
  okM : ∀ z x, M.ok z x ↔ (B.s0 ≤ z ∧ z ≤ B.s1) ∧ u0 ≤ x ∧ x ≤ B.x1
  lo_mono : ∀ i k, B.n0 ≤ i → i ≤ k → k ≤ B.n1 → lo i ≤ lo k
  incF : F.Inc
  incM : M.Inc
  arg : u0 ≤ B.x1
  up : B.s0 ≤ B.s1 → M.val B.s0 u0 ≤ M.val B.s0 B.x1
  low : B.s0 ≤ B.s1 → 0 ≤ M.val B.s1 u0
  top : B.s0 ≤ B.s1 → M.val B.s1 B.x1 ≤ H

theorem Half.family (h : Half B F M lo u0 H) : Family B F M lo fun _ => u0 := ⟨h.okF, h.okM, h.lo_mono, fun _ _ _ _ _ => le_rfl, h.incF, h.incM⟩

/-- the rise of the difference of two neighbours over the whole domain of `u` -/
def rise (M : PMat) (u0 u1 z : ℤ) : ℤ := (M.val (z + 1) u1 - M.val z u1) - (M.val (z + 1) u0 - M.val z u0)

/-- "It telescopes over adjacent pivot differences." -/
theorem rise_sum (M : PMat) (u0 u1 a : ℤ) (k : ℕ) :
    ∑ z ∈ Finset.Ico a (a + k), rise M u0 u1 z = (M.val (a + k) u1 - M.val a u1) - (M.val (a + k) u0 - M.val a u0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : Finset.Ico a (a + (k + 1 : ℕ)) = insert (a + k) (Finset.Ico a (a + k)) := by
      ext z; simp only [Finset.mem_insert, Finset.mem_Ico]; push_cast; omega
    rw [e, Finset.sum_insert (by simp), ih]
    unfold rise
    push_cast
    rw [← add_assoc]
    ring

theorem Half.rise_nonneg (h : Half B F M lo u0 H) {z : ℤ} (h1 : B.s0 ≤ z) (h2 : z + 1 ≤ B.s1) : 0 ≤ rise M u0 B.x1 z := by
  have := (h.incM (show z ≤ z + 1 by omega) h.arg ((h.okM _ _).2 ⟨⟨h1, by omega⟩, h.arg, le_rfl⟩) ((h.okM _ _).2 ⟨⟨by omega, h2⟩, le_rfl, h.arg⟩)).2
  unfold rise; omega

/-- "The root rise is bounded by … at most `H`." -/
theorem Half.rise (h : Half B F M lo u0 H) (hs : B.s0 ≤ B.s1) :
    Osc M (fun z => (rise M u0 B.x1 z).toNat) ∧ ∑ z ∈ Finset.Ico B.s0 B.s1, (Pick.rise M u0 B.x1 z).toNat ≤ H := by
  constructor
  · intro z x y a1 a2 b1 b2
    obtain ⟨z1, x1, x2⟩ := (h.okM _ _).1 a1
    obtain ⟨z2, -, -⟩ := (h.okM _ _).1 a2
    obtain ⟨-, y1, y2⟩ := (h.okM _ _).1 b1
    have ok : ∀ w v, B.s0 ≤ w → w ≤ B.s1 → u0 ≤ v → v ≤ B.x1 → M.ok w v := fun w v c1 c2 c3 c4 => (h.okM _ _).2 ⟨⟨c1, c2⟩, c3, c4⟩
    have e1 := (h.incM (show z ≤ z + 1 by omega) x1 (ok _ _ z1.1 z1.2 x1 x2) (ok _ _ z2.1 z2.2 le_rfl h.arg)).2
    have e2 := (h.incM (show z ≤ z + 1 by omega) y2 (ok _ _ z1.1 z1.2 h.arg le_rfl) (ok _ _ z2.1 z2.2 y1 y2)).2
    beta_reduce
    unfold Pick.rise
    omega
  · have e : B.s1 = B.s0 + ((B.s1 - B.s0).toNat : ℤ) := by omega
    have s := rise_sum M u0 B.x1 B.s0 (B.s1 - B.s0).toNat
    rw [← e] at s
    have c : ((∑ z ∈ Finset.Ico B.s0 B.s1, (Pick.rise M u0 B.x1 z).toNat : ℕ) : ℤ) = ∑ z ∈ Finset.Ico B.s0 B.s1, Pick.rise M u0 B.x1 z := by
      push_cast
      refine Finset.sum_congr rfl fun z hz => ?_
      obtain ⟨a, b⟩ := Finset.mem_Ico.1 hz
      exact Int.toNat_of_nonneg (h.rise_nonneg a (by omega))
    have a1 := h.up hs; have a2 := h.low hs; have a3 := h.top hs
    omega

/-- What is known of the tree of a sublist: it is there if the sublist is not empty, and answers right. -/
def HalfOk (S : Src) (B : Frame) (F M : PMat) (U : ℕ) : Option Tree → Prop
  | none => B.s1 < B.s0
  | some T => Right S B T F M U

/-- **The build of one sublist**: "Thus a build costs `O~(1+k+H)`. It does not scan the coordinate domains." -/
theorem halfT_does {P : Price} (hP : SelGood P) (h : Half B F M lo u0 H) (R : S.Reads κ B F M lo fun _ => u0) (n1 : B.n1 - B.n0 ≤ n) (n2 : B.s1 - B.s0 ≤ n) (n3 : B.x1 - u0 ≤ n)
    {k : ℕ} (hk : B.s1 + 1 - B.s0 ≤ k) : HalfOk S B F M (P.unit n κ) (halfT S B).val ∧ (halfT S B).cost ≤ (P.unit n κ + 1) * (1 + k + H) := by
  simp only [halfT, val_ite, cost_ite, val_bind, cost_bind, val_pure, cost_pure]
  split_ifs with hs
  · obtain ⟨u1, u2, u3, u4⟩ := upto_does B.s1 _ (B.s0 + 1) rfl
    obtain ⟨o1, o2⟩ := h.rise hs
    have runs : Runs B F M (upto B.s1 (B.s0 + 1)).val := by
      refine ⟨u1, fun e he => by have := (u2 e).1 he; omega, fun p x c c' c'' => absurd ((u2 _).2 ?_) c, fun i p c c' c'' => absurd ((u2 _).2 ?_) c⟩
      · have := (h.okM _ _).1 c'; have := (h.okM _ _).1 c''; omega
      · have := (h.okF _ _).1 c'; have := (h.okF _ _).1 c''; omega
    obtain ⟨a, b⟩ := hP n κ B S F M lo (fun _ => u0) _ _ h.family ⟨n1, hs, n2, n3⟩ R runs o1
    refine ⟨b, ?_⟩
    rw [u3] at a
    generalize ∑ z ∈ Finset.Ico B.s0 B.s1, (Pick.rise M u0 B.x1 z).toNat = O at *
    have c1 : P.unit n κ * (1 + (B.s1 + 1 - (B.s0 + 1)).toNat + O) ≤ P.unit n κ * (1 + k + H) := Nat.mul_le_mul_left _ (by omega)
    rw [add_mul, one_mul]
    omega
  · exact ⟨not_le.1 hs, Nat.zero_le _⟩

/-- **The answer of a tree is a winner** among the pivots `a … b` that the name `i` and the argument `x` have; `none` if there is none. -/
theorem read_wins {U : ℕ} {T : Tree} (hT : Right S B T F M U) {i x : ℤ} (i1 : B.n0 ≤ i) (i2 : i ≤ B.n1) (hx : x ≤ B.x1) (a b : ℤ) :
    (match (T.read S B i x a b).val with
      | none => ∀ z, a ≤ z → z ≤ b → ¬ (F.ok i z ∧ M.ok z x)
      | some w => (a ≤ w.2.1 ∧ w.2.1 ≤ b) ∧ (F.ok i w.2.1 ∧ M.ok w.2.1 x) ∧ ∀ z, a ≤ z → z ≤ b → F.ok i z → M.ok z x → F.val i z + M.val z x ≤ F.val i w.2.1 + M.val w.2.1 x) ∧
      (T.read S B i x a b).cost ≤ U := by
  obtain ⟨⟨r1, r2⟩, -⟩ := hT i x a b i1 i2 hx
  refine ⟨?_, r2⟩
  rcases e : (T.read S B i x a b).val with _ | ⟨v, l, g⟩ <;> rw [e] at r1
  · exact fun z h1 h2 h => r1 z ⟨⟨trivial, h1, h2⟩, h⟩
  · obtain ⟨-, ⟨⟨⟨⟨-, h1⟩, h2⟩, h3⟩, -⟩, -⟩ := r1
    exact ⟨h1, h2, fun z c1 c2 c3 c4 => h3 z ⟨⟨trivial, c1, c2⟩, c3, c4⟩⟩

end RangeLIS.PaperText.Below.Pick
