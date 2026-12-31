module

public import RangeLIS.LowerWhole.Script

/-!
# Whole-array lower bound: one tile with the structure `D`

`detTile kb P D` for a good program `P` (`Prog.Good`) and a structure that is right up to `P.mod`:
* `detTile_out`: the outputs for a sequence of vectors are the bits of the products.
* `detTile_cost`: preprocessing and all vectors together cost at most the bound of the structure
  for `n·nA` assignments and `n·nR` reports, plus the charges of `Defs.lean`.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small RangeLIS.Lower.Final

/-- Feed the vectors one by one: outputs and total cost. -/
def TileAlg.runFrom (T : TileAlg) : T.State → List Vector → List (List Bool) × ℕ
  | _, [] => ([], 0)
  | s, v :: vs =>
    let r := T.step s v
    let t := T.runFrom r.1.2 vs
    (r.1.1 :: t.1, r.2 + t.2)

theorem wexec_append (D : WLStruct) : ∀ (o₁ o₂ : List WOp) (s : D.State),
    D.exec s (o₁ ++ o₂) =
      ((D.exec (D.exec s o₁).1 o₂).1, (D.exec s o₁).2.1 ++ (D.exec (D.exec s o₁).1 o₂).2.1,
        (D.exec s o₁).2.2 + (D.exec (D.exec s o₁).1 o₂).2.2)
  | [], _, _ => by simp [WLStruct.exec]
  | WOp.assign _ _ :: o₁, o₂, _ => by
    simp only [List.cons_append, WLStruct.exec, wexec_append D o₁ o₂, Nat.add_assoc]
  | WOp.report :: o₁, o₂, _ => by
    simp only [List.cons_append, WLStruct.exec, wexec_append D o₁ o₂, Nat.add_assoc]

/-- The state `s` represents the array `a`, for the answers up to `f`. -/
def Rep (D : WLStruct) (f : ℕ → ℕ) (s : D.State) (a : List ℤ) : Prop :=
  ∀ ops, WholeOps a.length ops → (D.exec s ops).2.1.map f = (lengths a ops).map f

theorem rep_exec {D : WLStruct} {f : ℕ → ℕ} {s : D.State} {a : List ℤ} (h : Rep D f s a)
    {ops : List WOp} (hv : WholeOps a.length ops) :
    Rep D f (D.exec s ops).1 (after a ops) := by
  intro ops' hv'
  rw [after_length] at hv'
  have h1 := h (ops ++ ops') (wholeOps_append.2 ⟨hv, hv'⟩)
  rw [wexec_append, lengths_append, List.map_append, List.map_append, h ops hv] at h1
  exact List.append_cancel_left h1

section Det

variable {P : Prog} {arr : Block → Vector → List ℤ} (hP : P.Good arr) (kb : ℕ) (D : WLStruct)
include hP

theorem detTile_out (b : Block) : ∀ (vs : List Vector) (v₀ : Vector) (s : D.State),
    Rep D P.mod s (arr b v₀) →
      ((detTile kb P D).runFrom (b, s) vs).1 = vs.map (fun v => b.answers v b.C.toNat)
  | [], _, _, _ => rfl
  | v :: vs, v₀, s, h => by
    have hv : WholeOps (arr b v₀).length (P.ops b v) := by rw [hP.len]; exact hP.ops_small b v
    have h' := rep_exec h hv
    rw [hP.final] at h'
    have ih := detTile_out b vs v _ h'
    simp only [TileAlg.runFrom, List.map_cons]
    refine congrArg₂ List.cons ?_ ih
    change P.read b ((D.exec s (P.ops b v)).2.1.map P.mod) = _
    rw [h _ hv, hP.bits]

omit hP in
theorem detTile_run_cost (b : Block) : ∀ (vs : List Vector) (s : D.State),
    ((detTile kb P D).runFrom (b, s) vs).2 =
      (D.exec s (P.all b vs)).2.2 + kb * ((P.all b vs).length + vs.length)
  | [], s => by simp [TileAlg.runFrom, Prog.all, WLStruct.exec]
  | v :: vs, s => by
    have ih := detTile_run_cost b vs (D.exec s (P.ops b v)).1
    have e : P.all b (v :: vs) = P.ops b v ++ P.all b vs := List.flatMap_cons
    rw [e, wexec_append, List.length_append, List.length_cons]
    change (D.exec s (P.ops b v)).2.2 + kb * ((P.ops b v).length + 1) +
      ((detTile kb P D).runFrom (b, (D.exec s (P.ops b v)).1) vs).2 = _
    rw [ih]
    ring

theorem all_small (b : Block) : ∀ vs : List Vector, WholeOps (P.init b).length (P.all b vs)
  | [] => by intro p y h; cases h
  | v :: vs => by
    have e : P.all b (v :: vs) = P.ops b v ++ P.all b vs := List.flatMap_cons
    rw [e, wholeOps_append]
    exact ⟨hP.ops_small b v, all_small b vs⟩

theorem all_nums (b : Block) (h1 : b.A = b.C) (h2 : b.C * b.C ≤ b.B) : ∀ vs : List Vector,
    nAssign (P.all b vs) ≤ vs.length * P.nA b.C.toNat b.B.toNat ∧
      nReport (P.all b vs) ≤ vs.length * P.nR b.C.toNat b.B.toNat
  | [] => by simp [Prog.all, nAssign, nReport]
  | v :: vs => by
    have ih := all_nums b h1 h2 vs
    have e : P.all b (v :: vs) = P.ops b v ++ P.all b vs := List.flatMap_cons
    have ha := hP.assigns b v h1 h2
    have hr := hP.reports b v h1 h2
    rw [e, nAssign_append, nReport_append, List.length_cons, Nat.succ_mul, Nat.succ_mul]
    omega

theorem detTile_correct (hD : D.CorrectUpTo P.mod) (b : Block) (vs : List Vector) :
    ((detTile kb P D).runFrom ((detTile kb P D).pre b).1 vs).1 =
      vs.map (fun v => b.answers v b.C.toNat) := by
  refine detTile_out hP kb D b vs Block.zeros _ ?_
  intro ops hops
  rw [← hP.init] at hops ⊢
  exact hD _ _ (hP.ne b) (hP.small b) hops

/-- The cost of one tile: preprocessing and all vectors. -/
theorem detTile_cost {cP KP : ℝ} {U Q : ℕ → ℝ} (hcost : D.CostW cP KP U Q) (b : Block)
    (h1 : b.A = b.C) (h2 : b.C * b.C ≤ b.B)
    (hU : 0 ≤ U (P.init b).length) (hQ : 0 ≤ Q (P.init b).length) (vs : List Vector) (n : ℕ)
    (hn : vs.length = n) :
    (((detTile kb P D).pre b).2 : ℝ) +
        (((detTile kb P D).runFrom ((detTile kb P D).pre b).1 vs).2 : ℝ) ≤
      KP * ((P.init b).length : ℝ) ^ cP + kb * (((P.init b).length : ℝ) + 1) ^ 2 +
        (n * P.nA b.C.toNat b.B.toNat * U (P.init b).length +
          n * P.nR b.C.toNat b.B.toNat * Q (P.init b).length) +
        kb * (n * ((P.nA b.C.toNat b.B.toNat : ℝ) + P.nR b.C.toNat b.B.toNat + 1)) := by
  have hc := hcost _ _ (hP.ne b) (hP.small b) (all_small hP b vs)
  obtain ⟨hA, hR⟩ := all_nums hP b h1 h2 vs
  have hl := length_eq_nums (P.all b vs)
  rw [hn] at hA hR
  have hA' : (nAssign (P.all b vs) : ℝ) ≤ n * P.nA b.C.toNat b.B.toNat := by exact_mod_cast hA
  have hR' : (nReport (P.all b vs) : ℝ) ≤ n * P.nR b.C.toNat b.B.toNat := by exact_mod_cast hR
  have e1 : ((detTile kb P D).pre b).2 =
      (D.build (P.init b)).2 + kb * ((P.init b).length + 1) ^ 2 := rfl
  have e2 : ((detTile kb P D).runFrom ((detTile kb P D).pre b).1 vs).2 =
      (D.exec (D.build (P.init b)).1 (P.all b vs)).2.2 + kb * ((P.all b vs).length + vs.length) :=
    detTile_run_cost kb D b vs _
  rw [e1, e2, hl, hn]
  push_cast
  have hkb : (0 : ℝ) ≤ kb := Nat.cast_nonneg _
  have t1 := mul_le_mul_of_nonneg_right hA' hU
  have t2 := mul_le_mul_of_nonneg_right hR' hQ
  have t3 := mul_le_mul_of_nonneg_left (add_le_add hA' hR') hkb
  nlinarith

end Det

end RangeLIS.Lower.Whole
