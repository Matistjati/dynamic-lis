import RangeLIS.Curve.GTerm
import RangeLIS.Curve.HNode

/-!
# One group: the read of one ordinary term (the last paragraph of H3)

**Paper:** `lem:peak`.

"Use one private optimizer for each request and part … at the one column `j`": `lowAtT_spec`, all questions to one ordinary term, by R3 on ordered boxes.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.One

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat Rising Top Wins)
open RangeLIS.BelowHalf.Store (Splits)
open RangeLIS.Curve.High (mx mx_mem le_mx First sumL sumL_add sumL_mul sumL_const sumL_le)
open DynLIS.CubeOuter (Price lg)

variable {σ τ α β : Type} {C : Call σ τ} {Name : ℤ → Prop} {f f' : Mat} {n d w m κ : ℕ}

/-- A question to an ordinary term, as an item. -/
def Call.part (C : Call σ τ) (q : Call.Part) : Item := ⟨(C.req q.i).i, C.corr q.i, q.s, q.t, q.j, q.j⟩

/-- A question lies in the half box `z`, and in the site interval of its request. -/
structure Call.FitsLow (C : Call σ τ) (z : Box) (q : Call.Part) : Prop where
  num : 0 ≤ q.i ∧ q.i < C.J.size
  exit_ : z.c₁ ≤ q.j ∧ q.j ≤ z.c₂
  own : (C.req q.i).x₀ ≤ q.s ∧ q.t ≤ (C.req q.i).x₁
  sites : z.r₁ ≤ q.s ∧ q.s ≤ q.t ∧ q.t ≤ z.r₂ ∧ q.t ≤ q.j

theorem part_ok (hC : C.Right Name f f' n) {z : Box} {q : Call.Part} (hq : C.FitsLow z q) (hz : q.t - q.s ≤ n) : (C.part q).Ok (half z) Name f f' n := by
  obtain ⟨h1, P, h2, h3, h4⟩ := hC q.i hq.num.1 hq.num.2
  have a := hq.sites
  have b := hq.exit_
  refine ⟨h1, ⟨⟨a.2.1, le_rfl⟩, fun p j h => ?_⟩, ⟨P, _, _, h2, h3, h4, hq.own.1, hq.own.2⟩, ?_⟩
  · have h1 := h.1.1
    have h2 := h.1.2
    have h3 := h.2.1
    have h4 := h.2.2
    simp only [Call.part] at h1 h2 h3 h4
    exact ⟨⟨by show z.r₁ ≤ p; omega, by show p < z.r₂ + 1; omega⟩, by show max z.c₁ p ≤ j; omega, by show j < z.c₂ + 1; omega⟩
  · simp only [Call.part]; omega

theorem lowAtT_spec {v : ℕ} {Z : LowS τ} {A₀ M : Mat} (hZ : C.O[v]? = some Z) (good : Z.side.Good (half Z.box) Name f A₀ M κ w m) (hC : C.Right Name f f' n)
    (hd : 2 * n + 2 ≤ 2 ^ C.d) {ps : List Call.Part} (hq : ∀ q ∈ ps, C.FitsLow Z.box q ∧ q.t - q.s ≤ n) (ord : ps.Pairwise fun q q' => q.t ≤ q'.s ∧ q.j ≤ q'.j) :
    List.Forall₂ (fun q a => a.1 = (mx q.s q.t fun x => f' (C.req q.i).i x + M x q.j) ∧ First q.s q.t (fun x => f' (C.req q.i).i x + M x q.j) a.2) ps (C.lowAtT v ps).val ∧
      (C.lowAtT v ps).cost ≤ pointF (lg n) C.d κ * (ps.length + w + sumL ps (fun q => (C.part q).move f f') + 1) := by
  obtain ⟨c', c1, -, pa⟩ := good.path
  set N := (ps.zipIdx 0).map Prod.swap with hN
  have mem : ∀ q ∈ N, q.2 ∈ ps := fun q h => List.mem_of_getElem? (mem_num h).2
  have ok : ∀ q ∈ ps, (C.part q).Ok (half Z.box) Name f f' n := fun q h => part_ok hC (hq q h).1 (hq q h).2
  have own := fun q (h : q ∈ N) => ownT_spec (d := C.d) good (ok _ (mem q h)) q.1
  obtain ⟨b1, b3⟩ := items_points (L := ps.map C.part) (d := C.d) (f' := f') good good.change pa hd (fun x hx => by obtain ⟨q, h, rfl⟩ := List.mem_map.1 hx; exact ⟨ok q h, rfl⟩)
    (List.pairwise_map.2 ord)
  rw [num_map, List.forall₂_map_left_iff, List.map_map] at b1
  rw [num_map, List.map_map, List.length_map] at b3
  rw [← hN] at b1 b3
  have hNl : N.length = ps.length := by simp [hN]
  have t1 : (sumL N fun q => (ownT Z.side (q.1, C.part q.2)).cost) ≤ ps.length * (2 * lg n + κ + 7) + sumL ps (fun q => (C.part q).move f f') * (κ + 4) := by
    calc _ ≤ sumL N fun q => (2 * lg n + κ + 7) + (C.part q.2).move f f' * (κ + 4) := sumL_le fun q h => (own q h).2
      _ = _ := by rw [sumL_add, sumL_const, sumL_mul, sum_num (fun q => (C.part q).move f f') ps 0, hNl]
  have len := (List.Forall₂.length_eq b1).symm
  -- the program
  set A := manyPointsT Z.side.change C.d false (N.map ((fun q => ((ownT Z.side q).val.job, [q.2.q])) ∘ fun q => (q.1, C.part q.2))) with hA
  set F := fun q : ℕ × Call.Part => (((ownT Z.side (q.1, C.part q.2)).val.job, [q.2.j]), (ownT Z.side (q.1, C.part q.2)).val.h) with hF
  have js : ((N.map F).map Prod.fst) = N.map ((fun q => ((ownT Z.side q).val.job, [q.2.q])) ∘ fun q => (q.1, C.part q.2)) := by rw [List.map_map]; rfl
  have zl := High.zipL_spec (N.map F) A.val
  have X : (traverseL (fun q : ℕ × Call.Part => do
      let x ← privateT Z.side q.1 (C.req q.2.i).i (C.corr q.2.i) q.2.s q.2.t q.2.j q.2.j
      return ((x.job, [q.2.j]), x.h)) N).val = N.map F ∧ (traverseL (fun q : ℕ × Call.Part => do
      let x ← privateT Z.side q.1 (C.req q.2.i).i (C.corr q.2.i) q.2.s q.2.t q.2.j q.2.j
      return ((x.job, [q.2.j]), x.h)) N).cost = (sumL N fun q => (ownT Z.side (q.1, C.part q.2)).cost) + N.length + 1 := by
    constructor
    · rw [val_traverseL]; rfl
    · rw [cost_traverseL]; rfl
  have val : (C.lowAtT v ps).val = ((N.map F).zip A.val).map fun x => ((x.2.headD (0, 0)).1 + x.1.2, (x.2.headD (0, 0)).2) := by
    simp only [Call.lowAtT, hZ, val_bind, (numT_eq _ _).1, val_mapL]
    rw [← hN, X.1, js, ← hA, zl.1]
  have cost : (C.lowAtT v ps).cost ≤ A.cost + (sumL N fun q => (ownT Z.side (q.1, C.part q.2)).cost) + 5 * ps.length + 5 := by
    simp only [Call.lowAtT, hZ, cost_bind, val_bind, (numT_eq _ _).1, (numT_eq _ _).2, val_mapL, cost_mapL]
    rw [← hN, X.1, X.2, js, ← hA, zl.1]
    have z1 := zl.2
    have z3 : (N.map F).length = ps.length := by rw [List.length_map, hNl]
    have z2 : ((N.map F).zip A.val).length ≤ ps.length := by rw [List.length_zip, List.length_map, hNl]; exact Nat.min_le_left _ _
    rw [z3] at z1 ⊢
    rw [hNl]
    omega
  refine ⟨?_, cost.trans (point_count (l := lg n) c1 t1 b3)⟩
  rw [val]
  have := forall_zip (F := F) (H := fun x : ((Job τ × List ℤ) × ℤ) × List (ℤ × ℤ) => ((x.2.headD (0, 0)).1 + x.1.2, (x.2.headD (0, 0)).2))
    (R' := fun q a => a.1 = (mx q.2.s q.2.t fun x => f' (C.req q.2.i).i x + M x q.2.j) ∧ First q.2.s q.2.t (fun x => f' (C.req q.2.i).i x + M x q.2.j) a.2) (fun q P h => by obtain ⟨a, rfl, h1, h2⟩ := h; exact ⟨h1, h2⟩) b1
  conv => arg 2; rw [← num_snd ps 0]
  exact List.forall₂_map_left_iff.2 this

end RangeLIS.Curve.One
