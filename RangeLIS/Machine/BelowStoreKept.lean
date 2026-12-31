import RangeLIS.Machine.BelowStoreEyes
import RangeLIS.BelowHalf.SizeWords

/-!
# On a large enough machine every value can be stored (3): the indices, and what is kept for the terms of a piece

One lemma for each type of the program, in the order of the types, as in `CubeFinalKept.lean`. From the list of all numbers (`Words.*`, `BelowHalf/SizeWords.lean`) only the form of the two functions of a strip is used (`Nums.eye`);
all other values can be stored without a condition.
-/

set_option autoImplicit false
set_option maxRecDepth 20000

unseal RangeLIS.Machine.C.DynLIS.CubeBlock.K3.Seg.ty RangeLIS.Machine.C.DynLIS.CubeBlock.K3.Seg.R RangeLIS.Machine.C.DynLIS.CubeBlock.SegMap.ty RangeLIS.Machine.C.DynLIS.CubeBlock.SegMap.R
unseal RangeLIS.Machine.C.DynLIS.CubeBlock.K3.Tr.ty RangeLIS.Machine.C.DynLIS.CubeBlock.K3.Tr.R RangeLIS.Machine.C.DynLIS.CubeBlock.CellSum.ty RangeLIS.Machine.C.DynLIS.CubeBlock.CellSum.R
unseal RangeLIS.Machine.C.DynLIS.CubeBlock.K4.Cell.ty RangeLIS.Machine.C.DynLIS.CubeBlock.K4.Cell.R RangeLIS.Machine.C.DynLIS.CubeBlock.K4.Halves.ty RangeLIS.Machine.C.DynLIS.CubeBlock.K4.Halves.R
unseal RangeLIS.Machine.C.DynLIS.CubeBlock.K4.Spot.ty RangeLIS.Machine.C.DynLIS.CubeBlock.K4.Spot.R RangeLIS.Machine.C.DynLIS.CubeBlock.K4.Snap.ty RangeLIS.Machine.C.DynLIS.CubeBlock.K4.Snap.R
unseal RangeLIS.Machine.C.DynLIS.CubeBlock.K5.Node.ty RangeLIS.Machine.C.DynLIS.CubeBlock.K5.Node.R RangeLIS.Machine.C.DynLIS.CubeBlock.K5.Base.ty RangeLIS.Machine.C.DynLIS.CubeBlock.K5.Base.R
unseal RangeLIS.Machine.C.DynLIS.CubeBlock.K5.Sel.ty RangeLIS.Machine.C.DynLIS.CubeBlock.K5.Sel.R RangeLIS.Machine.C.DynLIS.CubeBlock.K6.Kers.ty RangeLIS.Machine.C.DynLIS.CubeBlock.K6.Kers.R
unseal RangeLIS.Machine.C.DynLIS.CubeBlock.K6.Tree.ty RangeLIS.Machine.C.DynLIS.CubeBlock.K6.Tree.R RangeLIS.Machine.C.DynLIS.CubeBlock.K6.Strip.ty RangeLIS.Machine.C.DynLIS.CubeBlock.K6.Strip.R
unseal RangeLIS.Machine.C.DynLIS.CubeBlock.K8.Env.ty RangeLIS.Machine.C.DynLIS.CubeBlock.K8.Env.R RangeLIS.Machine.C.DynLIS.CubeBlock.K8.Stage.ty RangeLIS.Machine.C.DynLIS.CubeBlock.K8.Stage.R
unseal RangeLIS.Machine.C.DynLIS.CubeBlock.K8.Leg.ty RangeLIS.Machine.C.DynLIS.CubeBlock.K8.Leg.R RangeLIS.Machine.C.DynLIS.CubeBlock.K9.Face.ty RangeLIS.Machine.C.DynLIS.CubeBlock.K9.Face.R
unseal RangeLIS.Machine.C.DynLIS.CubeBlock.K9.Whole.ty RangeLIS.Machine.C.DynLIS.CubeBlock.K9.Whole.R
unseal RangeLIS.Machine.C.RangeLIS.BelowHalf.Store.Node.ty RangeLIS.Machine.C.RangeLIS.BelowHalf.Store.Node.R RangeLIS.Machine.C.RangeLIS.BelowHalf.Store.Vec.ty RangeLIS.Machine.C.RangeLIS.BelowHalf.Store.Vec.R
unseal RangeLIS.Machine.C.RangeLIS.BelowHalf.Store.Arr.ty RangeLIS.Machine.C.RangeLIS.BelowHalf.Store.Arr.R RangeLIS.Machine.C.RangeLIS.BelowHalf.Store.Table.ty RangeLIS.Machine.C.RangeLIS.BelowHalf.Store.Table.R
unseal RangeLIS.Machine.C.RangeLIS.BelowHalf.Piece.TermGeo.ty RangeLIS.Machine.C.RangeLIS.BelowHalf.Piece.TermGeo.R

namespace RangeLIS.Machine.BelowStore

open V Filter Below
open DynLIS.CubeBlock
open RangeLIS.BelowHalf

variable {α : Type} {A : Setting → Ty α} {B H : ℤ}

/-! ### Values without functions -/

theorem point_rep (p : ℤ × ℤ) : Rep (fun σ => (Ty.int σ).prod (Ty.int σ)) p := (Rep.int p.1).prod (Rep.int p.2)
theorem points_rep (a : Array (ℤ × ℤ)) : Rep (fun σ => Ty.array σ ((Ty.int σ).prod (Ty.int σ))) a := Rep.array fun p _ => point_rep p
theorem pointl_rep (a : List (ℤ × ℤ)) : Rep (fun σ => ((Ty.int σ).prod (Ty.int σ)).list) a := Rep.list fun p _ => point_rep p
theorem into_rep (a : Option ℤ) : Rep (fun σ => (Ty.int σ).opt) a := Rep.opt fun p _ => Rep.int p
theorem nato_rep (a : Option ℕ) : Rep (fun σ => (Ty.nat σ).opt) a := Rep.opt fun p _ => Rep.nat p

theorem seg_rep : ∀ t : K3.Seg, Rep C.DynLIS.CubeBlock.K3.Seg.ty t
  | .leaf v => by parts [Rep.int v]
  | .node l r => by parts [seg_rep l, seg_rep r]

theorem segMap_rep : ∀ s : SegMap, Rep C.DynLIS.CubeBlock.SegMap.ty s
  | ⟨k, w, t⟩ => by parts [Rep.nat k, Rep.int w, seg_rep t]

theorem tr_rep (h : ∀ x, Rep A x) : ∀ t : K3.Tr α, Rep (fun σ => C.DynLIS.CubeBlock.K3.Tr.ty σ (A σ)) t
  | .nil => constant _ fun _ _ => rfl
  | .node x l r => by parts [h x, tr_rep h l, tr_rep h r]

theorem cells_rep : ∀ s : CellSum, Rep C.DynLIS.CubeBlock.CellSum.ty s
  | ⟨k, w, t⟩ => by parts [Rep.nat k, Rep.int w, tr_rep (tr_rep Rep.int) t]

theorem cell_rep : ∀ s : K4.Cell, Rep C.DynLIS.CubeBlock.K4.Cell.ty s
  | ⟨v, (a, b), (c, d)⟩ => by parts [Rep.int v, (nato_rep a).prod (Rep.int b), (nato_rep c).prod (Rep.int d)]

theorem halves_rep : ∀ s : K4.Halves, Rep C.DynLIS.CubeBlock.K4.Halves.ty s
  | .nil => constant _ fun _ _ => rfl
  | .node m c l r => by parts [Rep.nat m, Rep.array (a := c) fun x _ => cell_rep x, halves_rep l, halves_rep r]

theorem spot4_rep : ∀ s : K4.Spot, Rep C.DynLIS.CubeBlock.K4.Spot.ty s
  | ⟨a, b, c, d⟩ => by parts [Rep.int a, Rep.int b, Rep.int c, Rep.nat d]

theorem snap_rep : ∀ s : K4.Snap, Rep C.DynLIS.CubeBlock.K4.Snap.ty s
  | ⟨a, b, c, d⟩ => by parts [Rep.int a, points_rep b, Rep.array (a := c) fun x _ => spot4_rep x, halves_rep d]

theorem node5_rep : ∀ s : K5.Node SegMap, Rep (fun σ => C.DynLIS.CubeBlock.K5.Node.ty σ (C.DynLIS.CubeBlock.SegMap.ty σ)) s
  | .flat => constant _ fun _ _ => rfl
  | .fork a l r => by parts [segMap_rep a, node5_rep l, node5_rep r]

theorem base_rep : ∀ s : K5.Base, Rep C.DynLIS.CubeBlock.K5.Base.ty s
  | ⟨a, b, c, d⟩ => by parts [Rep.int a, Rep.int b, Rep.nat c, points_rep d]

theorem sel_rep : ∀ s : K5.Sel SegMap, Rep (fun σ => C.DynLIS.CubeBlock.K5.Sel.ty σ (C.DynLIS.CubeBlock.SegMap.ty σ)) s
  | ⟨a, b⟩ => by parts [base_rep a, node5_rep b]

theorem kers_rep : ∀ s : K6.Kers CellSum, Rep (fun σ => C.DynLIS.CubeBlock.K6.Kers.ty σ (C.DynLIS.CubeBlock.CellSum.ty σ)) s
  | ⟨a, b, c, d⟩ => by parts [cells_rep a, cells_rep b, cells_rep c, cells_rep d]

theorem kerTree_rep : ∀ s : K6.Tree CellSum, Rep (fun σ => C.DynLIS.CubeBlock.K6.Tree.ty σ (C.DynLIS.CubeBlock.CellSum.ty σ)) s
  | .nil => constant _ fun _ _ => rfl
  | .node a l r => by parts [kers_rep a, kerTree_rep l, kerTree_rep r]

theorem env8_rep : ∀ s : K8.Env K4.Snap, Rep (fun σ => C.DynLIS.CubeBlock.K8.Env.ty σ (C.DynLIS.CubeBlock.K4.Snap.ty σ)) s
  | ⟨a, b, c, d, e⟩ => by parts [Rep.nat a, Rep.int b, Rep.int c, pointl_rep d, snap_rep e]

/-! ### Strips, and the indices with strips -/

abbrev stripE (σ : Setting) := stripT σ fk fK (dom σ) (dom σ)
abbrev legE (σ : Setting) := legT σ fk fK
abbrev shortE (σ : Setting) := anyT σ fk fK
abbrev geoE (σ : Setting) := C.RangeLIS.BelowHalf.Piece.TermGeo.ty σ (shortE σ) (legE σ)

theorem strip_rep : ∀ {s : K6.Strip CellSum}, Nums.strip B H s → Rep stripE s
  | ⟨n, X, Y, p, q, t⟩, ⟨_, _, _, hp, hq, _⟩ => by
    obtain ⟨v0, r0⟩ := Rep.nat n
    obtain ⟨v1, r1⟩ := Rep.int X
    obtain ⟨v2, r2⟩ := Rep.int Y
    obtain ⟨v3, r3⟩ := eye_rep hp
    obtain ⟨v4, r4⟩ := eye_rep hq
    obtain ⟨v5, r5⟩ := kerTree_rep t
    exact ⟨_, (r0.and (r1.and (r2.and (r3.and (r4.and r5))))).mono fun _ ⟨r0, r1, r2, r3, r4, r5⟩ _ => ⟨v0, v1, v2, v3, v4, v5, rfl, r0 _, r1 _, r2 _, r3, r4, r5 _⟩⟩

abbrev selE (σ : Setting) := C.DynLIS.CubeBlock.K5.Sel.ty σ (C.DynLIS.CubeBlock.SegMap.ty σ)

theorem stage_rep : ∀ {s : Nums.StageS}, Nums.stage B H s → Rep (fun σ => C.DynLIS.CubeBlock.K8.Stage.ty σ (stripE σ) (selE σ) (C.DynLIS.CubeBlock.CellSum.ty σ)) s
  | ⟨a, b, c, d, e⟩, ⟨_, _, h, _, _⟩ => by parts [points_rep a, points_rep b, strip_rep h, sel_rep d, cells_rep e]

theorem leg_rep : ∀ {s : Nums.LegS}, Nums.leg B H s → Rep (fun σ => C.DynLIS.CubeBlock.K8.Leg.ty σ (C.DynLIS.CubeBlock.K4.Snap.ty σ) (stripE σ) (selE σ) (C.DynLIS.CubeBlock.CellSum.ty σ)) s
  | ⟨a, b, c, d, e, f⟩, ⟨_, _, _, h, k, _⟩ => by parts [env8_rep a, cells_rep b, points_rep c, strip_rep h, Rep.list (l := e) fun g m => stage_rep (k g m), cells_rep f]

theorem face_rep : ∀ {s : K9.Face Nums.LegS}, Nums.face B H s → Rep legE s
  | ⟨a, b, c⟩, ⟨_, h, k⟩ => by parts [points_rep a, leg_rep h, leg_rep k]

theorem whole_rep : ∀ {s : K9.Whole (K6.Strip CellSum)}, Nums.whole B H s → Rep shortE s
  | ⟨a, b⟩, ⟨_, h⟩ => by parts [into_rep a, strip_rep h]

theorem index_rep : ∀ {G : Piece.TermGeo Frame.ShortI Frame.LegI}, Words.index B G → Rep geoE G
  | .short s, h => by parts [whole_rep h]
  | .high Ls, h => by parts [Rep.array (a := Ls) fun o m => Rep.opt fun s e => face_rep (h s (e ▸ m))]

/-! ### Stores -/

theorem node_rep : ∀ t : Store.Node, Rep C.RangeLIS.BelowHalf.Store.Node.ty t
  | .cold => constant _ fun _ _ => rfl
  | .flat v => by parts [Rep.int v]
  | .tag k m l r => by parts [Rep.int k, Rep.int m, node_rep l, node_rep r]

theorem vec_rep : ∀ v : Store.Vec, Rep C.RangeLIS.BelowHalf.Store.Vec.ty v
  | ⟨a, b, c, d⟩ => by parts [Rep.int a, Rep.int b, Rep.nat c, node_rep d]

theorem arr_rep : ∀ t : Store.Arr α, (∀ x ∈ t.leaves, Rep A x) → Rep (fun σ => C.RangeLIS.BelowHalf.Store.Arr.ty σ (A σ)) t
  | .nil, _ => constant _ fun _ _ => rfl
  | .leaf x, h => by parts [h x (List.mem_singleton.2 rfl)]
  | .node l r, h => by parts [arr_rep l fun x m => h x (List.mem_append_left _ m), arr_rep r fun x m => h x (List.mem_append_right _ m)]

theorem table_rep {f : α → Prop} (hf : ∀ x, f x → Rep A x) : ∀ {T : Store.Table α}, Words.table B f T → Rep (fun σ => C.RangeLIS.BelowHalf.Store.Table.ty σ (A σ)) T
  | ⟨a, b, c, t⟩, h => by parts [Rep.int a, Rep.int b, Rep.nat c, arr_rep t fun x m => hf x (h.2.2.2 x m)]

theorem table_all (hf : ∀ x, Rep A x) (T : Store.Table α) : Rep (fun σ => C.RangeLIS.BelowHalf.Store.Table.ty σ (A σ)) T := by
  obtain ⟨a, b, c, t⟩ := T
  parts [Rep.int a, Rep.int b, Rep.nat c, arr_rep t fun x _ => hf x]

end RangeLIS.Machine.BelowStore
