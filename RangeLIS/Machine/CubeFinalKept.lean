import RangeLIS.Machine.CubeFinalEyes
import RangeLIS.CubeSpace.SizeWords

/-!
# Every state whose numbers are listed can be stored

`data_rep`: if the state `W` of `cubeSpace` satisfies `Words.state` (the list of all stored numbers, `CubeSpace/SizeWords.lean`), then `DataR σ (T, R, W)` can be satisfied in every large setting `σ`. From the list only the
form of the two functions of a strip is used (`Nums.eye`); all other values can be stored without a condition. One lemma for each type of the program, in the order of the types.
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
unseal RangeLIS.Machine.C.DynLIS.CubeBlock.K9.Whole.ty RangeLIS.Machine.C.DynLIS.CubeBlock.K9.Whole.R RangeLIS.Machine.C.DynLIS.CubeOuter.RowTree.ty RangeLIS.Machine.C.DynLIS.CubeOuter.RowTree.R
unseal RangeLIS.Machine.C.DynLIS.CubeOuter.Front.ty RangeLIS.Machine.C.DynLIS.CubeOuter.Front.R RangeLIS.Machine.C.DynLIS.CubeOuter.Layer.ty RangeLIS.Machine.C.DynLIS.CubeOuter.Layer.R
unseal RangeLIS.Machine.C.DynLIS.CubeOuter.ShortPart.ty RangeLIS.Machine.C.DynLIS.CubeOuter.ShortPart.R RangeLIS.Machine.C.DynLIS.CubeOuter.Win.ty RangeLIS.Machine.C.DynLIS.CubeOuter.Win.R
unseal RangeLIS.Machine.C.DynLIS.CubeOuter.Room.ty RangeLIS.Machine.C.DynLIS.CubeOuter.Room.R RangeLIS.Machine.C.DynLIS.CubeOuter.O5.Tr.ty RangeLIS.Machine.C.DynLIS.CubeOuter.O5.Tr.R
unseal RangeLIS.Machine.C.DynLIS.CubeOuter.O5.Row.ty RangeLIS.Machine.C.DynLIS.CubeOuter.O5.Row.R

namespace RangeLIS.Machine.CubeFinal

open V Filter
open DynLIS.CubeBlock DynLIS.CubeOuter
open DynLIS.CubeOuter.Words (LegT ShortT BlockT)

open Lean in
/-- A value of a structure, from its parts. -/
macro "parts" "[" hs:term,* "]" : tactic => do
  let hs := hs.getElems
  let vs := (Array.range hs.size).map fun i => mkIdent (.mkSimple s!"v{i}")
  let rs := (Array.range hs.size).map fun i => mkIdent (.mkSimple s!"r{i}")
  let pats ← (vs.zip rs).mapM fun (v, r) => `(term| ⟨$v, $r⟩)
  let ends ← rs.mapM fun r => `(term| $r n)
  let all := vs.map (fun v => (⟨v.raw⟩ : Term)) ++ #[← `(term| rfl)] ++ ends
  `(tactic| (filter_upwards [$hs,*] with σ $pats*; exact ⟨_, fun n => ⟨$all,*⟩⟩))

variable {α : Type} {A : Setting → Ty α} {B H : ℤ}

/-! ### Values without functions -/

theorem constant {E : Setting → Ty α} {a : α} (v : V) (h : ∀ σ n, (E σ).R n a v) : Rep E a := Eventually.of_forall fun σ => ⟨v, h σ⟩

theorem point_rep (p : ℤ × ℤ) : Rep (fun σ => (Ty.int σ).prod (Ty.int σ)) p := (Rep.int p.1).prod (Rep.int p.2)
theorem points_rep (a : Array (ℤ × ℤ)) : Rep (fun σ => Ty.array σ ((Ty.int σ).prod (Ty.int σ))) a := Rep.array fun p _ => point_rep p
theorem ints_rep (a : Array ℤ) : Rep (fun σ => Ty.array σ (Ty.int σ)) a := Rep.array fun p _ => Rep.int p
theorem intl_rep (a : List ℤ) : Rep (fun σ => (Ty.int σ).list) a := Rep.list fun p _ => Rep.int p
theorem into_rep (a : Option ℤ) : Rep (fun σ => (Ty.int σ).opt) a := Rep.opt fun p _ => Rep.int p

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
  | ⟨v, (a, b), (c, d)⟩ => by parts [Rep.int v, (Rep.opt (o := a) fun x _ => Rep.nat x).prod (Rep.int b), (Rep.opt (o := c) fun x _ => Rep.nat x).prod (Rep.int d)]

theorem halves_rep : ∀ s : K4.Halves, Rep C.DynLIS.CubeBlock.K4.Halves.ty s
  | .nil => constant _ fun _ _ => rfl
  | .node m c l r => by parts [Rep.nat m, Rep.array (a := c) fun x _ => cell_rep x, halves_rep l, halves_rep r]

theorem spot_rep : ∀ s : K4.Spot, Rep C.DynLIS.CubeBlock.K4.Spot.ty s
  | ⟨a, b, c, d⟩ => by parts [Rep.int a, Rep.int b, Rep.int c, Rep.nat d]

theorem snap_rep : ∀ s : K4.Snap, Rep C.DynLIS.CubeBlock.K4.Snap.ty s
  | ⟨a, b, c, d⟩ => by parts [Rep.int a, points_rep b, Rep.array (a := c) fun x _ => spot_rep x, halves_rep d]

theorem node_rep : ∀ s : K5.Node SegMap, Rep (fun σ => C.DynLIS.CubeBlock.K5.Node.ty σ (C.DynLIS.CubeBlock.SegMap.ty σ)) s
  | .flat => constant _ fun _ _ => rfl
  | .fork a l r => by parts [segMap_rep a, node_rep l, node_rep r]

theorem base_rep : ∀ s : K5.Base, Rep C.DynLIS.CubeBlock.K5.Base.ty s
  | ⟨a, b, c, d⟩ => by parts [Rep.int a, Rep.int b, Rep.nat c, points_rep d]

theorem sel_rep : ∀ s : K5.Sel SegMap, Rep (fun σ => C.DynLIS.CubeBlock.K5.Sel.ty σ (C.DynLIS.CubeBlock.SegMap.ty σ)) s
  | ⟨a, b⟩ => by parts [base_rep a, node_rep b]

theorem kers_rep : ∀ s : K6.Kers CellSum, Rep (fun σ => C.DynLIS.CubeBlock.K6.Kers.ty σ (C.DynLIS.CubeBlock.CellSum.ty σ)) s
  | ⟨a, b, c, d⟩ => by parts [cells_rep a, cells_rep b, cells_rep c, cells_rep d]

theorem kerTree_rep : ∀ s : K6.Tree CellSum, Rep (fun σ => C.DynLIS.CubeBlock.K6.Tree.ty σ (C.DynLIS.CubeBlock.CellSum.ty σ)) s
  | .nil => constant _ fun _ _ => rfl
  | .node a l r => by parts [kers_rep a, kerTree_rep l, kerTree_rep r]

theorem env_rep : ∀ s : K8.Env K4.Snap, Rep (fun σ => C.DynLIS.CubeBlock.K8.Env.ty σ (C.DynLIS.CubeBlock.K4.Snap.ty σ)) s
  | ⟨a, b, c, d, e⟩ => by parts [Rep.nat a, Rep.int b, Rep.int c, Rep.list (l := d) fun x _ => point_rep x, snap_rep e]

theorem rowTree_rep : ∀ s : RowTree, Rep C.DynLIS.CubeOuter.RowTree.ty s
  | .nil => constant _ fun _ _ => rfl
  | .leaf v => by parts [Rep.int v]
  | .node a b c d l r => by parts [Rep.int a, Rep.int b, into_rep c, into_rep d, rowTree_rep l, rowTree_rep r]

theorem win_rep : ∀ s : Win, Rep C.DynLIS.CubeOuter.Win.ty s
  | ⟨a, b, k⟩ => by parts [into_rep a, into_rep b, Rep.nat k]

/-! ### Strips, and the indices with strips -/

/-- How the state keeps a strip. -/
abbrev stripTy (σ : Setting) : Ty (K6.Strip CellSum) := (C.DynLIS.CubeBlock.K6.Strip.ty σ (C.DynLIS.CubeBlock.CellSum.ty σ) cgk cgK (fun a => σ.Half a) fun a => σ.Half a).at σ.lim

theorem strip_rep : ∀ {s : K6.Strip CellSum}, Nums.strip B H s → Rep stripTy s
  | ⟨n, X, Y, p, q, t⟩, ⟨_, _, _, hp, hq, _⟩ => by
    filter_upwards [Rep.nat n, Rep.int X, Rep.int Y, eye_rep hp, eye_rep hq, kerTree_rep t] with σ ⟨v0, r0⟩ ⟨v1, r1⟩ ⟨v2, r2⟩ ⟨v3, r3⟩ ⟨v4, r4⟩ ⟨v5, r5⟩
    exact ⟨_, fun _ => ⟨v0, v1, v2, v3, v4, v5, rfl, r0 _, r1 _, r2 _, r3, r4, r5 _⟩⟩

abbrev selTy (σ : Setting) := C.DynLIS.CubeBlock.K5.Sel.ty σ (C.DynLIS.CubeBlock.SegMap.ty σ)
abbrev legTy (σ : Setting) := C.DynLIS.CubeBlock.K8.Leg.ty σ (C.DynLIS.CubeBlock.K4.Snap.ty σ) (stripTy σ) (selTy σ) (C.DynLIS.CubeBlock.CellSum.ty σ)
abbrev faceTy (σ : Setting) := C.DynLIS.CubeBlock.K9.Face.ty σ (legTy σ)
abbrev wholeTy (σ : Setting) := C.DynLIS.CubeBlock.K9.Whole.ty σ (stripTy σ)

theorem stage_rep : ∀ {s : Nums.StageS}, Nums.stage B H s → Rep (fun σ => C.DynLIS.CubeBlock.K8.Stage.ty σ (stripTy σ) (selTy σ) (C.DynLIS.CubeBlock.CellSum.ty σ)) s
  | ⟨a, b, c, d, e⟩, ⟨_, _, h, _, _⟩ => by parts [points_rep a, points_rep b, strip_rep h, sel_rep d, cells_rep e]

theorem leg_rep : ∀ {s : Nums.LegS}, Nums.leg B H s → Rep legTy s
  | ⟨a, b, c, d, e, f⟩, ⟨_, _, _, h, k, _⟩ => by parts [env_rep a, cells_rep b, points_rep c, strip_rep h, Rep.list (l := e) fun g m => stage_rep (k g m), cells_rep f]

theorem face_rep : ∀ {s : K9.Face Nums.LegS}, Nums.face B H s → Rep faceTy s
  | ⟨a, b, c⟩, ⟨_, h, k⟩ => by parts [points_rep a, leg_rep h, leg_rep k]

theorem whole_rep : ∀ {s : K9.Whole (K6.Strip CellSum)}, Nums.whole B H s → Rep wholeTy s
  | ⟨a, b⟩, ⟨_, h⟩ => by parts [into_rep a, strip_rep h]

/-! ### A block -/

abbrev layerTy (σ : Setting) := C.DynLIS.CubeOuter.Layer.ty σ (faceTy σ) (C.DynLIS.CubeOuter.RowTree.ty σ)
abbrev shortTy (σ : Setting) := C.DynLIS.CubeOuter.ShortPart.ty σ (wholeTy σ) (C.DynLIS.CubeOuter.RowTree.ty σ)
abbrev roomTy (σ : Setting) := C.DynLIS.CubeOuter.Room.ty σ (layerTy σ) (shortTy σ)
abbrev blockTy (σ : Setting) := (C.DynLIS.CubeOuter.O5.Row.ty σ (layerTy σ) (shortTy σ)).list

theorem front_rep {f : LegT → Prop} (hf : ∀ s, f s → Rep faceTy s) : ∀ {s : Front LegT RowTree}, Words.front B f s → Rep (fun σ => C.DynLIS.CubeOuter.Front.ty σ (faceTy σ) (C.DynLIS.CubeOuter.RowTree.ty σ)) s
  | ⟨a, b, c, d⟩, h => by parts [hf a h.1, points_rep b, rowTree_rep c, rowTree_rep d]

theorem layer_rep {f : LegT → Prop} (hf : ∀ s, f s → Rep faceTy s) : ∀ {s : Layer LegT RowTree}, Words.layer B f s → Rep layerTy s
  | ⟨a, b, c, d, e, g, i⟩, h => by parts [front_rep hf h.1, intl_rep b, ints_rep c, ints_rep d, intl_rep e, ints_rep g, rowTree_rep i]

theorem short_rep {f : ShortT → Prop} (hf : ∀ s, f s → Rep wholeTy s) : ∀ {s : ShortPart ShortT RowTree}, Words.shortPart B f s → Rep shortTy s
  | ⟨a, b, c, d, e, g, i⟩, h => by parts [hf a h.1, intl_rep b, ints_rep c, intl_rep d, ints_rep e, rowTree_rep g, rowTree_rep i]

theorem room_rep {f : LegT → Prop} {g : ShortT → Prop} (hf : ∀ s, f s → Rep faceTy s) (hg : ∀ s, g s → Rep wholeTy s) : ∀ {s : DynLIS.CubeOuter.Room (Layer LegT RowTree) (ShortPart ShortT RowTree)}, Words.room B f g s → Rep roomTy s
  | ⟨a, b, c⟩, ⟨_, h, k⟩ => by parts [win_rep a, Rep.opt (o := b) fun x m => short_rep hg (h x (Option.mem_def.2 m)), Rep.list (l := c) fun x m => layer_rep hf (k x m)]

theorem table_rep {g : α → Prop} (h : ∀ x, g x → Rep A x) : ∀ {t : O5.Tr α}, Words.tr B g t → Rep (fun σ => C.DynLIS.CubeOuter.O5.Tr.ty σ (A σ)) t
  | .nil, _ => constant _ fun _ _ => rfl
  | .leaf x, k => by parts [h x k]
  | .node s l r, k => by parts [Rep.nat s, table_rep h k.2.1, table_rep h k.2.2]

theorem block_rep {A' : ℤ} {s : BlockT} (h : Words.block B H A' s) : Rep blockTy s := Rep.list fun x m => by
  obtain ⟨k, n, t⟩ := x
  parts [Rep.nat k, Rep.nat n, table_rep (fun _ => room_rep (fun _ => face_rep) fun _ => whole_rep) (h _ m).2.2]

end RangeLIS.Machine.CubeFinal
