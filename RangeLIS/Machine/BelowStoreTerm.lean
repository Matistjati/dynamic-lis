import RangeLIS.Machine.BelowStoreKept

/-!
# On a large enough machine every value can be stored (4): pieces, versions, names, tickets

The types of the program from the masks to the tickets, in the order of `Words.*` (`BelowHalf/SizeWords.lean`). A type with an index inside needs the condition of `Words` (for the two functions in a strip); the others need nothing.
-/

set_option autoImplicit false
set_option maxRecDepth 20000

unseal RangeLIS.Machine.C.RangeLIS.BelowHalf.Store.Dir.ty RangeLIS.Machine.C.RangeLIS.BelowHalf.Store.Dir.R RangeLIS.Machine.C.RangeLIS.BelowHalf.Store.Mask.ty RangeLIS.Machine.C.RangeLIS.BelowHalf.Store.Mask.R
unseal RangeLIS.Machine.C.RangeLIS.BelowHalf.Route.Root.ty RangeLIS.Machine.C.RangeLIS.BelowHalf.Route.Root.R RangeLIS.Machine.C.RangeLIS.BelowHalf.Kind.ty RangeLIS.Machine.C.RangeLIS.BelowHalf.Kind.R
unseal RangeLIS.Machine.C.RangeLIS.BelowHalf.Term.ty RangeLIS.Machine.C.RangeLIS.BelowHalf.Term.R RangeLIS.Machine.C.RangeLIS.BelowHalf.Entry.ty RangeLIS.Machine.C.RangeLIS.BelowHalf.Entry.R
unseal RangeLIS.Machine.C.RangeLIS.BelowHalf.Part.ty RangeLIS.Machine.C.RangeLIS.BelowHalf.Part.R RangeLIS.Machine.C.RangeLIS.BelowHalf.Sel.Tree.ty RangeLIS.Machine.C.RangeLIS.BelowHalf.Sel.Tree.R
unseal RangeLIS.Machine.C.RangeLIS.BelowHalf.Sel.Two.ty RangeLIS.Machine.C.RangeLIS.BelowHalf.Sel.Two.R RangeLIS.Machine.C.RangeLIS.BelowHalf.Piece.LayerSt.ty RangeLIS.Machine.C.RangeLIS.BelowHalf.Piece.LayerSt.R
unseal RangeLIS.Machine.C.RangeLIS.BelowHalf.Piece.TermSt.ty RangeLIS.Machine.C.RangeLIS.BelowHalf.Piece.TermSt.R RangeLIS.Machine.C.RangeLIS.BelowHalf.Piece.Inst.ty RangeLIS.Machine.C.RangeLIS.BelowHalf.Piece.Inst.R
unseal RangeLIS.Machine.C.RangeLIS.BelowHalf.Piece.Spot.ty RangeLIS.Machine.C.RangeLIS.BelowHalf.Piece.Spot.R RangeLIS.Machine.C.RangeLIS.BelowHalf.Route.OfPiece.Ver.ty RangeLIS.Machine.C.RangeLIS.BelowHalf.Route.OfPiece.Ver.R
unseal RangeLIS.Machine.C.RangeLIS.BelowHalf.Sel.Seed.ty RangeLIS.Machine.C.RangeLIS.BelowHalf.Sel.Seed.R RangeLIS.Machine.C.RangeLIS.BelowHalf.Dual.Roots.ty RangeLIS.Machine.C.RangeLIS.BelowHalf.Dual.Roots.R
unseal RangeLIS.Machine.C.RangeLIS.BelowHalf.Piece.Cell.ty RangeLIS.Machine.C.RangeLIS.BelowHalf.Piece.Cell.R RangeLIS.Machine.C.RangeLIS.BelowHalf.Piece.TermName.ty RangeLIS.Machine.C.RangeLIS.BelowHalf.Piece.TermName.R
unseal RangeLIS.Machine.C.RangeLIS.BelowHalf.Piece.Name.ty RangeLIS.Machine.C.RangeLIS.BelowHalf.Piece.Name.R RangeLIS.Machine.C.RangeLIS.BelowHalf.Route.OfPiece.Nm.ty RangeLIS.Machine.C.RangeLIS.BelowHalf.Route.OfPiece.Nm.R
unseal RangeLIS.Machine.C.RangeLIS.BelowHalf.Piece.LegEdit.ty RangeLIS.Machine.C.RangeLIS.BelowHalf.Piece.LegEdit.R RangeLIS.Machine.C.RangeLIS.BelowHalf.Piece.TermEdit.ty RangeLIS.Machine.C.RangeLIS.BelowHalf.Piece.TermEdit.R
unseal RangeLIS.Machine.C.RangeLIS.BelowHalf.Piece.Ticket.ty RangeLIS.Machine.C.RangeLIS.BelowHalf.Piece.Ticket.R RangeLIS.Machine.C.RangeLIS.BelowHalf.Route.OfPiece.Tkt.ty RangeLIS.Machine.C.RangeLIS.BelowHalf.Route.OfPiece.Tkt.R

namespace RangeLIS.Machine.BelowStore

open V Filter Below
open RangeLIS.BelowHalf

variable {B : ℤ}

theorem dir_rep : ∀ s : Store.Dir, Rep C.RangeLIS.BelowHalf.Store.Dir.ty s
  | ⟨a, b, c, d⟩ => by parts [segMap_rep a, segMap_rep b, segMap_rep c, segMap_rep d]

theorem mask_rep : ∀ s : Store.Mask, Rep C.RangeLIS.BelowHalf.Store.Mask.ty s
  | ⟨a, b⟩ => by parts [dir_rep a, dir_rep b]

theorem root_rep : ∀ s : Route.Root, Rep C.RangeLIS.BelowHalf.Route.Root.ty s
  | ⟨a, b, c, d⟩ => by parts [snap_rep a, Rep.nat b, Rep.int c, vec_rep d]

/-! ### Partitions and selectors -/

theorem kind_rep : ∀ s : Kind, Rep C.RangeLIS.BelowHalf.Kind.ty s
  | .leaf => constant _ fun _ _ => rfl
  | .low => constant _ fun _ _ => rfl
  | .high => constant _ fun _ _ => rfl

theorem term_rep : ∀ s : Term, Rep C.RangeLIS.BelowHalf.Term.ty s
  | ⟨k, a, b, c, d⟩ => by parts [kind_rep k, Rep.int a, Rep.int b, Rep.int c, Rep.int d]

theorem entry_rep : ∀ s : Entry, Rep C.RangeLIS.BelowHalf.Entry.ty s
  | ⟨a, b, c⟩ => by parts [Rep.nat a, term_rep b, pointl_rep c]

theorem part_rep : ∀ s : Part, Rep C.RangeLIS.BelowHalf.Part.ty s
  | .leaf e => by parts [entry_rep e]
  | .node c es l r => by parts [Rep.int c, Rep.list (l := es) fun e _ => entry_rep e, part_rep l, part_rep r]

theorem tree_rep : ∀ s : Sel.Tree, Rep C.RangeLIS.BelowHalf.Sel.Tree.ty s
  | .one l r => by parts [Rep.int l, Rep.int r]
  | .two l r a p q => by parts [Rep.int l, Rep.int r, points_rep a, tree_rep p, tree_rep q]

theorem two_rep : ∀ s : Sel.Two, Rep C.RangeLIS.BelowHalf.Sel.Two.ty s
  | ⟨a, b⟩ => by parts [tree_rep a, tree_rep b]

theorem layerSt_rep : ∀ s : Piece.LayerSt, Rep C.RangeLIS.BelowHalf.Piece.LayerSt.ty s
  | ⟨a, b⟩ => by parts [points_rep a, two_rep b]

theorem termSt_rep : ∀ s : Piece.TermSt, Rep C.RangeLIS.BelowHalf.Piece.TermSt.ty s
  | .short T => by parts [tree_rep T]
  | .high Ls => by parts [Rep.array (a := Ls) fun o _ => Rep.opt fun s _ => layerSt_rep s]

/-! ### Small pieces -/

abbrev pieceE (σ : Setting) := pieceT σ fk fK
abbrev geosE (σ : Setting) := geoT σ fk fK
abbrev verE (σ : Setting) := verT σ fk fK
abbrev tktE (σ : Setting) := tktT σ fk fK

theorem geos_rep {G : Store.Table (Piece.TermGeo Frame.ShortI Frame.LegI)} (h : Words.table B (Words.index B) G) : Rep geosE G := table_rep (fun _ => index_rep) h

theorem inst_rep : ∀ {s : Piece.Inst Frame.ShortI Frame.LegI}, Words.inst B s → Rep pieceE s
  | ⟨p, b⟩, ⟨_, h⟩ => by parts [part_rep p, table_rep (α := Piece.TermSt × Piece.TermGeo Frame.ShortI Frame.LegI) (fun x k => (termSt_rep x.1).prod (index_rep k.2)) h]

theorem spot_rep : ∀ s : Piece.Spot, Rep C.RangeLIS.BelowHalf.Piece.Spot.ty s
  | ⟨a, b, c, d, e, f, g, h, i, j⟩ => by parts [Rep.nat a, Rep.nat b, Rep.nat c, Rep.list (l := d) fun w _ => Rep.nat w, Rep.int e, Rep.int f, Rep.int g, Rep.int h, Rep.int i, Rep.int j]

theorem ver_rep : ∀ {s : Frame.PieceI}, Words.ver B s → Rep verE s
  | ⟨a, b, c, d, e⟩, ⟨_, _, _, h, k⟩ => by parts [spot_rep a, pointl_rep b, Rep.array (a := c) fun x _ => (Rep.int x.1).prod (root_rep x.2), inst_rep h, geos_rep k]

/-! ### Names -/

theorem seat_rep : ∀ s : Sel.Seed, Rep C.RangeLIS.BelowHalf.Sel.Seed.ty s
  | ⟨a, b, c, d⟩ => by parts [Rep.int a, Rep.int b, Rep.int c, Rep.int d]

theorem roots_rep : ∀ s : Dual.Roots, Rep C.RangeLIS.BelowHalf.Dual.Roots.ty s
  | ⟨a, b, c, d⟩ => by parts [vec_rep a, vec_rep b, vec_rep c, vec_rep d]

theorem cellP_rep : ∀ s : Piece.Cell, Rep C.RangeLIS.BelowHalf.Piece.Cell.ty s
  | ⟨a, b, c⟩ => by parts [seat_rep a, Rep.int b, roots_rep c]

theorem termName_rep : ∀ s : Piece.TermName, Rep C.RangeLIS.BelowHalf.Piece.TermName.ty s
  | .short C => by parts [cellP_rep C]
  | .high Cs => by parts [Rep.array (a := Cs) fun o _ => Rep.opt fun s _ => (cellP_rep s.1).prod (cellP_rep s.2)]

theorem nameP_rep : ∀ s : Piece.Name, Rep C.RangeLIS.BelowHalf.Piece.Name.ty s
  | ⟨a, b, c, d⟩ => by parts [Rep.int a, Rep.int b, vec_rep c, table_all termName_rep d]

abbrev nameE (σ : Setting) := nameT σ

theorem name_rep : ∀ s : Frame.NameI, Rep nameE s
  | ⟨a, b⟩ => by parts [Rep.int a, nameP_rep b]

/-! ### Tickets -/

theorem legEdit_rep : ∀ s : Piece.LegEdit, Rep C.RangeLIS.BelowHalf.Piece.LegEdit.ty s
  | .one D => by parts [mask_rep D]
  | .two D => by parts [mask_rep D]

theorem termEdit_rep : ∀ s : Piece.TermEdit, Rep C.RangeLIS.BelowHalf.Piece.TermEdit.ty s
  | .short D => by parts [mask_rep D]
  | .high Ds => by parts [Rep.array (a := Ds) fun o _ => Rep.opt fun s _ => legEdit_rep s]

theorem ticketP_rep : ∀ {s : Piece.Ticket Frame.ShortI Frame.LegI}, Words.table B (Words.index B) s.g → Words.table B (Words.index B) s.g' →
    Rep (fun σ => C.RangeLIS.BelowHalf.Piece.Ticket.ty σ (shortE σ) (legE σ)) s
  | ⟨a, b, c, d⟩, h, k => by parts [Rep.bool a, geos_rep h, geos_rep k, Rep.list (l := d) fun x _ => (entry_rep x.1).prod (termEdit_rep x.2)]

theorem ticket_rep : ∀ {s : Frame.TicketI}, Words.ticket B s → Rep tktE s
  | ⟨a, ⟨b, c, d, e⟩, f⟩, ⟨h, k, l, _⟩ => by parts [ver_rep h, ticketP_rep (s := ⟨b, c, d, e⟩) k l, Rep.bool f]

end RangeLIS.Machine.BelowStore
