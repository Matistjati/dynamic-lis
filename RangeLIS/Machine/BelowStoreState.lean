import RangeLIS.Machine.BelowStoreTerm
import RangeLIS.Machine.BelowFinal

/-!
# On a large enough machine every value can be stored (5): the state of the service

**`state_rep`**: a state whose numbers are listed by `Words.state` (every state that `rangeLisS` reaches, `stored_small`) can be stored: there is one code `w` with `Below.StateR σ s w` in every setting `σ` whose word size and `lim` are large enough.

`Rep.above`: a code that is right in all large settings is right in all settings above a large one; an epoch is stored like that.

What this does NOT say: how long the words have to be. For the word size of the theorem this is a part of the simulation (`BelowRoomRun.lean`), which uses `SafeOk`.
-/

set_option autoImplicit false
set_option maxRecDepth 20000

unseal RangeLIS.Machine.C.RangeLIS.BelowHalf.Route.Cell.ty RangeLIS.Machine.C.RangeLIS.BelowHalf.Route.Cell.R RangeLIS.Machine.C.RangeLIS.BelowHalf.Route.Strand.ty RangeLIS.Machine.C.RangeLIS.BelowHalf.Route.Strand.R
unseal RangeLIS.Machine.C.RangeLIS.BelowHalf.Route.Slab.ty RangeLIS.Machine.C.RangeLIS.BelowHalf.Route.Slab.R RangeLIS.Machine.C.RangeLIS.BelowHalf.Route.Line.ty RangeLIS.Machine.C.RangeLIS.BelowHalf.Route.Line.R
unseal RangeLIS.Machine.C.RangeLIS.BelowHalf.Route.Family.ty RangeLIS.Machine.C.RangeLIS.BelowHalf.Route.Family.R RangeLIS.Machine.C.RangeLIS.BelowHalf.Route.Duo.ty RangeLIS.Machine.C.RangeLIS.BelowHalf.Route.Duo.R
unseal RangeLIS.Machine.C.RangeLIS.BelowHalf.Route.Layer.ty RangeLIS.Machine.C.RangeLIS.BelowHalf.Route.Layer.R RangeLIS.Machine.C.RangeLIS.BelowHalf.Route.High.ty RangeLIS.Machine.C.RangeLIS.BelowHalf.Route.High.R
unseal RangeLIS.Machine.C.RangeLIS.BelowHalf.Route.Wave.ty RangeLIS.Machine.C.RangeLIS.BelowHalf.Route.Wave.R RangeLIS.Machine.C.RangeLIS.BelowHalf.Route.Entry.ty RangeLIS.Machine.C.RangeLIS.BelowHalf.Route.Entry.R
unseal RangeLIS.Machine.C.RangeLIS.BelowHalf.Route.Low.ty RangeLIS.Machine.C.RangeLIS.BelowHalf.Route.Low.R RangeLIS.Machine.C.RangeLIS.BelowHalf.Frame.LeafSt.ty RangeLIS.Machine.C.RangeLIS.BelowHalf.Frame.LeafSt.R
unseal RangeLIS.Machine.C.RangeLIS.BelowHalf.Frame.Tri.ty RangeLIS.Machine.C.RangeLIS.BelowHalf.Frame.Tri.R RangeLIS.Machine.C.RangeLIS.BelowHalf.Frame.Epoch.ty RangeLIS.Machine.C.RangeLIS.BelowHalf.Frame.Epoch.R
unseal RangeLIS.Machine.C.RangeLIS.BelowHalf.Frame.Env.ty RangeLIS.Machine.C.RangeLIS.BelowHalf.Frame.Env.R RangeLIS.Machine.C.RangeLIS.BelowHalf.Frame.Frame.ty RangeLIS.Machine.C.RangeLIS.BelowHalf.Frame.Frame.R
unseal RangeLIS.Machine.C.RangeLIS.Gap.Lay.ty RangeLIS.Machine.C.RangeLIS.Gap.Lay.R RangeLIS.Machine.C.RangeLIS.Gap.GapSt.ty RangeLIS.Machine.C.RangeLIS.Gap.GapSt.R
unseal RangeLIS.Machine.C.RangeLIS.BelowHalf.File.ty RangeLIS.Machine.C.RangeLIS.BelowHalf.File.R

namespace RangeLIS.Machine.BelowStore

open V Filter Below
open RangeLIS.BelowHalf

variable {B : ℤ}

/-! ### Routes -/

abbrev rootE (σ : Setting) := C.RangeLIS.BelowHalf.Route.Root.ty σ

theorem link_rep : ∀ {s : Route.Cell Route.Root Frame.PieceI Frame.NameI}, Words.link B s → Rep (fun σ => C.RangeLIS.BelowHalf.Route.Cell.ty σ (rootE σ) (verE σ) (nameE σ)) s
  | ⟨a, b, c, d⟩, ⟨_, h, _⟩ => by parts [Rep.int a, ver_rep h, root_rep c, name_rep d]

theorem strand_rep : ∀ {s : Route.Strand Route.Root Frame.PieceI Frame.NameI}, Words.strand B s → Rep (fun σ => C.RangeLIS.BelowHalf.Route.Strand.ty σ (rootE σ) (verE σ) (nameE σ)) s
  | ⟨a, b⟩, ⟨h, _⟩ => by parts [Rep.list (l := a) fun c m => link_rep (h c m), root_rep b]

theorem slab_rep : ∀ {s : Route.Slab Frame.PieceI}, Words.slab B s → Rep (fun σ => C.RangeLIS.BelowHalf.Route.Slab.ty σ (verE σ)) s
  | ⟨a, b, c, d, e⟩, ⟨_, _, h, _⟩ => by parts [Rep.int a, Rep.int b, ver_rep h, Rep.nat d, table_all into_rep e]

theorem line_rep : ∀ {s : Route.Line Route.Root Frame.PieceI Frame.NameI}, Words.line B s → Rep (fun σ => C.RangeLIS.BelowHalf.Route.Line.ty σ (rootE σ) (verE σ) (nameE σ)) s
  | ⟨a, b⟩, ⟨_, h⟩ => by parts [point_rep a, strand_rep h]

abbrev familyE (σ : Setting) := C.RangeLIS.BelowHalf.Route.Family.ty σ (rootE σ) (verE σ) (nameE σ)

theorem family_rep : ∀ {s : Route.Family Route.Root Frame.PieceI Frame.NameI}, Words.family B s → Rep familyE s
  | ⟨a, b, c, d⟩, ⟨_, _, h, k⟩ => by parts [Rep.int a, Rep.int b, Rep.list (l := c) fun x m => slab_rep (h x m), Rep.list (l := d) fun x m => line_rep (k x m)]

theorem duo_rep : ∀ {s : Route.Duo Route.Root Frame.PieceI Frame.NameI}, Words.duo B s → Rep (fun σ => C.RangeLIS.BelowHalf.Route.Duo.ty σ (rootE σ) (verE σ) (nameE σ)) s
  | ⟨a, b⟩, ⟨h, k⟩ => by parts [family_rep h, Rep.list (l := b) fun x m => family_rep (k x m)]

theorem layer_rep : ∀ {s : Route.Layer Route.Root Frame.PieceI Frame.NameI}, Words.layer B s → Rep (fun σ => C.RangeLIS.BelowHalf.Route.Layer.ty σ (rootE σ) (verE σ) (nameE σ)) s
  | ⟨a, b⟩, ⟨h, k⟩ => by parts [duo_rep h, duo_rep k]

/-! ### The terms of the outer partition -/

abbrev highE (σ : Setting) := highT σ fk fK
abbrev lowE (σ : Setting) := lowT σ fk fK
abbrev leafE (σ : Setting) := C.RangeLIS.BelowHalf.Frame.LeafSt.ty σ (shortT σ fk fK (dom σ) (dom σ)) (legE σ)

theorem high_rep : ∀ {s : Route.High Route.Root Frame.PieceI Frame.NameI}, Words.high B s → Rep highE s
  | ⟨a, b, c⟩, ⟨_, _, h⟩ => by parts [Rep.int a, Rep.int b, Rep.list (l := c) fun x m => layer_rep (h x m)]

theorem wave_rep : ∀ s : Route.Wave, Rep C.RangeLIS.BelowHalf.Route.Wave.ty s
  | ⟨a, b, c⟩ => by parts [Rep.bool a, Rep.int b, Rep.int c]

theorem logged_rep : ∀ {s : Route.Entry Frame.PieceI Frame.TicketI}, Words.logged B s → Rep (fun σ => C.RangeLIS.BelowHalf.Route.Entry.ty σ (verE σ) (tktE σ)) s
  | ⟨⟨a, b, c⟩, d, e, f⟩, ⟨_, _, _, h, k⟩ => by parts [wave_rep ⟨a, b, c⟩, Rep.int d, ver_rep h, ticket_rep k]

theorem low_rep : ∀ {s : Route.Low Route.Root Frame.PieceI Frame.TicketI Frame.NameI}, Words.low B s → Rep lowE s
  | ⟨a, b, c, d, e, f, g, h, i, j⟩, ⟨_, _, _, _, k₁, k₂, k₃, _, k₄, _⟩ => by
    parts [Rep.int a, Rep.int b, Rep.int c, Rep.int d, family_rep k₁, family_rep k₂, Rep.array (a := g) fun x m => strand_rep (k₃ x m), root_rep h, Rep.list (l := i) fun x m => logged_rep (k₄ x m), Rep.nat j]

theorem leaf_rep : ∀ {s : Frame.LeafSt Frame.ShortI Frame.LegI}, Words.leaf B s → Rep leafE s
  | ⟨a, b, c, d, e, f, g⟩, ⟨_, h, k, _⟩ => by parts [spot_rep a, inst_rep h, geos_rep k, pointl_rep d, pointl_rep e, pointl_rep f, Rep.nat g]

theorem tri_rep : ∀ {s : Frame.Layers.TState}, Words.tri B s → Rep (fun σ => C.RangeLIS.BelowHalf.Frame.Tri.ty σ (leafE σ) (lowE σ) (highE σ)) s
  | .leaf x, h => by parts [leaf_rep (s := x) h]
  | .low x, h => by parts [low_rep (s := x) h]
  | .high x, h => by parts [high_rep (s := x) h]

theorem epoch_rep : ∀ {s : Frame.Layers.EState}, Words.epoch B s → Rep epT s
  | ⟨a, b⟩, ⟨_, h⟩ => by parts [part_rep a, Rep.array (a := b) fun o m => Rep.opt fun s e => tri_rep (h s (e ▸ m))]

/-! ### Settings above a large one -/

theorem Big.above {N : ℕ} {σ τ : Setting} (h : Big N σ) (a : Above σ τ) : Big N τ := ⟨a.slow, h.size.trans a.L, h.lim.trans a.lim⟩

theorem bdd_of : ∀ v : V, ∃ N, v.Bdd N
  | .int z => ⟨z.natAbs, le_rfl⟩
  | .pair a b => let ⟨m, hm⟩ := bdd_of a; let ⟨n, hn⟩ := bdd_of b; ⟨max m n, hm.mono (le_max_left _ _), hn.mono (le_max_right _ _)⟩

theorem Rep.above {α : Type} {E : Setting → Ty α} {a : α} : Rep E a → Rep (fun σ => Ty.above E σ) a
  | ⟨v, hv⟩ => by
    obtain ⟨N, hN⟩ := large_iff.1 hv
    obtain ⟨M, hM⟩ := bdd_of v
    exact ⟨v, ((large_of N).and (large_of M)).mono fun σ h n => ⟨fun τ near => hN τ (h.1.above near.1) 0, hM.mono (h.2.size.trans (word_le σ))⟩⟩

/-! ### The service -/

theorem env_rep : ∀ s : Frame.Env, Rep C.RangeLIS.BelowHalf.Frame.Env.ty s
  | ⟨a, b, c, d, e, f, g, h⟩ => by parts [Rep.nat a, Rep.nat b, Rep.nat c, Rep.list (l := d) fun w _ => Rep.nat w, Rep.nat e, Rep.nat f, Rep.nat g, Rep.nat h]

theorem frame_rep {C₀ : ℕ} : ∀ {s : RangeLIS.BelowHalf.Frame.Layers.GFrame}, Words.frame B C₀ s → Rep (fun σ => C.RangeLIS.BelowHalf.Frame.Frame.ty σ (GState.ty σ)) s
  | ⟨a, b, c, d, e, f, g⟩, ⟨_, _, _, _, _, _, h⟩ => by
    parts [env_rep a, Rep.nat b, Rep.nat c, Rep.array (a := d) fun x _ => nato_rep x, Rep.nat e, Rep.nat f, Rep.opt (o := g) fun x m => (epoch_rep (h x m)).above]

theorem lay_rep : ∀ s : Gap.Lay, Rep C.RangeLIS.Gap.Lay.ty s
  | .leaf m xs => by parts [Rep.nat m, Rep.list (l := xs) fun x _ => Rep.int x]
  | .node m l r => by parts [Rep.nat m, lay_rep l, lay_rep r]

theorem gap_rep : ∀ s : Gap.GapSt, Rep C.RangeLIS.Gap.GapSt.ty s
  | ⟨a, b, c, d, e⟩ => by parts [Rep.nat a, Rep.nat b, Rep.nat c, Rep.nat d, lay_rep e]

theorem file_rep : ∀ s : File, Rep C.RangeLIS.BelowHalf.File.ty s
  | ⟨a, b, c⟩ => by parts [gap_rep a, Rep.array (a := b) fun x _ => nato_rep x, Rep.array (a := c) fun x _ => Rep.int x]

/-- **Every state with the list of numbers `Words.state` can be stored**, on all large machines. -/
theorem state_rep {C₀ : ℕ} {s : File × RangeLIS.BelowHalf.Frame.Layers.GFrame} (h : Words.state B C₀ s) : ∃ w, ∀ᶠ σ in large, Below.StateR σ s w := by
  obtain ⟨w, hw⟩ := (file_rep s.1).prod (frame_rep (s := s.2) h.2)
  exact ⟨w, hw.mono fun σ k => k 0⟩

end RangeLIS.Machine.BelowStore
