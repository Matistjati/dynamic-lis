module

public import RangeLIS.BelowHalf.SizeClosed
public import RangeLIS.Headline.BelowHalf
public meta import RangeLIS.BelowHalf.SizeClosed
public meta import RangeLIS.Headline.BelowHalf

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Words

variable {B M : ℤ} (hM : B < M)
include hM

theorem not_le_big : ¬ |M| ≤ B := fun h => absurd (h.trans_lt hM) (not_lt.2 (le_abs_self M))

/-- The points of the old version of a ticket, in the log of a low term. -/
example {L : Route.Low Route.Root Frame.PieceI Frame.TicketI Frame.NameI} {E : Route.Entry Frame.PieceI Frame.TicketI} (hE : E ∈ L.log) (h : (M, M) ∈ E.tkt.old.Z₀) : ¬ low B L := fun w =>
  not_le_big hM ((w.2.2.2.2.2.2.2.2.1 E hE).2.2.2.2.1.2.1 _ h).1

/-- The number of a term in a ticket. -/
example {t : Frame.TicketI} {x : Entry × Piece.TermEdit} (hx : x ∈ t.t.ts) (h : (x.1.id : ℤ) = M) : ¬ ticket B t := fun w => by
  have := (w.2.2.2 x hx).1.1; change (x.1.id : ℤ) ≤ B at this; omega

/-- The oracle of a vector. -/
example {r : Route.Root} {m : ℕ} {cs : Array DynLIS.CubeBlock.K4.Cell} {lo hi : DynLIS.CubeBlock.K4.Halves} {c : DynLIS.CubeBlock.K4.Cell} (h : r.snap.tree = .node m cs lo hi) (hc : c ∈ cs) (hv : c.val = M) :
    ¬ root B r := fun w => by
  have t : halves B r.snap.tree := w.1.2.2.2.1
  rw [h] at t
  have := (t.2.1 c hc).1; change |c.val| ≤ B at this; rw [hv] at this; exact not_le_big hM this

/-- The depth of a shelf. -/
example {s : Route.Slab Frame.PieceI} (h : (s.pts.d : ℤ) = M) : ¬ slab B s := fun w => by
  have : (s.pts.d : ℤ) ≤ B := w.2.2.2.2.2.2.1; omega

/-- The credit. -/
example {C : ℕ} {F : Frame.Frame Frame.epochS.State} (h : C < F.credit) : ¬ frame B C F := fun w => absurd w.2.2.2.2.2.1 (not_le.2 h)

/-! ### Inside the short and leg indices of `CubeBlock` (`Words.index`)

One number above the bound in each part: K3 (both stores), K4, K5, K6, K8, K9.-/

section inside

open DynLIS.CubeBlock

/-- K9: the first argument of a short index. -/
example {s : Frame.ShortI} (h : s.a = some M) : ¬ index B (.short s) := fun w => not_le_big hM (w.1 M h)

/-- K9: a pivot of a leg index. -/
example {Ls : Array (Option Frame.LegI)} {s : Frame.LegI} (hs : some s ∈ Ls) (h : (0, M) ∈ s.piv) : ¬ index B (.high Ls) := fun w => not_le_big hM ((w s hs).1.2 _ h).2

/-- K8: a point of the environment of the legs that go down. -/
example {Ls : Array (Option Frame.LegI)} {s : Frame.LegI} (hs : some s ∈ Ls) (h : (M, 0) ∈ s.dn.env.src) : ¬ index B (.high Ls) := fun w => not_le_big hM ((w s hs).2.2.1.2.2.2.1 _ h).1

/-- K8 with K3: a sum in the store of the changed cells of a stage. -/
example {Ls : Array (Option Frame.LegI)} {s : Frame.LegI} {g : Nums.StageS} {l r : K3.Tr (K3.Tr ℤ)} {l' r' : K3.Tr ℤ} (hs : some s ∈ Ls) (hg : g ∈ s.up.rest) (h : g.log.t = .node (.node M l' r') l r) :
    ¬ index B (.high Ls) := fun w => by
  have t := ((w s hs).2.1.2.2.2.2.1 g hg).2.2.2.2.2.2.1
  rw [h] at t; exact not_le_big hM t.1.1

/-- K4: a score in the snapshot of a leg index. -/
example {Ls : Array (Option Frame.LegI)} {s : Frame.LegI} {m : ℕ} {cs : Array K4.Cell} {lo hi : K4.Halves} {c : K4.Cell} (hs : some s ∈ Ls) (h : s.up.env.snap.tree = .node m cs lo hi) (hc : c ∈ cs) (hv : c.val = M) :
    ¬ index B (.high Ls) := fun w => by
  have t := (w s hs).2.1.1.2.2.2.2.2.2.2.1
  rw [h] at t
  have := (t.2.1 c hc).1; rw [hv] at this; exact not_le_big hM this

/-- K5: a threshold in the selector of a stage. -/
example {Ls : Array (Option Frame.LegI)} {s : Frame.LegI} {g : Nums.StageS} {k : ℕ} {x : ℤ} {l r : K5.Node SegMap} (hs : some s ∈ Ls) (hg : g ∈ s.dn.rest) (h : g.sel.root = .fork ⟨k, x, .leaf M⟩ l r) :
    ¬ index B (.high Ls) := fun w => by
  have t := ((w s hs).2.2.2.2.2.2.1 g hg).2.2.2.1.2.2.2.2
  rw [h] at t; exact not_le_big hM t.1.2.2

/-- K6: a sum in a kernel of the strip of a short index. -/
example {s : Frame.ShortI} {K : K6.Kers CellSum} {a b : K6.Tree CellSum} {l r : K3.Tr (K3.Tr ℤ)} {l' r' : K3.Tr ℤ} (h : s.strip.tree = .node K a b) (hK : K.bq.t = .node (.node M l' r') l r) : ¬ index B (.short s) := fun w => by
  have t := w.2.2.2.2.2.2
  rw [h] at t
  have := t.1.2.2.1.2.2.1
  rw [hK] at this; exact not_le_big hM this.1.1

/-! Depths and sizes of arrays that no field says, but that the numbers during an operation depend on. -/

omit hM in
/-- K3: a store with a branch that is longer than its range has bits. All sums in it are 0. -/
example {s : Frame.LegI} {Ls : Array (Option Frame.LegI)} (hs : some s ∈ Ls) (h : s.up.live = ⟨0, 1, .node .nil (.node .nil .nil .nil) .nil⟩) : ¬ index B (.high Ls) := fun w => by
  have t : Nums.cellSum B B s.up.live := (w s hs).2.1.2.1
  rw [h] at t; exact absurd t.2.2.2.2 (by decide)

/-- K4: a tree of an oracle that is too deep, and too many vertices. -/
example {r : Route.Root} (h : (r.snap.tree.depth : ℤ) = M) : ¬ root B r := fun w => by have : (r.snap.tree.depth : ℤ) ≤ B := w.1.2.2.2.2.1; omega

example {r : Route.Root} (h : (r.snap.spots.size : ℤ) = M) : ¬ root B r := fun w => by have : (r.snap.spots.size : ℤ) ≤ B := w.1.2.2.2.2.2; omega

/-- K5: too many sources. K8: too many points in a cut. K9: too many pivots. -/
example {s : Frame.LegI} {Ls : Array (Option Frame.LegI)} {g : Nums.StageS} (hs : some s ∈ Ls) (hg : g ∈ s.dn.rest) (h : (g.sel.base.src.size : ℤ) = M) : ¬ index B (.high Ls) := fun w => by
  have : (g.sel.base.src.size : ℤ) ≤ B := ((w s hs).2.2.2.2.2.2.1 g hg).2.2.2.1.2.2.2.1.1; omega

example {s : Frame.LegI} {Ls : Array (Option Frame.LegI)} (hs : some s ∈ Ls) (h : (s.up.hi.size : ℤ) = M) : ¬ index B (.high Ls) := fun w => by have : (s.up.hi.size : ℤ) ≤ B := (w s hs).2.1.2.2.1.1; omega

example {s : Frame.LegI} {Ls : Array (Option Frame.LegI)} (hs : some s ∈ Ls) (h : (s.piv.size : ℤ) = M) : ¬ index B (.high Ls) := fun w => by have : (s.piv.size : ℤ) ≤ B := (w s hs).1.1; omega

omit hM in
/-- What a cut returns at 0 is at most twice the largest number that it has captured. -/
theorem eye_small (h0 : 0 ≤ B) {p : ℤ → Steps ℤ} (h : Nums.eye B p) : (p 0).val ≤ 2 * B := by
  rcases h with rfl | ⟨F, ⟨a, b, -⟩, rfl⟩ | ⟨X, Y, a, x, y, -, rfl⟩
  · simp only [K9.lowS, Steps.val_bind, Steps.val_pure]; omega
  · have := (abs_le.1 a).2
    simp only [K9.highS, K9.Frame.X, Steps.val_bind, Steps.val_pure]; omega
  · have := (abs_le.1 x).2
    simp only [K8.cutS, Steps.val_bind, Steps.val_pure]
    refine max_le (by simp; omega) (le_trans ?_ (show X ≤ 2 * B by omega))
    split_ifs <;> simp

/-- K6: a number that a cut of a strip has captured. (Two functions with the same values are equal in Lean, so a captured number is noticed if it can be read.) -/
example (h0 : 0 ≤ B) {s : Frame.ShortI} (h : s.strip.q = K9.highS ⟨M, 0, 0⟩) : ¬ index B (.short s) := fun w => by
  have t := eye_small h0 (h ▸ w.2.2.2.2.2.1)
  simp only [K9.highS, K9.Frame.X, K9.Frame.Y, Steps.val_bind, Steps.val_pure] at t; omega

/-- An index that is refused is noticed in the present indices of a version, and in those of a ticket. -/
example {v : Frame.PieceI} {i : ℤ} {G : Piece.TermGeo Frame.ShortI Frame.LegI} (h : (v.g.get i).val = some G) (hG : ¬ index B G) : ¬ ver B v := fun w => hG (table.found w.2.2.2.2 i G h)

example {t : Frame.TicketI} {i : ℤ} {G : Piece.TermGeo Frame.ShortI Frame.LegI} (h : (t.t.g'.get i).val = some G) (hG : ¬ index B G) : ¬ ticket B t := fun w => hG (table.found w.2.2.1 i G h)

/-- Also in the installation of a leaf. -/
example {x : Frame.LeafSt Frame.ShortI Frame.LegI} {i : ℤ} {T : Piece.TermSt} {G : Piece.TermGeo Frame.ShortI Frame.LegI} (h : (x.s.birth.get i).val = some (T, G)) (hG : ¬ index B G) : ¬ leaf B x :=
  fun w => hG (table.found w.2.1.2 i _ h).2

/-- Also if it stands in the tree of the table and no index finds it. -/
example {v : Frame.PieceI} {G : Piece.TermGeo Frame.ShortI Frame.LegI} (h : G ∈ v.g.t.leaves) (hG : ¬ index B G) : ¬ ver B v := fun w => hG (w.2.2.2.2.2.2.2 G h)

end inside

end RangeLIS.BelowHalf.Words
