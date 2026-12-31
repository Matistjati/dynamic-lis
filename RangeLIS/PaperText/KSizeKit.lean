import RangeLIS.PaperText.FSmallMeter
import RangeLIS.PaperText.KSizeWave

/-!
# The operations of the small piece of the text keep the sizes

The same two statements as `kitW_sizes` (`FSmallMeter.lean`), for `pieceT K` in place of the library's piece, and for **any** inner structures `K` with `InnerSized K L A env m`.

* `NameST`: a version of an input after at most `k` changes.  Versions of a piece and tickets are the library's (`VerV`, `TktV`), since they are for all inputs.
* `InnerSized`: what is needed from `K`: the reports of a leg, the numbers in its indices after `k` events (`A k`), and the numbers after a build.  `innerK_sized`: the library's `innerK` has it.
* **`pieceT_sizes`**: installation, event, ticket and change of an input keep the sizes (`Meter`), and the interval that comes back has ends of at most `backN env.n m` (`Waves`).
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below
open RangeLIS.Steps RangeLIS.BelowHalf RangeLIS.BelowHalf.Frame
open RangeLIS.BelowHalf.Route (Kit Vecs Meter Waves Fits)
open RangeLIS.BelowHalf.Route.OfPiece (ink names)
open RangeLIS.BelowHalf.Piece (innerK pieceOps innerK_reports near_entries Near Aged)
open RangeLIS.BelowHalf.Odds (gridN)

variable {σs σl : Type} {K : BelowHalf.Piece.Inner σs σl} {L : σl → Prop} {A : ℕ → BelowHalf.Piece.Inst σs σl → BelowHalf.Piece.Geo σs σl → Prop} {env : Env} {m k : ℕ}

/-- The version of an input with its number in the piece. -/
abbrev NmP := Route.OfPiece.Nm NameT

/-- **A version of an input after at most `k` changes**, of at most `m`: the store and the live maxima (`fits`), its number, `l_i`, the ends of its store, and the rows and first columns of its live maxima (`sites`). -/
structure NameST (n m k : ℕ) (v : NmP) : Prop where
  fits : v.v.After (highN n + (lift n m : ℕ)) (readN n) (coordN n) k
  num : 0 ≤ v.i ∧ v.i < gridN n
  same : v.v.i = v.i
  low : |v.v.lo| ≤ gridN n
  ends : v.v.b.In (gridN n)
  sites : v.v.Sites (coordN n)

/-- The small piece of the text with the profile stores, for an epoch.  It is `kitE (pieceT K) env` (`LOps.lean`), by unfolding. -/
abbrev kitVT (K : BelowHalf.Piece.Inner σs σl) (env : Env) := Route.OfPiece.kit (pieceT K) twinVecs (gridN env.n) (Route.four env.R) env.ws

/-- **What is needed from the inner structures**: `L` holds for the state of a leg, and `A k` for all indices of a piece after at most `k` events. -/
structure InnerSized (K : BelowHalf.Piece.Inner σs σl) (L : σl → Prop) (A : ℕ → BelowHalf.Piece.Inst σs σl → BelowHalf.Piece.Geo σs σl → Prop) (env : Env) (m : ℕ) : Prop where
  reports : BelowHalf.Piece.Reports K (2 * gridN env.n + 1) L
  more : ∀ {k k' s g}, k ≤ k' → A k s g → A k' s g
  edit : ∀ {k s g} (q : BelowHalf.Piece.Spot) z up, A k s g → A (k + 1) s (BelowHalf.Piece.edit K q s g z up).val.1
  build : ∀ {F : Route.Frame} {ins : List (ℤ × Twin)} {Z : List Pt}, Fits (gridN env.n) F Z → ins.length ≤ gridN env.n → (∀ p ∈ ins, |p.1| ≤ gridN env.n ∧ ProfS env.n m p.2) →
    VerV K L A env m 0 ((kitV K env).build F ins Z).val.1

theorem innerK_sized (env : Env) (m : ℕ) : InnerSized innerK (Legs env.n) (Aged (gridN env.n) (gridN env.n)) env m := by
  have b := @ver_new m env
  have e : kitW env = kitV innerK env := by unfold kitW kitL; rfl
  rw [e] at b
  exact ⟨innerK_reports _, fun h a => a.mono h, fun q z up h => (BelowHalf.Piece.edit_aged (q := q) h z up).1, fun h1 h2 h3 => (b h1 h2 h3).1⟩

/-! ### The operations -/

/-- What the kit does is what `pieceT` does, with the readers of the inputs at the birth. -/
theorem kitVT_ops (K : BelowHalf.Piece.Inner σs σl) (env : Env) (g : Route.OfPiece.Ver (BelowHalf.Piece.Inst σs σl) (BelowHalf.Piece.Geo σs σl) Twin)
    (t : Route.OfPiece.Tkt (BelowHalf.Piece.Inst σs σl) (BelowHalf.Piece.Geo σs σl) Twin (BelowHalf.Piece.Ticket σs σl)) (v : NmP) (e : Route.Wave) :
    (((kitVT K env).shift g v e).val.1 = ⟨v.i, (shiftT K g.q (ink twinVecs g.roots) g.s g.g v.v e.up e.lo e.hi).val.1⟩ ∧
      (((kitVT K env).shift g v e).val.2.lo, ((kitVT K env).shift g v e).val.2.hi) = (shiftT K g.q (ink twinVecs g.roots) g.s g.g v.v e.up e.lo e.hi).val.2) ∧
    ((kitVT K env).apply t v).val.1 = ⟨v.i, (ticketT K t.old.q (ink twinVecs t.old.roots) t.old.s t.t v.v).val.1⟩ ∧
      (((kitVT K env).apply t v).val.2.lo, ((kitVT K env).apply t v).val.2.hi) = (ticketT K t.old.q (ink twinVecs t.old.roots) t.old.s t.t v.v).val.2 := ⟨⟨rfl, rfl⟩, rfl, rfl⟩

/-- An event does not depend on the versions of the inputs, so it is the event of the library. -/
theorem kitVT_edit (K : BelowHalf.Piece.Inner σs σl) (env : Env) (g : Route.OfPiece.Ver (BelowHalf.Piece.Inst σs σl) (BelowHalf.Piece.Geo σs σl) Twin) (z : Pt) (up : Bool) :
    (kitVT K env).edit g z up = (kitV K env).edit g z up := rfl

/-- The same for a build, and the first versions of the inputs. -/
theorem kitVT_build (K : BelowHalf.Piece.Inner σs σl) (env : Env) (F : Route.Frame) (ins : List (ℤ × Twin)) (Z : List Pt) :
    let q := { Route.spotOf (gridN env.n) (Route.four env.R) env.ws F 0 with n0 := 0, n1 := (ins.toArray.size : ℤ) - 1 }
    ((kitVT K env).build F ins Z).val.1 = ((kitV K env).build F ins Z).val.1 ∧
      ((kitVT K env).build F ins Z).val.2 = (names (pieceT K) q (ink twinVecs ins.toArray) (BelowHalf.Piece.build K q (ink twinVecs ins.toArray) Z).val.1 0 ins).val := ⟨rfl, rfl⟩

theorem shiftT_same {q : BelowHalf.Piece.Spot} {I : BelowHalf.Piece.Ink} {s : BelowHalf.Piece.Inst σs σl} {g : BelowHalf.Piece.Geo σs σl} {v : NameT} (up : Bool) (c d : ℤ) :
    let v' := (shiftT K q I s g v up c d).val.1; v'.i = v.i ∧ v'.lo = v.lo ∧ v'.b.lo = v.b.lo ∧ v'.b.hi = v.b.hi ∧ v'.b.d = v.b.d := by
  intro v'
  by_cases h : c ≤ d
  · have e : v' = ⟨v.i, v.lo, (v.b.add (v.cold I) c d (BelowHalf.Piece.sign up)).val, v'.t⟩ := by simp only [v', shiftT, h, if_true]; rfl
    rw [e]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · have e : v' = v := by simp only [v', shiftT, h, if_false]; rfl
    rw [e]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem ticketT_same {q : BelowHalf.Piece.Spot} {I : BelowHalf.Piece.Ink} {s : BelowHalf.Piece.Inst σs σl} {t : BelowHalf.Piece.Ticket σs σl} {v : NameT} :
    let v' := (ticketT K q I s t v).val.1; v'.i = v.i ∧ v'.lo = v.lo ∧ v'.b = v.b := by
  intro v'
  have e : v' = ⟨v.i, v.lo, v.b, v'.t⟩ := by
    simp only [v', ticketT, val_bind, val_ite]
    split_ifs <;> rfl
  rw [e]; exact ⟨rfl, rfl, rfl⟩

/-- **A change of an input.** -/
theorem nameT_shift {g : Route.OfPiece.Ver (BelowHalf.Piece.Inst σs σl) (BelowHalf.Piece.Geo σs σl) Twin} {j : ℕ} (hg : VerV K L A env m j g) {v : NmP} (h : NameST env.n m k v) (e : Route.Wave) :
    NameST env.n m (k + 1) ((kitVT K env).shift g v e).val.1 ∧ |((kitVT K env).shift g v e).val.2.lo| ≤ gridN env.n + 1 ∧ |((kitVT K env).shift g v e).val.2.hi| ≤ gridN env.n + 1 := by
  obtain ⟨⟨e1, e2⟩, -⟩ := kitVT_ops K env g ⟨g, ⟨true, g.g, g.g, []⟩, true⟩ v e
  obtain ⟨F, hq, hF⟩ := hg.spot
  have b : |g.q.b| ≤ gridN env.n := by rw [hq]; exact hF.2.2.2.1
  obtain ⟨w1, w2⟩ := shift_closeT (K := K) (I := ink twinVecs g.roots) (s := g.s) (g := g.g) h.low b e.up e.lo e.hi
  rw [← e2] at w1 w2
  refine ⟨?_, w1, w2⟩
  rw [e1]
  obtain ⟨a1, a2, a3, a4, a5⟩ := shiftT_same (K := K) (q := g.q) (I := ink twinVecs g.roots) (s := g.s) (g := g.g) (v := v.v) e.up e.lo e.hi
  refine ⟨shift_sizeT hg.small h.fits _ e.up e.lo e.hi, h.num, a1.trans h.same, ?_, ?_, shift_sitesT hg.near h.sites _ e.up e.lo e.hi⟩
  · dsimp only; rw [a2]; exact h.low
  · dsimp only; unfold Store.Vec.In; rw [a3, a4, a5]; exact h.ends

/-- **A ticket at an input.** -/
theorem nameT_apply {t : Route.OfPiece.Tkt (BelowHalf.Piece.Inst σs σl) (BelowHalf.Piece.Geo σs σl) Twin (BelowHalf.Piece.Ticket σs σl)} {j : ℕ} (ht : TktV K L A env m j t) {v : NmP} (h : NameST env.n m k v) :
    NameST env.n m (k + 1) ((kitVT K env).apply t v).val.1 ∧
    |((kitVT K env).apply t v).val.2.lo| ≤ BelowHalf.Piece.cap (highN env.n + (lift env.n m : ℕ)) (readN env.n) (coordN env.n) + 5 * k + 3 ∧
    |((kitVT K env).apply t v).val.2.hi| ≤ BelowHalf.Piece.cap (highN env.n + (lift env.n m : ℕ)) (readN env.n) (coordN env.n) + 5 * k + 3 := by
  obtain ⟨-, e1, e2⟩ := kitVT_ops K env t.old t v .none
  obtain ⟨w1, w2⟩ := apply_closeT ht.old.small ht.old.near (readN_pos env.n) h.fits h.sites t.t fun x hx => ⟨ht.near x hx, ht.held.term x hx⟩
  rw [← e2] at w1 w2
  refine ⟨?_, w1, w2⟩
  rw [e1]
  obtain ⟨a1, a2, a3⟩ := ticketT_same (K := K) (q := t.old.q) (I := ink twinVecs t.old.roots) (s := t.old.s) (t := t.t) (v := v.v)
  refine ⟨apply_sizeT ht.old.small h.fits _ ht.near, h.num, a1.trans h.same, ?_, ?_, apply_sitesT ht.old.near h.sites _ ht.held.term⟩
  · dsimp only; rw [a2]; exact h.low
  · dsimp only; rw [a3]; exact h.ends

/-- The first versions of the inputs. -/
theorem namesT_first {n : ℕ} {q : BelowHalf.Piece.Spot} {R : Array (ℤ × Twin)} {s : BelowHalf.Piece.Inst σs σl} (hS : Near (coordN n) s) (hq : |q.b| ≤ gridN n) (hR : ∀ p ∈ R, |p.1| ≤ gridN n) :
    ∀ (is : List (ℤ × Twin)) (i : ℕ), i + is.length ≤ gridN n → ∀ v ∈ (names (pieceT K) q (ink twinVecs R) s i is).val, NameST n m 0 v
  | [], i, _, v, h => by simp [names] at h
  | p :: is, i, hi, v, h => by
    rw [List.length_cons] at hi
    have low : |((ink twinVecs R).low i).val| ≤ gridN n := by
      simp only [ink, Route.OfPiece.lowS, val_bind]
      cases hr : R[(i : ℤ).toNat]? with
      | none => simp
      | some p => exact hR p (Array.mem_of_getElem? hr)
    simp only [names, val_bind, val_pure, List.mem_cons] at h
    rcases h with rfl | h
    · refine ⟨⟨Store.Vec.start_size _ _ (by simp), fun i N h => by simp [pieceT, nameT, Store.Table.start, Store.Table.get, Store.Arr.look] at h⟩, ⟨by positivity, by dsimp only; omega⟩, rfl, low, BelowHalf.Piece.vec_in low hq, ?_⟩
      exact name_sitesT hS (by unfold coordN; rw [abs_le]; omega)
    · exact namesT_first hS hq hR is (i + 1) (by omega) v h

/-! ### All operations -/

/-- **The operations of the small piece of the text keep the sizes**: the form of `kitW_sizes`, for any inner structures. -/
theorem pieceT_sizes (hK : InnerSized K L A env m) : Meter (kitVT K env) (ProfS env.n) (NameST env.n m) (VerV K L A env m) (TktV K L A env m) (gridN env.n) (gridN env.n) m ∧
    ∀ k ≤ m, Waves (kitVT K env) (NameST env.n m) (VerV K L A env m) (TktV K L A env m) (backN env.n m) k := by
  refine ⟨{
    moreP := fun h r => r.more h
    moreN := fun h v => { v with fits := ⟨v.fits.b.mono (by omega) (by omega), fun i N e => (v.fits.t i N e).mono h⟩ }
    moreG := fun h g => { g with aged := hK.more h g.aged }
    moreT := fun h t => ⟨{ t.old with aged := hK.more h t.old.aged }, t.near, t.held, hK.more h t.before, hK.more h t.after⟩
    fix := fun e h => profs_fix h e
    shift := fun e hg hv => (nameT_shift hg hv e).1
    apply := fun ht hv => (nameT_apply ht hv).1
    edit := fun z up h => by rw [kitVT_edit]; exact ver_edit (A := A) hK.reports hK.more hK.edit h z up
    build := fun F ins Z hF hl hi => ?_ }, fun k hk => ?_⟩
  · obtain ⟨e1, e2⟩ := kitVT_build K env F ins Z
    have b := hK.build hF hl hi
    rw [e1, e2]
    exact ⟨b, namesT_first b.near hF.2.2.2.1 (fun p hp => (hi p (by simpa using hp)).1) ins 0 (by simpa using hl)⟩
  have r := readN_pos env.n
  have l : (m : ℤ) ≤ (lift env.n m : ℕ) := by unfold lift; push_cast; omega
  have c : (gridN env.n : ℤ) + 1 ≤ backN env.n m ∧ 1 ≤ backN env.n m := by
    unfold backN waveN BelowHalf.Piece.cap Sel.Seed.bound coordN; omega
  refine ⟨c.2, fun e hg hv => ?_, fun ht hv => ?_⟩
  · obtain ⟨-, a, b⟩ := nameT_shift hg hv e
    exact ⟨a.trans c.1, b.trans c.1⟩
  · obtain ⟨-, a, b⟩ := nameT_apply ht hv
    exact ⟨a.trans (by unfold backN waveN; omega), b.trans (by unfold backN waveN; omega)⟩

/-- **The small pieces of the text**, with the inner structures of the library. -/
theorem pieceT_innerK_sizes (env : Env) (m : ℕ) : Meter (kitVT innerK env) (ProfS env.n) (NameST env.n m) (VerS env m) (TktS env m) (gridN env.n) (gridN env.n) m ∧
    ∀ k ≤ m, Waves (kitVT innerK env) (NameST env.n m) (VerS env m) (TktS env m) (backN env.n m) k := pieceT_sizes (innerK_sized env m)

end RangeLIS.PaperText.Below
