import RangeLIS.PaperText.LSizeInside
import RangeLIS.PaperText.LSmallTerm
import RangeLIS.PaperText.LFinal
import RangeLIS.PaperText.UKit

/-!
# The operations of the small pieces `kitU` keep the sizes

The small pieces of the outer rectangles for a free number `S` (`kitU smallT env`: at most `S²` slots, `P = V = S`).  `countsT` (`LSmallClose.lean`) is the same for `R⁴` in the place of `S`; the number is only stored in the frame of a
piece, so the proofs are those of `KSizeKit.lean` and of `ver_newI` (`LSizeInside.lean`), with a free number `t`.

* `VerF K L A n t ws m k g`: a version of a piece after at most `k ≤ m` events (the library's `VerV`, with `t`), `TktF`: a ticket.
* `VerU env m k`, `TktU env m k`: for the structures `innerT` and `t = env.R`.
* **`countsU`**: installation, event, ticket and change of an input keep them (`Meter`), and the intervals that come back have small ends (`Waves`).  For any inputs, points, events and random numbers.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.PaperText.Below.Trade
open RangeLIS.Steps RangeLIS.BelowHalf RangeLIS.BelowHalf.Frame RangeLIS.PaperText.Below.All
open RangeLIS.BelowHalf.Route (Kit Meter Waves Fits)
open RangeLIS.BelowHalf.Route.OfPiece (ink names wtS)
open RangeLIS.BelowHalf.Piece (Near Held TicketIn Aged)
open RangeLIS.BelowHalf.Odds (gridN)

section any
variable {σs σl : Type}

/-- **A version of a small piece after at most `k` events**, with the number `t` for `S`. -/
structure VerF (K : BelowHalf.Piece.Inner σs σl) (L : σl → Prop) (A : ℕ → BelowHalf.Piece.Inst σs σl → BelowHalf.Piece.Geo σs σl → Prop) (n t : ℕ) (ws : List ℕ) (m k : ℕ)
    (g : Route.OfPiece.Ver (BelowHalf.Piece.Inst σs σl) (BelowHalf.Piece.Geo σs σl) Twin) : Prop where
  small : BelowHalf.Piece.Small K g.q (ink twinVecs g.roots) g.s (highN n + (lift n m : ℕ)) (readN n) (coordN n)
  spot : ∃ F, g.q = Route.spotOf (gridN n) t ws F g.roots.size ∧ Fits (gridN n) F g.Z₀
  size : g.roots.size ≤ gridN n
  roots : ∀ p ∈ g.roots, |p.1| ≤ gridN n ∧ ProfS n m p.2
  near : Near (coordN n) g.s
  held : Held L (coordN n) g.s g.g
  cols : g.q.n = gridN n
  aged : A k g.s g.g

/-- **A ticket** that leads to a version after at most `k` events. -/
structure TktF (K : BelowHalf.Piece.Inner σs σl) (L : σl → Prop) (A : ℕ → BelowHalf.Piece.Inst σs σl → BelowHalf.Piece.Geo σs σl → Prop) (n t : ℕ) (ws : List ℕ) (m k : ℕ)
    (u : Route.OfPiece.Tkt (BelowHalf.Piece.Inst σs σl) (BelowHalf.Piece.Geo σs σl) Twin (BelowHalf.Piece.Ticket σs σl)) : Prop where
  old : VerF K L A n t ws m k u.old
  near : ∀ x ∈ u.t.ts, x.1.term.Near (coordN n)
  held : TicketIn L (coordN n) u.old.s (gridN n) u.t
  before : A k u.old.s u.t.g
  after : A k u.old.s u.t.g'

variable {K : BelowHalf.Piece.Inner σs σl} {L : σl → Prop} {A : ℕ → BelowHalf.Piece.Inst σs σl → BelowHalf.Piece.Geo σs σl → Prop} {n t m k : ℕ} {ws : List ℕ}

/-! ### What the operations do, by unfolding for any `K` -/

theorem kitF_ops (K : BelowHalf.Piece.Inner σs σl) (n t : ℕ) (ws : List ℕ) (g : Route.OfPiece.Ver (BelowHalf.Piece.Inst σs σl) (BelowHalf.Piece.Geo σs σl) Twin)
    (u : Route.OfPiece.Tkt (BelowHalf.Piece.Inst σs σl) (BelowHalf.Piece.Geo σs σl) Twin (BelowHalf.Piece.Ticket σs σl)) (v : NmP) (e : Route.Wave) :
    (((kitG (pieceT K) n t ws).shift g v e).val.1 = ⟨v.i, (shiftT K g.q (ink twinVecs g.roots) g.s g.g v.v e.up e.lo e.hi).val.1⟩ ∧
      (((kitG (pieceT K) n t ws).shift g v e).val.2.lo, ((kitG (pieceT K) n t ws).shift g v e).val.2.hi) = (shiftT K g.q (ink twinVecs g.roots) g.s g.g v.v e.up e.lo e.hi).val.2) ∧
    ((kitG (pieceT K) n t ws).apply u v).val.1 = ⟨v.i, (ticketT K u.old.q (ink twinVecs u.old.roots) u.old.s u.t v.v).val.1⟩ ∧
      (((kitG (pieceT K) n t ws).apply u v).val.2.lo, ((kitG (pieceT K) n t ws).apply u v).val.2.hi) = (ticketT K u.old.q (ink twinVecs u.old.roots) u.old.s u.t v.v).val.2 := ⟨⟨rfl, rfl⟩, rfl, rfl⟩

theorem kitF_edit (K : BelowHalf.Piece.Inner σs σl) (n t : ℕ) (ws : List ℕ) (g : Route.OfPiece.Ver (BelowHalf.Piece.Inst σs σl) (BelowHalf.Piece.Geo σs σl) Twin) (z : Pt) (up : Bool) :
    let q := (BelowHalf.Piece.edit K g.q g.s g.g z up).val
    ((kitG (pieceT K) n t ws).edit g z up).val.1 = ⟨g.q, g.Z₀, g.roots, g.s, q.1⟩ ∧ ((kitG (pieceT K) n t ws).edit g z up).val.2.old = g ∧ ((kitG (pieceT K) n t ws).edit g z up).val.2.t = q.2 := ⟨rfl, rfl, rfl⟩

theorem kitF_build (K : BelowHalf.Piece.Inner σs σl) (n t : ℕ) (ws : List ℕ) (F : Route.Frame) (ins : List (ℤ × Twin)) (Z : List Pt) :
    let q := { Route.spotOf n t ws F 0 with n0 := 0, n1 := (ins.toArray.size : ℤ) - 1 }
    let r := (BelowHalf.Piece.build K q (ink twinVecs ins.toArray) Z).val
    ((kitG (pieceT K) n t ws).build F ins Z).val.1 = ⟨q, Z, ins.toArray, r.1, r.2⟩ ∧ ((kitG (pieceT K) n t ws).build F ins Z).val.2 = (names (pieceT K) q (ink twinVecs ins.toArray) r.1 0 ins).val := ⟨rfl, rfl⟩

/-! ### Event, change of an input, ticket -/

/-- **An event at a small piece**: the new version and the ticket. -/
theorem verF_edit (hK : BelowHalf.Piece.Reports K (2 * gridN n + 1) L) (hm : ∀ {k k' s g}, k ≤ k' → A k s g → A k' s g) (hA : ∀ {k s g} (q : BelowHalf.Piece.Spot) z up, A k s g → A (k + 1) s (BelowHalf.Piece.edit K q s g z up).val.1)
    {g : Route.OfPiece.Ver (BelowHalf.Piece.Inst σs σl) (BelowHalf.Piece.Geo σs σl) Twin} (h : VerF K L A n t ws m k g) (z : Pt) (up : Bool) :
    VerF K L A n t ws m (k + 1) ((kitG (pieceT K) (gridN n) t ws).edit g z up).val.1 ∧ TktF K L A n t ws m (k + 1) ((kitG (pieceT K) (gridN n) t ws).edit g z up).val.2 := by
  obtain ⟨e1, e2, e3⟩ := kitF_edit K (gridN n) t ws g z up
  obtain ⟨a, b⟩ := BelowHalf.Piece.edit_held (K := K) (q := g.q) hK (by unfold coordN; push_cast; omega) h.near h.held z up
  have c1 := hA g.q z up h.aged
  have c2 : (BelowHalf.Piece.edit K g.q g.s g.g z up).val.2.g = g.g ∧ (BelowHalf.Piece.edit K g.q g.s g.g z up).val.2.g' = (BelowHalf.Piece.edit K g.q g.s g.g z up).val.1 := by
    simp only [BelowHalf.Piece.edit, val_bind, val_pure]; exact ⟨trivial, trivial⟩
  rw [h.cols] at b
  have h' := hm (Nat.le_succ k) h.aged
  have old : VerF K L A n t ws m (k + 1) g := { h with aged := h' }
  rw [e1]
  refine ⟨⟨h.small, h.spot, h.size, h.roots, h.near, a, h.cols, c1⟩, ⟨e2 ▸ old, fun x hx => ?_, ?_, ?_, ?_⟩⟩
  · rw [e3] at hx
    have := BelowHalf.Piece.editAll_sub (K := K) (q := g.q) (s := g.s) (g := g.g) z up _ _ x hx
    exact h.small.term _ (BelowHalf.Piece.near_entries z.2 g.s.p _ (by simp only [incidentS, val_bind, val_filterL] at this; exact List.mem_of_mem_filter this))
  · rw [e2, e3]; exact b
  · rw [e2, e3, c2.1]; exact h'
  · rw [e2, e3, c2.2]; exact c1

/-- **A change of an input.** -/
theorem nameF_shift {g : Route.OfPiece.Ver (BelowHalf.Piece.Inst σs σl) (BelowHalf.Piece.Geo σs σl) Twin} {j : ℕ} (hg : VerF K L A n t ws m j g) {v : NmP} (h : NameST n m k v) (e : Route.Wave) :
    NameST n m (k + 1) ((kitG (pieceT K) (gridN n) t ws).shift g v e).val.1 ∧ |((kitG (pieceT K) (gridN n) t ws).shift g v e).val.2.lo| ≤ gridN n + 1 ∧
      |((kitG (pieceT K) (gridN n) t ws).shift g v e).val.2.hi| ≤ gridN n + 1 := by
  obtain ⟨⟨e1, e2⟩, -⟩ := kitF_ops K (gridN n) t ws g ⟨g, ⟨true, g.g, g.g, []⟩, true⟩ v e
  obtain ⟨F, hq, hF⟩ := hg.spot
  have b : |g.q.b| ≤ gridN n := by rw [hq]; exact hF.2.2.2.1
  obtain ⟨w1, w2⟩ := shift_closeT (K := K) (I := ink twinVecs g.roots) (s := g.s) (g := g.g) h.low b e.up e.lo e.hi
  rw [← e2] at w1 w2
  refine ⟨?_, w1, w2⟩
  rw [e1]
  obtain ⟨a1, a2, a3, a4, a5⟩ := shiftT_same (K := K) (q := g.q) (I := ink twinVecs g.roots) (s := g.s) (g := g.g) (v := v.v) e.up e.lo e.hi
  refine ⟨shift_sizeT hg.small h.fits _ e.up e.lo e.hi, h.num, a1.trans h.same, ?_, ?_, shift_sitesT hg.near h.sites _ e.up e.lo e.hi⟩
  · dsimp only; rw [a2]; exact h.low
  · dsimp only; unfold Store.Vec.In; rw [a3, a4, a5]; exact h.ends

/-- **A ticket at an input.** -/
theorem nameF_apply {u : Route.OfPiece.Tkt (BelowHalf.Piece.Inst σs σl) (BelowHalf.Piece.Geo σs σl) Twin (BelowHalf.Piece.Ticket σs σl)} {j : ℕ} (hu : TktF K L A n t ws m j u) {v : NmP} (h : NameST n m k v) :
    NameST n m (k + 1) ((kitG (pieceT K) (gridN n) t ws).apply u v).val.1 ∧
    |((kitG (pieceT K) (gridN n) t ws).apply u v).val.2.lo| ≤ BelowHalf.Piece.cap (highN n + (lift n m : ℕ)) (readN n) (coordN n) + 5 * k + 3 ∧
    |((kitG (pieceT K) (gridN n) t ws).apply u v).val.2.hi| ≤ BelowHalf.Piece.cap (highN n + (lift n m : ℕ)) (readN n) (coordN n) + 5 * k + 3 := by
  obtain ⟨-, e1, e2⟩ := kitF_ops K (gridN n) t ws u.old u v .none
  obtain ⟨w1, w2⟩ := apply_closeT hu.old.small hu.old.near (readN_pos n) h.fits h.sites u.t fun x hx => ⟨hu.near x hx, hu.held.term x hx⟩
  rw [← e2] at w1 w2
  refine ⟨?_, w1, w2⟩
  rw [e1]
  obtain ⟨a1, a2, a3⟩ := ticketT_same (K := K) (q := u.old.q) (I := ink twinVecs u.old.roots) (s := u.old.s) (t := u.t) (v := v.v)
  refine ⟨apply_sizeT hu.old.small h.fits _ hu.near, h.num, a1.trans h.same, ?_, ?_, apply_sitesT hu.old.near h.sites _ hu.held.term⟩
  · dsimp only; rw [a2]; exact h.low
  · dsimp only; rw [a3]; exact h.ends

/-- **All operations**, for any structures `K` that keep the sizes; `hB` is the installation. -/
theorem kitF_sizes (hK : BelowHalf.Piece.Reports K (2 * gridN n + 1) L) (hm : ∀ {k k' s g}, k ≤ k' → A k s g → A k' s g) (hA : ∀ {k s g} (q : BelowHalf.Piece.Spot) z up, A k s g → A (k + 1) s (BelowHalf.Piece.edit K q s g z up).val.1)
    (hB : ∀ {F : Route.Frame} {ins : List (ℤ × Twin)} {Z : List Pt}, Fits (gridN n) F Z → ins.length ≤ gridN n → (∀ p ∈ ins, |p.1| ≤ gridN n ∧ ProfS n m p.2) → VerF K L A n t ws m 0 ((kitG (pieceT K) (gridN n) t ws).build F ins Z).val.1) :
    Meter (kitG (pieceT K) (gridN n) t ws) (ProfS n) (NameST n m) (VerF K L A n t ws m) (TktF K L A n t ws m) (gridN n) (gridN n) m ∧
      ∀ k ≤ m, Waves (kitG (pieceT K) (gridN n) t ws) (NameST n m) (VerF K L A n t ws m) (TktF K L A n t ws m) (backN n m) k := by
  refine ⟨{
    moreP := fun h r => r.more h
    moreN := fun h v => { v with fits := ⟨v.fits.b.mono (by omega) (by omega), fun i N e => (v.fits.t i N e).mono h⟩ }
    moreG := fun h g => { g with aged := hm h g.aged }
    moreT := fun h t => ⟨{ t.old with aged := hm h t.old.aged }, t.near, t.held, hm h t.before, hm h t.after⟩
    fix := fun e h => profs_fix h e
    shift := fun e hg hv => (nameF_shift hg hv e).1
    apply := fun ht hv => (nameF_apply ht hv).1
    edit := fun z up h => verF_edit (A := A) hK hm hA h z up
    build := fun F ins Z hF hl hi => ?_ }, fun k hk => ?_⟩
  · have b := hB hF hl hi
    obtain ⟨e1, e2⟩ := kitF_build K (gridN n) t ws F ins Z
    rw [e1] at b ⊢
    rw [e2]
    exact ⟨b, namesT_first b.near hF.2.2.2.1 (fun p hp => (hi p (by simpa using hp)).1) ins 0 (by simpa using hl)⟩
  have r := readN_pos n
  have l : (m : ℤ) ≤ (lift n m : ℕ) := by unfold lift; push_cast; omega
  have c : (gridN n : ℤ) + 1 ≤ backN n m ∧ 1 ≤ backN n m := by
    unfold backN waveN BelowHalf.Piece.cap Sel.Seed.bound coordN; omega
  refine ⟨c.2, fun e hg hv => ?_, fun ht hv => ?_⟩
  · obtain ⟨-, a, b⟩ := nameF_shift hg hv e
    exact ⟨a.trans c.1, b.trans c.1⟩
  · obtain ⟨-, a, b⟩ := nameF_apply ht hv
    exact ⟨a.trans (by unfold backN waveN; omega), b.trans (by unfold backN waveN; omega)⟩

end any

/-! ### The structures of the text -/

variable {n t m : ℕ} {ws : List ℕ}

/-- **A small piece is built**, with `innerT`; the proof of `ver_newI`. -/
theorem verF_new {F : Route.Frame} {ins : List (ℤ × Twin)} {Z : List Pt} (hF : Fits (gridN n) F Z) (hl : ins.length ≤ gridN n) (hi : ∀ p ∈ ins, |p.1| ≤ gridN n ∧ ProfS n m p.2) :
    VerF innerT (Legs n) (Aged (gridN n) (gridN n)) n t ws m 0 ((kitG (pieceT innerT) (gridN n) t ws).build F ins Z).val.1 := by
  obtain ⟨e1, -⟩ := kitF_build innerT (gridN n) t ws F ins Z
  rw [e1]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hF
  have len : Z.length ≤ 2 * gridN n + 1 := by have := h5.length; omega
  have mem : ∀ p ∈ ins.toArray, p ∈ ins := fun p h => by simpa using h
  have pt : ∀ z ∈ Z, |z.1| ≤ 2 * (gridN n : ℤ) + 2 ∧ |z.2| ≤ gridN n := fun z hz => by
    obtain ⟨a, b, c⟩ := h5.2 z hz; exact ⟨by rw [abs_le]; omega, c⟩
  set q : BelowHalf.Piece.Spot := { Route.spotOf (gridN n) t ws F 0 with n0 := 0, n1 := (ins.toArray.size : ℤ) - 1 } with hq
  have qx : |q.x₁ - q.x₀| ≤ (2 * gridN n : ℕ) := by change |F.x₁ - F.x₀| ≤ _; rw [abs_le]; push_cast; omega
  have near : Near (coordN n) (BelowHalf.Piece.build innerT q (ink twinVecs ins.toArray) Z).val.1 :=
    BelowHalf.Piece.build_near innerT q _ h3 h4 pt len (by change |(0 : ℤ)| ≤ _; simp; omega) (by change |(ins.toArray.size : ℤ) - 1| ≤ _; rw [List.size_toArray, abs_le]; omega)
  obtain ⟨s1, s2⟩ := Piece.OfText.build_smallI q (ink twinVecs ins.toArray) qx h3 h4 (fun z hz => (pt z hz).2) len
  refine ⟨⟨fun i t => ?_, s1, fun e he => (s2 e he).1⟩, ⟨F, rfl, h1, h2, h3, h4, h5, h6⟩, by simpa using hl, fun p hp => hi p (mem p hp), near, ?_, rfl, ?_⟩
  · rw [lift_eq]
    change |(wtS twinVecs ins.toArray i t).val| ≤ _
    simp only [wtS, val_bind, List.getElem?_toArray]
    cases hr : ins[i.toNat]? with
    | none => simp only [val_pure, abs_zero]; omega
    | some p => exact profs_rd (hi p (List.mem_of_getElem? hr)).2 t
  · exact BelowHalf.Piece.build_held (Piece.OfText.reportsI _) le_rfl q _ h3 h4 (fun z hz => (pt z hz).2) len
  · exact Piece.OfText.build_agedI (H := gridN n) q (ink twinVecs ins.toArray) (by change |F.x₀| ≤ _; rw [abs_le]; omega) (by refine qx.trans ?_; push_cast; omega) h3 h4 pt len

/-- A version of a small piece of an outer rectangle after at most `k` events, of at most `m`. -/
abbrev VerU (env : Env) (m k : ℕ) (g : VerT) : Prop := VerF innerT (Legs env.n) (Aged (gridN env.n) (gridN env.n)) env.n env.R env.ws m k g

/-- A ticket. -/
abbrev TktU (env : Env) (m k : ℕ) (u : TktT) : Prop := TktF innerT (Legs env.n) (Aged (gridN env.n) (gridN env.n)) env.n env.R env.ws m k u

/-- `Counts` (`LSmallTerm.lean`), for `kitU`. -/
structure CountsU {ι γ τ ν : Type} (O : BelowHalf.Piece.PieceOps ι γ τ ν) (env : Env) (m : ℕ) (N : ℕ → NmO ν → Prop) (G : ℕ → VerO ι γ → Prop) (T : ℕ → TktO ι γ τ → Prop) : Prop where
  meter : Meter (kitU O env) (ProfS env.n) N G T (gridN env.n) (gridN env.n) m
  waves : ∀ k ≤ m, Waves (kitU O env) N G T (backN env.n m) k

/-- **The small pieces of the outer rectangles keep the sizes.** -/
theorem countsU (env : Env) (m : ℕ) : CountsU smallT env m (NameST env.n m) (VerU env m) (TktU env m) :=
  let h := kitF_sizes (K := innerT) (L := Legs env.n) (A := Aged (gridN env.n) (gridN env.n)) (t := env.R) (ws := env.ws) (Piece.OfText.reportsI _) (fun h a => a.mono h) (fun q z up h => (Piece.OfText.edit_agedI (q := q) h z up).1) (fun h1 h2 h3 => verF_new (m := m) h1 h2 h3)
  ⟨h.1, h.2⟩

end RangeLIS.PaperText.Below.Trade
