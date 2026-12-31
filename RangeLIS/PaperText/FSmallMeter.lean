import RangeLIS.PaperText.FSmallKit

/-!
# The operations of a small piece of `textS` keep the sizes

**`text_meter`**: installation, event, ticket, change of an input.  **`text_waves`**: the interval that comes back.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below
open RangeLIS.Steps RangeLIS.BelowHalf RangeLIS.BelowHalf.Frame
open RangeLIS.BelowHalf.Route (Kit Vecs Meter Waves Fits)
open RangeLIS.BelowHalf.Route.OfPiece (NameQ ink shift_q apply_q)
open RangeLIS.BelowHalf.Piece (innerK pieceOps innerK_reports near_entries)
open RangeLIS.BelowHalf.Odds (gridN)

variable {σs σl : Type} {K : BelowHalf.Piece.Inner σs σl} {L : σl → Prop} {A : ℕ → BelowHalf.Piece.Inst σs σl → BelowHalf.Piece.Geo σs σl → Prop} {env : Env} {m k : ℕ}

/-- `kitW` with other insides of the indices. -/
abbrev kitV (K : BelowHalf.Piece.Inner σs σl) (env : Env) := Route.OfPiece.kit (pieceOps K) twinVecs (gridN env.n) (Route.four env.R) env.ws

theorem kitV_ops (K : BelowHalf.Piece.Inner σs σl) (env : Env) (g : Route.OfPiece.Ver (BelowHalf.Piece.Inst σs σl) (BelowHalf.Piece.Geo σs σl) Twin)
    (t : Route.OfPiece.Tkt (BelowHalf.Piece.Inst σs σl) (BelowHalf.Piece.Geo σs σl) Twin (BelowHalf.Piece.Ticket σs σl)) (v : NmT) (e : Route.Wave) (z : Pt) (up : Bool) :
    let q := (BelowHalf.Piece.edit K g.q g.s g.g z up).val
    (((kitV K env).shift g v e).val.1 = ⟨v.i, (BelowHalf.Piece.shift K g.q (ink twinVecs g.roots) g.s g.g v.v e.up e.lo e.hi).val.1⟩ ∧
      (((kitV K env).shift g v e).val.2.lo, ((kitV K env).shift g v e).val.2.hi) = (BelowHalf.Piece.shift K g.q (ink twinVecs g.roots) g.s g.g v.v e.up e.lo e.hi).val.2) ∧
    (((kitV K env).apply t v).val.1 = ⟨v.i, (BelowHalf.Piece.apply K t.old.q (ink twinVecs t.old.roots) t.old.s t.t v.v).val.1⟩ ∧
      (((kitV K env).apply t v).val.2.lo, ((kitV K env).apply t v).val.2.hi) = (BelowHalf.Piece.apply K t.old.q (ink twinVecs t.old.roots) t.old.s t.t v.v).val.2) ∧
    ((kitV K env).edit g z up).val.1 = ⟨g.q, g.Z₀, g.roots, g.s, q.1⟩ ∧ ((kitV K env).edit g z up).val.2.old = g ∧ ((kitV K env).edit g z up).val.2.t = q.2 := ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩

/-- **An event at a small piece**: the new version and the ticket. -/
theorem ver_edit (hK : BelowHalf.Piece.Reports K (2 * gridN env.n + 1) L) (hm : ∀ {k k' s g}, k ≤ k' → A k s g → A k' s g) (hA : ∀ {k s g} (q : BelowHalf.Piece.Spot) z up, A k s g → A (k + 1) s (BelowHalf.Piece.edit K q s g z up).val.1)
    {g : Route.OfPiece.Ver (BelowHalf.Piece.Inst σs σl) (BelowHalf.Piece.Geo σs σl) Twin} (h : VerV K L A env m k g) (z : Pt) (up : Bool) : VerV K L A env m (k + 1) ((kitV K env).edit g z up).val.1 ∧ TktV K L A env m (k + 1) ((kitV K env).edit g z up).val.2 := by
  obtain ⟨-, -, e1, e2, e3⟩ := kitV_ops K env g ((kitV K env).edit g z up).val.2 ⟨0, 0, 0, ⟨0, 0, 0, .cold⟩, ⟨0, 0, 0, .nil⟩⟩ .none z up
  obtain ⟨a, b⟩ := BelowHalf.Piece.edit_held (K := K) (q := g.q) hK (by unfold coordN; push_cast; omega) h.near h.held z up
  have c1 := hA g.q z up h.aged
  have c2 : (BelowHalf.Piece.edit K g.q g.s g.g z up).val.2.g = g.g ∧ (BelowHalf.Piece.edit K g.q g.s g.g z up).val.2.g' = (BelowHalf.Piece.edit K g.q g.s g.g z up).val.1 := by
    simp only [BelowHalf.Piece.edit, val_bind, val_pure]; exact ⟨trivial, trivial⟩
  rw [h.cols] at b
  have h' := hm (Nat.le_succ k) h.aged
  have old : VerV K L A env m (k + 1) g := { h with aged := h' }
  rw [e1]
  refine ⟨⟨h.small, h.spot, h.size, h.roots, h.near, a, h.cols, c1⟩, ⟨e2 ▸ old, fun x hx => ?_, ?_, ?_, ?_⟩⟩
  · rw [e3] at hx
    have := BelowHalf.Piece.editAll_sub (K := K) (q := g.q) (s := g.s) (g := g.g) z up _ _ x hx
    exact h.small.term _ (near_entries z.2 g.s.p _ (by simp only [incidentS, val_bind, val_filterL] at this; exact List.mem_of_mem_filter this))
  · rw [e2, e3]; exact b
  · rw [e2, e3, c2.1]; exact h'
  · rw [e2, e3, c2.2]; exact c1

/-- **A change of an input.** -/
theorem name_shift {g : Route.OfPiece.Ver (BelowHalf.Piece.Inst σs σl) (BelowHalf.Piece.Geo σs σl) Twin} {j : ℕ} (hg : VerV K L A env m j g) {v : NmT} (hv : NameS env.n m k v) (e : Route.Wave) :
    NameS env.n m (k + 1) ((kitV K env).shift g v e).val.1 ∧ |((kitV K env).shift g v e).val.2.lo| ≤ gridN env.n + 1 ∧ |((kitV K env).shift g v e).val.2.hi| ≤ gridN env.n + 1 := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := hv
  obtain ⟨⟨e1, e2⟩, -⟩ := kitV_ops K env g ⟨g, ⟨true, g.g, g.g, []⟩, true⟩ v e (0, 0) true
  obtain ⟨F, hq, hF⟩ := hg.spot
  have b : |g.q.b| ≤ gridN env.n := by rw [hq]; exact hF.2.2.2.1
  obtain ⟨w1, w2⟩ := BelowHalf.Piece.shift_close (K := K) (I := ink twinVecs g.roots) (s := g.s) (g := g.g) h2.low b e.up e.lo e.hi
  rw [← e2] at w1 w2
  refine ⟨?_, w1, w2⟩
  rw [e1]
  obtain ⟨a1, a2, a3, a4, a5⟩ := shift_q (K := K) (q := g.q) (I := ink twinVecs g.roots) (s := g.s) (g := g.g) (v := v.v) e.up e.lo e.hi
  refine ⟨⟨BelowHalf.Piece.shift_size hg.small h1 _ e.up e.lo e.hi, h2.num, a1.trans h2.same, ?_, ?_⟩, BelowHalf.Piece.shift_sites hg.near h3 _ e.up e.lo e.hi⟩
  · dsimp only; rw [a2]; exact h2.low
  · dsimp only; unfold Store.Vec.In; rw [a3, a4, a5]; exact h2.ends

/-- **A ticket at an input.** -/
theorem name_apply {t : Route.OfPiece.Tkt (BelowHalf.Piece.Inst σs σl) (BelowHalf.Piece.Geo σs σl) Twin (BelowHalf.Piece.Ticket σs σl)} {j : ℕ} (ht : TktV K L A env m j t) {v : NmT} (hv : NameS env.n m k v) : NameS env.n m (k + 1) ((kitV K env).apply t v).val.1 ∧
    |((kitV K env).apply t v).val.2.lo| ≤ BelowHalf.Piece.cap (highN env.n + (lift env.n m : ℕ)) (readN env.n) (coordN env.n) + 5 * k + 3 ∧
    |((kitV K env).apply t v).val.2.hi| ≤ BelowHalf.Piece.cap (highN env.n + (lift env.n m : ℕ)) (readN env.n) (coordN env.n) + 5 * k + 3 := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := hv
  obtain ⟨-, ⟨e1, e2⟩, -⟩ := kitV_ops K env t.old t v .none (0, 0) true
  obtain ⟨w1, w2⟩ := BelowHalf.Piece.apply_close ht.old.small ht.old.near (readN_pos env.n) h1 h3 t.t fun x hx => ⟨ht.near x hx, ht.held.term x hx⟩
  rw [← e2] at w1 w2
  refine ⟨?_, w1, w2⟩
  rw [e1]
  obtain ⟨a1, a2, a3⟩ := apply_q (K := K) (q := t.old.q) (I := ink twinVecs t.old.roots) (s := t.old.s) (t := t.t) (v := v.v)
  refine ⟨⟨BelowHalf.Piece.apply_size ht.old.small h1 _ ht.near, h2.num, a1.trans h2.same, ?_, ?_⟩, BelowHalf.Piece.apply_sites ht.old.near h3 _ ht.held.term⟩
  · dsimp only; rw [a2]; exact h2.low
  · dsimp only; rw [a3]; exact h2.ends

/-- The ends of the interval of a change that a small piece returns. -/
def backN (n m : ℕ) : ℤ := waveN n (lift n m)

/-- Both conditions, for any insides of the indices. -/
theorem kitV_sizes (hK : BelowHalf.Piece.Reports K (2 * gridN env.n + 1) L) (hm : ∀ {k k' s g}, k ≤ k' → A k s g → A k' s g) (hA : ∀ {k s g} (q : BelowHalf.Piece.Spot) z up, A k s g → A (k + 1) s (BelowHalf.Piece.edit K q s g z up).val.1)
    (hB : ∀ {F : Route.Frame} {ins : List (ℤ × Twin)} {Z : List Pt}, Fits (gridN env.n) F Z → ins.length ≤ gridN env.n → (∀ p ∈ ins, |p.1| ≤ gridN env.n ∧ ProfS env.n m p.2) →
      VerV K L A env m 0 ((kitV K env).build F ins Z).val.1 ∧ ∀ v ∈ ((kitV K env).build F ins Z).val.2, NameS env.n m 0 v) :
    Meter (kitV K env) (ProfS env.n) (NameS env.n m) (VerV K L A env m) (TktV K L A env m) (gridN env.n) (gridN env.n) m ∧ ∀ k ≤ m, Waves (kitV K env) (NameS env.n m) (VerV K L A env m) (TktV K L A env m) (backN env.n m) k := by
  refine ⟨{
    moreP := fun h r => r.more h
    moreN := fun h v => ⟨⟨⟨v.1.1.b.mono (by omega) (by omega), fun i N e => (v.1.1.t i N e).mono h⟩, v.1.2⟩, v.2⟩
    moreG := fun h g => { g with aged := hm h g.aged }
    moreT := fun h t => ⟨{ t.old with aged := hm h t.old.aged }, t.near, t.held, hm h t.before, hm h t.after⟩
    fix := fun e h => profs_fix h e
    shift := fun e hg hv => (name_shift hg hv e).1
    apply := fun ht hv => (name_apply ht hv).1
    edit := fun z up h => ver_edit (A := A) hK hm hA h z up
    build := fun _ _ _ hF hl hi => hB hF hl hi }, fun k hk => ?_⟩
  have r := readN_pos env.n
  have l : (m : ℤ) ≤ (lift env.n m : ℕ) := by unfold lift; push_cast; omega
  have c : (gridN env.n : ℤ) + 1 ≤ backN env.n m ∧ 1 ≤ backN env.n m := by
    unfold backN waveN BelowHalf.Piece.cap Sel.Seed.bound coordN; omega
  refine ⟨c.2, fun e hg hv => ?_, fun ht hv => ?_⟩
  · obtain ⟨-, a, b⟩ := name_shift hg hv e
    exact ⟨a.trans c.1, b.trans c.1⟩
  · obtain ⟨-, a, b⟩ := name_apply ht hv
    exact ⟨a.trans (by unfold backN waveN; omega), b.trans (by unfold backN waveN; omega)⟩

theorem kitW_sizes (env : Env) (m : ℕ) : Meter (kitW env) (ProfS env.n) (NameS env.n m) (VerS env m) (TktS env m) (gridN env.n) (gridN env.n) m ∧
    ∀ k ≤ m, Waves (kitW env) (NameS env.n m) (VerS env m) (TktS env m) (backN env.n m) k := by
  have b := @ver_new m env
  have e : kitW env = kitV innerK env := by unfold kitW kitL; rfl
  rw [e] at b ⊢
  exact kitV_sizes (innerK_reports _) (fun h a => a.mono h) (fun q z up h => (BelowHalf.Piece.edit_aged (q := q) h z up).1) b

/-- **The small pieces of `textS` count right**, with all their numbers: for any inputs, any points of the grid, any random numbers, and events and tickets in any order. -/
theorem text_meter (env : Env) (m : ℕ) : Meter (kitW env) (ProfS env.n) (NameS env.n m) (VerS env m) (TktS env m) (gridN env.n) (gridN env.n) m := (kitW_sizes env m).1

/-- **The intervals that small pieces return.** -/
theorem text_waves (env : Env) {m k : ℕ} (hk : k ≤ m) : Waves (kitW env) (NameS env.n m) (VerS env m) (TktS env m) (backN env.n m) k := (kitW_sizes env m).2 k hk

end RangeLIS.PaperText.Below
