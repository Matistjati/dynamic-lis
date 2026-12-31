import RangeLIS.PaperText.FPiece

/-!
# Waves through a chain of pieces (a section of an earlier version of the text, the loop of `Route`; a section of an earlier version of the text, "A *wave* of `±1`")

A *chain* is a list of pieces, one behind the other, each with a version of its input.  `wave` sends a change `τ` on an
interval `I` through it, `event` applies a ticket in its piece and sends the change of the output on.  Both return the
interval on which the output behind the last piece changes, and the number of piece operations.
-/

namespace RangeLIS.PaperText.Below
open Finset

/-- What the preparation of an event returns: "The ticket contains both versions of the structures" (here: the points
that they belong to). -/
structure Ticket where
  lo : Finset Pt
  hi : Finset Pt
  old : Finset Pt
  new : Finset Pt
  c : Pt
  sgn : ℤ

/-- The ticket of the event `e` at the points `P`. -/
def Ev.ticket (e : Ev) (P : Finset Pt) : Ticket := ⟨e.lo P, e.hi P, P, e.app P, e.c, e.sgn⟩

/-- Pieces with versions of their inputs. -/
abbrev Chain := List (Piece × (ℤ → ℤ))

section Defs
variable {Q : ℕ} (χ : Fin Q → ℕ) (l : ℤ)

/-- A wave: "it goes through the pieces as long as its interval is not empty".  `P` are the points. -/
def wave (P : Finset Pt) (τ : ℤ) : Chain → Finset ℤ → Chain × Finset ℤ × ℕ
  | [], I => ([], I, 0)
  | (pc, ω) :: C, I =>
    if I.Nonempty then
      let r := wave P τ C (pc.inputJ χ P l ω (lo I) (hi I) τ)
      ((pc, bump ω (lo I) (hi I) τ) :: r.1, r.2.1, r.2.2 + 1)
    else ((pc, ω) :: C, ∅, 0)

/-- One event: "`L` := the piece on the path that contains this slot; apply the ticket …", then a wave through the
pieces behind `L`. -/
def event (t : Ticket) : Chain → Chain × Finset ℤ × ℕ
  | [] => ([], ∅, 0)
  | (pc, ω) :: C =>
    if pc.a < t.c.1 ∧ t.c.1 ≤ pc.b then
      let r := wave χ l t.new t.sgn C (pc.applyJ χ t.lo t.hi t.c l ω)
      ((pc, ω) :: r.1, r.2.1, r.2.2 + 1)
    else ((pc, ω) :: (event t C).1, (event t C).2)

theorem event_hit {t : Ticket} {pc : Piece} {ω : ℤ → ℤ} {C : Chain} (h : pc.a < t.c.1 ∧ t.c.1 ≤ pc.b) :
    event χ l t ((pc, ω) :: C) = ((pc, ω) :: (wave χ l t.new t.sgn C (pc.applyJ χ t.lo t.hi t.c l ω)).1,
      (wave χ l t.new t.sgn C (pc.applyJ χ t.lo t.hi t.c l ω)).2.1,
      (wave χ l t.new t.sgn C (pc.applyJ χ t.lo t.hi t.c l ω)).2.2 + 1) := by
  rw [event, ite_eq_left h]

theorem event_miss {t : Ticket} {pc : Piece} {ω : ℤ → ℤ} {C : Chain} (h : ¬ (pc.a < t.c.1 ∧ t.c.1 ≤ pc.b)) :
    event χ l t ((pc, ω) :: C) = ((pc, ω) :: (event χ l t C).1, (event χ l t C).2) := by
  rw [event, ite_eq_right h]

end Defs

/-- `φ` changed by `τ` on the set `I`. -/
def chg (φ : ℤ → ℤ) (I : Finset ℤ) (τ : ℤ) : ℤ → ℤ := fun s => if s ∈ I then φ s + τ else φ s

/-- The output as a number (there is a row at every `z ≥ l`). -/
def outF (P : Finset Pt) (a b l : ℤ) (ω : ℤ → ℤ) (z : ℤ) : ℤ := (out P a b l ω z).unbotD 0

/-- "A *state* … for an input `ω` … In piece `1` the input is `ω`, and in every later piece it is the output of the piece
before."  The heights are those from `l` to `xp`. -/
def IsState (P : Finset Pt) (l xp : ℤ) : (ℤ → ℤ) → Chain → Prop
  | _, [] => True
  | φ, (pc, ω) :: C => (∀ s, l ≤ s → s ≤ xp → ω s = φ s) ∧ IsState P l xp (outF P pc.a pc.b l φ) C

/-- The output behind the last piece, for the input `φ` of the first one. -/
def endOut (P : Finset Pt) (l : ℤ) : (ℤ → ℤ) → List Piece → ℤ → ℤ
  | φ, [] => φ
  | φ, pc :: C => endOut P l (outF P pc.a pc.b l φ) C

/-- An interval. -/
def Conv (I : Finset ℤ) : Prop := ∀ x ∈ I, ∀ z ∈ I, ∀ y, x ≤ y → y ≤ z → y ∈ I

/-- A piece that can be used in the state `P`. -/
structure Fit {Q : ℕ} (χ : Fin Q → ℕ) (P : Finset Pt) (l xp : ℤ) (pc : Piece) : Prop where
  valid : pc.Valid
  good : pc.Good χ P
  low : pc.xm ≤ l
  high : pc.xp = xp

/-! ### Small facts -/

variable {Q : ℕ} {χ : Fin Q → ℕ} {P P' : Finset Pt} {a b l xp : ℤ} {φ φ' ω : ℤ → ℤ} {I : Finset ℤ} {τ : ℤ}

theorem conv_empty : Conv ∅ := fun x hx => absurd hx (notMem_empty x)

theorem chg_empty : chg φ ∅ τ = φ := by funext s; simp [chg]

theorem mem_iff_of_conv (h : Conv I) (hne : I.Nonempty) {s : ℤ} : s ∈ I ↔ lo I ≤ s ∧ s ≤ hi I :=
  ⟨fun hs => ⟨lo_le hs, le_hi hs⟩, fun hs => h _ (lo_mem hne) _ (hi_mem hne) s hs.1 hs.2⟩

theorem bump_eq_chg (h : Conv I) (hne : I.Nonempty) : bump ω (lo I) (hi I) τ = chg ω I τ := by
  funext s; unfold bump chg; simp only [mem_iff_of_conv h hne]

theorem out_coe {z : ℤ} (hz : l ≤ z) : out P a b l ω z = ((outF P a b l ω z : ℤ) : WithBot ℤ) := by
  obtain ⟨s, -, e, -⟩ := exists_maxW (R := Icc l z) (w := fun s => ω s + tr P a b s z) ⟨l, mem_Icc.2 ⟨le_rfl, hz⟩⟩
  unfold outF out; rw [e]; rfl

theorem out_congr {z : ℤ} (h : ∀ s, l ≤ s → s ≤ z → φ s + tr P a b s z = φ' s + tr P' a b s z) :
    outF P a b l φ z = outF P' a b l φ' z := by
  unfold outF out
  rw [maxW_congr fun s hs => h s (mem_Icc.1 hs).1 (mem_Icc.1 hs).2]

/-- A state depends on the input only between `l` and `xp`, and on the points only through the transfers there. -/
theorem isState_congr : ∀ {C : Chain} {φ φ' : ℤ → ℤ}, (∀ s, l ≤ s → s ≤ xp → φ s = φ' s) →
    (∀ x ∈ C, ∀ s z, l ≤ s → s ≤ z → z ≤ xp → tr P' x.1.a x.1.b s z = tr P x.1.a x.1.b s z) →
    IsState P l xp φ C → IsState P' l xp φ' C
  | [], _, _, _, _, _ => trivial
  | (pc, ω) :: C, φ, φ', h1, h2, h => by
    refine ⟨fun s a b => (h.1 s a b).trans (h1 s a b), isState_congr (fun s a b => ?_)
      (fun x hx => h2 x (List.mem_cons_of_mem _ hx)) h.2⟩
    exact out_congr fun t t1 t2 => by rw [h1 t t1 (t2.trans b), h2 _ List.mem_cons_self t s t1 t2 b]

theorem endOut_congr : ∀ {C : List Piece} {φ φ' : ℤ → ℤ}, (∀ s, l ≤ s → s ≤ xp → φ s = φ' s) →
    (∀ pc ∈ C, ∀ s z, l ≤ s → s ≤ z → z ≤ xp → tr P' pc.a pc.b s z = tr P pc.a pc.b s z) →
    ∀ z, l ≤ z → z ≤ xp → endOut P l φ C z = endOut P' l φ' C z
  | [], _, _, h1, _ => h1
  | pc :: C, φ, φ', h1, h2 => endOut_congr (C := C) (fun s a b => out_congr fun t t1 t2 => by
      rw [h1 t t1 (t2.trans b), h2 _ List.mem_cons_self t s t1 t2 b])
      (fun x hx => h2 x (List.mem_cons_of_mem _ hx))

theorem chg_congr {s : ℤ} (h : φ s = φ' s) : chg φ I τ s = chg φ' I τ s := by unfold chg; rw [h]

/-! ### The wave -/

/-- "A wave of `±1` on an interval changes a state": it leads from the state for `φ` to that for the changed input, for
the same points, and the returned interval is that on which the output behind the last piece changes. -/
theorem wave_spec (hP : OneEach P) (hτ : τ = 1 ∨ τ = -1) : ∀ {C : Chain} {φ : ℤ → ℤ} {I : Finset ℤ},
    (∀ x ∈ C, Fit χ P l xp x.1) → Conv I → (∀ s ∈ I, l ≤ s ∧ s ≤ xp) → IsState P l xp φ C →
    IsState P l xp (chg φ I τ) (wave χ l P τ C I).1 ∧
    (∀ z, l ≤ z → z ≤ xp → endOut P l (chg φ I τ) (C.map Prod.fst) z =
      chg (endOut P l φ (C.map Prod.fst)) (wave χ l P τ C I).2.1 τ z) ∧
    Conv (wave χ l P τ C I).2.1 ∧ (∀ s ∈ (wave χ l P τ C I).2.1, l ≤ s ∧ s ≤ xp) ∧
    (wave χ l P τ C I).1.map Prod.fst = C.map Prod.fst ∧ (wave χ l P τ C I).2.2 ≤ C.length
  | [], φ, I, _, hI, hIr, _ => ⟨trivial, fun _ _ _ => rfl, hI, hIr, rfl, le_rfl⟩
  | (pc, ω) :: C, φ, I, hf, hI, hIr, hs => by
    unfold wave
    split_ifs with hne
    swap
    · rw [not_nonempty_iff_eq_empty] at hne
      subst hne
      rw [chg_empty]
      exact ⟨hs, fun z _ _ => by rw [chg_empty], conv_empty, fun s hs => absurd hs (notMem_empty s), rfl,
        Nat.zero_le _⟩
    simp only
    have f := hf _ List.mem_cons_self
    obtain ⟨d1, d2, d3⟩ := lem_piece_d (l := l) f.valid hP f.good f.low ω (lo I) (hi I) hτ
    set I' := pc.inputJ χ P l ω (lo I) (hi I) τ
    rw [f.high] at d1 d2
    -- the output of this piece, before and after
    have o1 : ∀ z, l ≤ z → z ≤ xp → outF P pc.a pc.b l (chg φ I τ) z = chg (outF P pc.a pc.b l φ) I' τ z := by
      intro z z1 z2
      have e1 : outF P pc.a pc.b l (chg φ I τ) z = outF P pc.a pc.b l (bump ω (lo I) (hi I) τ) z :=
        out_congr fun t t1 t2 => by rw [bump_eq_chg hI hne, chg_congr (hs.1 t t1 (t2.trans z2))]
      have e2 : outF P pc.a pc.b l φ z = outF P pc.a pc.b l ω z :=
        out_congr fun t t1 t2 => by rw [hs.1 t t1 (t2.trans z2)]
      have := d1 z z1 z2
      rw [out_coe z1, out_coe z1] at this
      rw [e1]; unfold chg; rw [e2]
      split_ifs at this ⊢
      · rw [← WithBot.coe_add] at this; exact WithBot.coe_inj.1 this
      · exact WithBot.coe_inj.1 this
    obtain ⟨w1, w2, w3, w4, w5, w6⟩ := wave_spec hP hτ (C := C) (φ := outF P pc.a pc.b l φ) (I := I')
      (fun x hx => hf x (List.mem_cons_of_mem _ hx)) d3 d2 hs.2
    refine ⟨⟨fun s s1 s2 => ?_, isState_congr (fun s s1 s2 => (o1 s s1 s2).symm) (fun _ _ _ _ _ _ _ => rfl) w1⟩,
      fun z z1 z2 => ?_, w3, w4, by rw [List.map_cons, w5, List.map_cons], by rw [List.length_cons]; omega⟩
    · rw [bump_eq_chg hI hne]; exact chg_congr (hs.1 s s1 s2)
    · rw [List.map_cons]
      unfold endOut
      rw [← w2 z z1 z2]
      exact endOut_congr o1 (fun _ _ _ _ _ _ _ => rfl) z z1 z2

/-! ### An event -/

/-- The pieces lie one behind the other, from the cut `a` to the cut `X`. -/
def Adj (X : ℤ) : ℤ → List Piece → Prop
  | a, [] => a = X
  | a, pc :: C => pc.a = a ∧ pc.a < pc.b ∧ Adj X pc.b C

theorem adj_ge {X : ℤ} : ∀ {C : List Piece} {a : ℤ}, Adj X a C → ∀ pc ∈ C, a ≤ pc.a
  | [], _, _, _, h => absurd h List.not_mem_nil
  | pc :: C, a, h, x, hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h.1.ge
    · have := adj_ge h.2.2 x hx; have := h.1; have := h.2.1; omega

theorem adj_lt {X : ℤ} : ∀ {C : List Piece} {a : ℤ}, Adj X a C → ∀ pc ∈ C, pc.a < pc.b
  | [], _, _, _, h => absurd h List.not_mem_nil
  | pc :: C, a, h, x, hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h.2.1
    · exact adj_lt h.2.2 x hx

/-- An event with another slot or another height does not change the transfer. -/
theorem tr_event {e : Ev} (he : e.Ok P) {s z : ℤ} (h : ¬ (a < e.c.1 ∧ e.c.1 ≤ b ∧ s < e.c.2 ∧ e.c.2 ≤ z)) :
    tr (e.app P) a b s z = tr P a b s z := by
  have k : tr (e.lo P) a b s z = tr (e.hi P) a b s z := by
    rw [Ev.lo_eq]
    exact ch_erase_eq fun hn => h ⟨hn.1.1, hn.2.1, hn.1.2, hn.2.2⟩
  rcases Ev.states he with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩
  · rw [h2, ← k, ← h1]
  · rw [h2, k, ← h1]

theorem sgn_or (e : Ev) : e.sgn = 1 ∨ e.sgn = -1 := by unfold Ev.sgn; split_ifs <;> simp

/-- "Hence `c*` changes the transfer of one piece of the path, and before it nothing changes.  Behind it only the inputs
change … and each returned interval is exactly the next change of an input": an event leads from the state for `φ` and
the old points to the state for the same `φ` and the new points. -/
theorem event_spec (hP : OneEach P) {e : Ev} (he : e.Ok P) {X : ℤ} : ∀ {C : Chain} {φ : ℤ → ℤ} {a : ℤ},
    (∀ x ∈ C, Fit χ P l xp x.1) → (∀ x ∈ C, Fit χ (e.app P) l xp x.1) → Adj X a (C.map Prod.fst) →
    IsState P l xp φ C →
    IsState (e.app P) l xp φ (event χ l (e.ticket P) C).1 ∧
    (∀ z, l ≤ z → z ≤ xp → endOut (e.app P) l φ (C.map Prod.fst) z =
      chg (endOut P l φ (C.map Prod.fst)) (event χ l (e.ticket P) C).2.1 e.sgn z) ∧
    Conv (event χ l (e.ticket P) C).2.1 ∧ (∀ s ∈ (event χ l (e.ticket P) C).2.1, l ≤ s ∧ s ≤ xp) ∧
    (event χ l (e.ticket P) C).1.map Prod.fst = C.map Prod.fst ∧
    (event χ l (e.ticket P) C).2.2 ≤ ((C.map Prod.fst).filter fun pc => e.c.1 ≤ pc.b).length
  | [], φ, a, _, _, _, _ => ⟨trivial, fun z _ _ => by rw [show (event χ l (e.ticket P) []).2.1 = ∅ from rfl, chg_empty]; rfl,
      conv_empty, fun s hs => absurd hs (notMem_empty s), rfl, le_rfl⟩
  | (pc, ω) :: C, φ, a, hf, hf', ha, hs => by
    rw [List.map_cons] at ha
    by_cases hc : pc.a < e.c.1 ∧ e.c.1 ≤ pc.b
    · -- the piece of `c*`
      rw [event_hit χ l (t := e.ticket P) hc]
      simp only [Ev.ticket]
      have f := hf _ List.mem_cons_self
      have f' := hf' _ List.mem_cons_self
      obtain ⟨d1, d2, d3⟩ := lem_piece_c (l := l) f.valid hP he f.good f'.good f.low ω
      set I' := pc.applyJ χ (e.lo P) (e.hi P) e.c l ω
      rw [f.high] at d1 d2
      have o1 : ∀ z, l ≤ z → z ≤ xp →
          outF (e.app P) pc.a pc.b l φ z = chg (outF P pc.a pc.b l φ) I' e.sgn z := by
        intro z z1 z2
        have e1 : ∀ P : Finset Pt, outF P pc.a pc.b l φ z = outF P pc.a pc.b l ω z := fun P =>
          out_congr fun t t1 t2 => by rw [hs.1 t t1 (t2.trans z2)]
        have := d1 z z1 z2
        rw [out_coe z1, out_coe z1] at this
        rw [e1]; unfold chg; rw [e1]
        split_ifs at this ⊢
        · rw [← WithBot.coe_add] at this; exact WithBot.coe_inj.1 this
        · exact WithBot.coe_inj.1 this
      -- the pieces behind it do not contain the slot
      have beh : ∀ x ∈ C, ∀ s z, l ≤ s → s ≤ z → z ≤ xp → tr (e.app P) x.1.a x.1.b s z = tr P x.1.a x.1.b s z := by
        intro x hx s z _ _ _
        refine tr_event he fun hn => ?_
        have h1 := adj_ge ha.2.2 x.1 (List.mem_map_of_mem hx)
        have h2 : e.c.1 ≤ pc.b := hc.2
        have h3 : pc.b ≤ x.1.a := h1
        omega
      obtain ⟨w1, w2, w3, w4, w5, w6⟩ := wave_spec (Ev.one_app hP he) (sgn_or e) (C := C)
        (φ := outF P pc.a pc.b l φ) (I := I') (fun x hx => hf' x (List.mem_cons_of_mem _ hx)) d3 d2
        (isState_congr (fun _ _ _ => rfl) beh hs.2)
      refine ⟨⟨hs.1, isState_congr (fun s s1 s2 => (o1 s s1 s2).symm) (fun _ _ _ _ _ _ _ => rfl) w1⟩,
        fun z z1 z2 => ?_, w3, w4, by rw [List.map_cons, w5, List.map_cons], ?_⟩
      · rw [List.map_cons]
        unfold endOut
        rw [endOut_congr o1 (fun _ _ _ _ _ _ _ => rfl) z z1 z2, w2 z z1 z2]
        exact chg_congr (endOut_congr (fun _ _ _ => rfl) (fun p hp s z a b c => by
          obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
          exact (beh x hx s z a b c).symm) z z1 z2)
      · have all : ((C.map Prod.fst).filter fun pc => e.c.1 ≤ pc.b) = C.map Prod.fst := by
          rw [List.filter_eq_self]
          intro p hp
          have h1 : pc.b ≤ p.a := adj_ge ha.2.2 p hp
          have h3 : e.c.1 ≤ pc.b := hc.2
          have h2 := adj_lt ha.2.2 p hp
          simp only [decide_eq_true_eq]; omega
        rw [List.map_cons, List.filter_cons_of_pos (by simpa using hc.2), all, List.length_cons, List.length_map]
        omega
    · rw [event_miss χ l (t := e.ticket P) hc]
      obtain ⟨w1, w2, w3, w4, w5, w6⟩ := event_spec hP he (C := C) (φ := outF P pc.a pc.b l φ)
        (fun x hx => hf x (List.mem_cons_of_mem _ hx)) (fun x hx => hf' x (List.mem_cons_of_mem _ hx)) ha.2.2 hs.2
      have o1 : ∀ z, l ≤ z → z ≤ xp → outF P pc.a pc.b l φ z = outF (e.app P) pc.a pc.b l φ z :=
        fun z z1 z2 => out_congr fun t t1 t2 => by rw [tr_event he fun hn => hc ⟨hn.1, hn.2.1⟩]
      refine ⟨⟨hs.1, isState_congr o1 (fun _ _ _ _ _ _ _ => rfl) w1⟩, fun z z1 z2 => ?_, w3, w4,
        by rw [List.map_cons, w5, List.map_cons], w6.trans ?_⟩
      · rw [List.map_cons]
        unfold endOut
        rw [← w2 z z1 z2]
        exact (endOut_congr o1 (fun _ _ _ _ _ _ _ => rfl) z z1 z2).symm
      · rw [List.map_cons]
        exact ((List.sublist_cons_self _ _).filter _).length_le

end RangeLIS.PaperText.Below
