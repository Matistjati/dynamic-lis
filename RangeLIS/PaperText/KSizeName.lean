import RangeLIS.PaperText.KSizeTerm
import RangeLIS.PaperText.KNameOps

/-!
# The size of the numbers in the small piece of the text: a version of an input

**`NameReachT.after`**: after `k` tickets and changes of the input, in any order, also with wrong intervals, all tags, slacks, maxima and values of a version are at most `cap W M₀ X + 10 k`; **`ask_sizeT`**: what a reading returns.
`W` bounds the inputs at the birth, `M₀` the scores at the birth, and `X` the coordinates of the terms.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below

open RangeLIS.BelowHalf RangeLIS.BelowHalf.Piece
open RangeLIS.Steps RangeLIS.BelowHalf.Store RangeLIS.BelowHalf.Sel

variable {σs σl : Type} {K : Piece.Inner σs σl} {q : Spot} {I : Ink} {s : Inst σs σl} {W M₀ X : ℤ} {k : ℕ}

/-! ### Names -/

def TabAfterT (C₀ c₀ : ℤ) (k : ℕ) (T : Table TermVerT) : Prop := ∀ i N, (T.get i).val = some N → N.After C₀ c₀ k

theorem TabAfterT.put {C₀ c₀ : ℤ} {T : Table TermVerT} (h : TabAfterT C₀ c₀ k T) {N : TermVerT} (hN : N.After C₀ c₀ k) (i : ℤ) : TabAfterT C₀ c₀ k (T.put i N).val :=
  fun j N' e => (Arr.look_put j i N N' _ _ _ _ e).elim (fun e => e ▸ hN) (h j N')

/-- The input has had at most `k` changes, and each live maximum at most `k` events. -/
structure NameT.After (W M₀ X : ℤ) (k : ℕ) (v : NameT) : Prop where
  b : v.b.Fits k (W + k)
  t : TabAfterT (cap W M₀ X) W k v.t

variable {v : NameT} {g : Geo σs σl}

theorem termOf_sizeT (hS : Small K q I s W M₀ X) {e : Entry} (he : e.term.Near X) (hv : v.After W M₀ X k) : ∀ V, (termOfT K q I s g v e).val = some V →
    V.N.After (cap W M₀ X) W k ∧ BirthSmall K q V.B M₀ X := by
  intro V h
  simp only [termOfT, val_bind, val_ite] at h
  split_ifs at h
  split at h
  · rename_i B G N h1 h2 h3
    simp only [val_pure, Option.some.injEq] at h
    subst h
    exact ⟨hv.t _ _ h3, hS.birth _ _ h1⟩
  · rename_i B G h1 h2 h3
    simp only [val_bind, val_pure, Option.map_eq_some_iff] at h
    obtain ⟨N, h4, rfl⟩ := h
    exact ⟨(makeTerm_sizeT hS.wt (hS.birth _ _ h1) he (hS.wt _ _) N h4).mono (Nat.zero_le k), hS.birth _ _ h1⟩
  · simp at h

theorem shiftOne_sizeT (hS : Small K q I s W M₀ X) {e : Entry} (he : e.term.Near X) (hv : v.After W M₀ X k) (up : Bool) (c d y : ℤ) {T : Table TermVerT}
    (hT : TabAfterT (cap W M₀ X) W (k + 1) T) : TabAfterT (cap W M₀ X) W (k + 1) (shiftOneT K q I s g v up c d y e T).val := by
  simp only [shiftOneT, val_bind, val_ite]
  split_ifs
  all_goals first | exact hT | skip
  all_goals
    split
    · exact hT
    · rename_i V hV
      obtain ⟨h1, h2⟩ := termOf_sizeT hS he hv V hV
      exact hT.put (weightTerm_sizeT hS.wt h2 he _ h1 _ _ _) _

theorem shiftAll_sizeT (hS : Small K q I s W M₀ X) (hv : v.After W M₀ X k) (up : Bool) (c d y : ℤ) : ∀ (es : List Entry), (∀ e ∈ es, e.term.Near X) → ∀ (T : Table TermVerT),
    TabAfterT (cap W M₀ X) W (k + 1) T → TabAfterT (cap W M₀ X) W (k + 1) (shiftAllT K q I s g v up c d y es T).val
  | [], _, T, h => h
  | e :: es, he, T, h => by
    simp only [shiftAllT, val_bind]
    exact shiftAll_sizeT hS hv up c d y es (fun e h => he e (List.mem_cons_of_mem _ h)) _ (shiftOne_sizeT hS (he e List.mem_cons_self) hv up c d y h)

theorem NameT.After.next (hv : v.After W M₀ X k) : v.After W M₀ X (k + 1) := ⟨hv.b.mono (by push_cast; omega) (by push_cast; omega), fun i N h => (hv.t i N h).mono (Nat.le_succ k)⟩

/-- **An edit of the input**, on any interval. -/
theorem shift_sizeT (hS : Small K q I s W M₀ X) (hv : v.After W M₀ X k) (g : Geo σs σl) (up : Bool) (c d : ℤ) : (shiftT K q I s g v up c d).val.1.After W M₀ X (k + 1) := by
  have hc : (v.cold I).Small W := ⟨fun i => hS.wt v.i i, fun _ _ => by
    have := (abs_nonneg _).trans (hS.wt 0 0); simpa [NameT.cold, Cold.points] using this⟩
  have hs : |sign up| ≤ 1 := by unfold sign; split_ifs <;> simp
  simp only [shiftT, val_bind, val_ite]
  have b := (Vec.add_one hc le_rfl hv.b c d hs).mono (O' := ((k + 1 : ℕ) : ℤ)) (V' := W + ((k + 1 : ℕ) : ℤ)) (by push_cast; omega) (by push_cast; omega)
  have t := shiftAll_sizeT (g := g) hS hv up c d (d + 1) _ (fun e he => hS.term e (near_entries (d + 1) s.p e he)) _
    (shiftAll_sizeT (g := g) hS hv up c d c _ (fun e he => hS.term e (near_entries c s.p e he)) _ hv.next.t)
  split_ifs <;> first | exact hv.next | exact ⟨b, t⟩

theorem repairAll_sizeT (hS : Small K q I s W M₀ X) (hv : v.After W M₀ X k) (t : Ticket σs σl) : ∀ (xs : List (Entry × TermEdit)), (∀ x ∈ xs, x.1.term.Near X) → ∀ (T : Table TermVerT),
    TabAfterT (cap W M₀ X) W (k + 1) T → TabAfterT (cap W M₀ X) W (k + 1) (repairAllT K q I s t v xs T).val.1
  | [], _, T, h => h
  | x :: xs, he, T, h => by
    simp only [repairAllT, val_bind]
    have he' : ∀ x ∈ xs, x.1.term.Near X := fun x h => he x (List.mem_cons_of_mem _ h)
    split
    · rename_i V G' h1 h2
      obtain ⟨h3, h4⟩ := termOf_sizeT hS (he x List.mem_cons_self) hv V h1
      exact repairAll_sizeT hS hv t xs he' _ (h.put (repair_sizeT hS.wt h4 (he x List.mem_cons_self) _ _ h3 _ _) _)
    · exact repairAll_sizeT hS hv t xs he' _ h

/-- **A ticket**, whatever its masks are. -/
theorem apply_sizeT (hS : Small K q I s W M₀ X) (hv : v.After W M₀ X k) (t : Ticket σs σl) (ht : ∀ x ∈ t.ts, x.1.term.Near X) : (ticketT K q I s t v).val.1.After W M₀ X (k + 1) := by
  simp only [ticketT, val_bind, val_ite]
  have r := repairAll_sizeT hS hv t _ ht _ hv.next.t
  split_ifs <;> exact ⟨hv.next.b, r⟩

/-! ### Many events -/

/-- What a input can become by `k` events. The geometry `g`, the tickets and the intervals are arbitrary, so this covers bad tapes; the terms of a ticket belong to the partition. -/
inductive NameReachT (K : Piece.Inner σs σl) (q : Spot) (I : Ink) (s : Inst σs σl) : ℕ → NameT → Prop
  | new (i : ℤ) : NameReachT K q I s 0 (nameT q I s i).val
  | shift {k : ℕ} {v : NameT} (g : Geo σs σl) (up : Bool) (c d : ℤ) (h : NameReachT K q I s k v) : NameReachT K q I s (k + 1) (shiftT K q I s g v up c d).val.1
  | apply {k : ℕ} {v : NameT} (t : Ticket σs σl) (ht : ∀ x ∈ t.ts, x.1 ∈ s.p.entries) (h : NameReachT K q I s k v) : NameReachT K q I s (k + 1) (ticketT K q I s t v).val.1

theorem NameReachT.after (hS : Small K q I s W M₀ X) (h : NameReachT K q I s k v) : v.After W M₀ X k := by
  induction h with
  | new i => exact ⟨Vec.start_size _ _ (by simp), fun i N h => by simp [nameT, Table.start, Table.get, Arr.look] at h⟩
  | shift g up c d h ih => exact shift_sizeT hS ih g up c d
  | apply t ht h ih => exact apply_sizeT hS ih t fun x hx => hS.term _ (ht x hx)

/-! ### What a name returns -/

theorem askTerm_sizeT (hI : ∀ i z, |(I.wt i z).val| ≤ W) {t : Term} {B : Birth σs σl} (hB : BirthSmall K q B M₀ X) (ht : t.Near X) (G : TermGeo σs σl) {N : TermVerT}
    (hN : N.After (cap W M₀ X) W k) (x : ℤ) : AnsSize (cap W M₀ X + 5 * k) (askTermT K q I t B G N x).val := by
  unfold askTermT
  split
  · intro r hr
    simp only [val_bind, val_pure, Option.some.injEq] at hr
    subst hr
    exact CellT.askT_size (ctxS_small hI hB ht _) ht.2.2 hN _ _
  · rename_i Ls Cs hL
    simp only [val_bind, val_eachFrom]
    refine bestOf_size _ fun o ho => ?_
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 ho
    unfold askLayerT
    split
    · rename_i L C h1 h2
      rw [Nat.zero_add] at h1 h2
      obtain ⟨-, b1, b2⟩ := layers hI hB ht hL h1
      simp only [val_bind, val_ite]
      split_ifs
      · intro r hr
        simp only [val_bind, val_pure, Option.some.injEq] at hr
        subst hr
        simp only [Nat.zero_add]
        exact CellT.askT_size b1 b2 (hN j _ h2).2 (G.eyeB K q j) x
      · intro r hr; simp at hr
    · intro r hr; simp at hr
  · intro r hr; simp at hr

/-- **The output of a input**, for any present indices `g`. -/
theorem ask_sizeT (hS : Small K q I s W M₀ X) (hX : 1 ≤ X) (hM : 0 ≤ M₀) (hv : v.After W M₀ X k) (g : Geo σs σl) (x : ℤ) : |(askT K q I s g v x).val.1| ≤ cap W M₀ X + W + 6 * k := by
  have w0 := (abs_nonneg _).trans (hS.wt 0 0)
  have hc : (v.cold I).Small W := ⟨fun i => hS.wt v.i i, fun _ _ => by simpa [NameT.cold, Cold.points] using w0⟩
  have key : AnsSize (cap W M₀ X + W + 6 * k) (do let l ← traverseL (askOneT K q I s g v x) (nearS x s.p).val; bestOf l).val := by
    simp only [val_bind, val_traverseL]
    refine bestOf_size _ fun o ho => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 ho
    have he := hS.term e (near_entries _ _ e he)
    intro r hr
    simp only [askOneT, val_bind, val_ite] at hr
    split_ifs at hr
    split at hr
    · simp at hr
    · rename_i V hV
      obtain ⟨h1, h2⟩ := termOf_sizeT hS he hv V hV
      simp only [val_bind, val_pure, Option.map_eq_some_iff] at hr
      obtain ⟨r', h3, rfl⟩ := hr
      have a := askTerm_sizeT hS.wt h2 he _ h1 x r' h3
      have b := Vec.get_size hc le_rfl hv.b (max v.lo e.term.l)
      dsimp only; rw [abs_le] at *; omega
  have m : 0 ≤ cap W M₀ X + W + 6 * k := by
    unfold cap Seed.bound; omega
  simp only [askT, val_bind, val_pure]
  simp only [val_bind] at key
  cases h : (bestOf (traverseL (askOneT K q I s g v x) (nearS x s.p).val).val).val with
  | none => simpa using m
  | some r => exact key r h

end RangeLIS.PaperText.Below
