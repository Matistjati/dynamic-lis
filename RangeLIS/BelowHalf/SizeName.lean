module

public import RangeLIS.BelowHalf.SizeTerm

/-!
# The size of the numbers in a small piece: the names

A name (`Name`, `PieceNameDefs.lean`) has a lazy store for its input, and a table of cells. **`NameReach.after`**: after `k` tickets and input edits, in any order, also with wrong intervals, all
its tags, gaps, maxima and weights are at most `C₁ + 10 k`; **`ask_size`**: what it returns is at most `C₁ + W + 6 k`. Here `C₁ = 2 W + 4 M₀ + W + X + 2`, `W` bounds the vectors at the
installation, `M₀` the readings of the indices of the installation, and `X` the coordinates of the terms (`Small`). The present indices, the masks and the certificate do not matter.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Piece

open Steps Store Sel

variable {σs σl : Type} {K : Inner σs σl} {q : Spot} {I : Ink} {s : Inst σs σl} {W M₀ X : ℤ} {k : ℕ}

/-! ### Names -/

def TabAfter (C₀ c₀ : ℤ) (k : ℕ) (T : Table TermName) : Prop := ∀ i N, (T.get i).val = some N → N.After C₀ c₀ k

theorem TabAfter.put {C₀ c₀ : ℤ} {T : Table TermName} (h : TabAfter C₀ c₀ k T) {N : TermName} (hN : N.After C₀ c₀ k) (i : ℤ) : TabAfter C₀ c₀ k (T.put i N).val :=
  fun j N' e => (Arr.look_put j i N N' _ _ _ _ e).elim (fun e => e ▸ hN) (h j N')

/-- The input has had at most `k` changes, and each cell at most `k` events. -/
structure Name.After (W M₀ X : ℤ) (k : ℕ) (v : Name) : Prop where
  b : v.b.Fits k (W + k)
  t : TabAfter (cap W M₀ X) W k v.t

variable {v : Name} {g : Geo σs σl}

theorem termOf_size (hS : Small K q I s W M₀ X) {e : Entry} (he : e.term.Near X) (hv : v.After W M₀ X k) : ∀ V, (termOf K q I s g v e).val = some V →
    V.N.After (cap W M₀ X) W k ∧ BirthSmall K q V.B M₀ X := by
  intro V h
  simp only [termOf, val_bind, val_ite] at h
  split_ifs at h
  split at h
  · rename_i B G N h1 h2 h3
    simp only [val_pure, Option.some.injEq] at h
    subst h
    exact ⟨hv.t _ _ h3, hS.birth _ _ h1⟩
  · rename_i B G h1 h2 h3
    simp only [val_bind, val_pure, Option.map_eq_some_iff] at h
    obtain ⟨N, h4, rfl⟩ := h
    exact ⟨(makeTerm_size hS.wt (hS.birth _ _ h1) he (hS.wt _ _) N h4).mono (Nat.zero_le k), hS.birth _ _ h1⟩
  · simp at h

theorem near_entries (y : ℤ) : ∀ (p : Part), ∀ e ∈ (nearS y p).val, e ∈ p.entries
  | .leaf _, e, h => by simpa [nearS, Part.entries] using h
  | .node c es L R, e, h => by
    simp only [Part.entries, List.mem_append]
    by_cases hc : y < c
    · simp only [nearS, val_bind, val_ite, hc, ↓reduceIte, val_appendL, List.mem_append] at h
      exact h.imp id fun h => Or.inl (near_entries y L e h)
    · simp only [nearS, val_bind, val_ite, hc, ↓reduceIte, val_appendL, List.mem_append] at h
      exact h.imp id fun h => Or.inr (near_entries y R e h)

theorem shiftOne_size (hS : Small K q I s W M₀ X) {e : Entry} (he : e.term.Near X) (hv : v.After W M₀ X k) (up : Bool) (c d y : ℤ) {T : Table TermName}
    (hT : TabAfter (cap W M₀ X) W (k + 1) T) : TabAfter (cap W M₀ X) W (k + 1) (shiftOne K q I s g v up c d y e T).val := by
  simp only [shiftOne, val_bind, val_ite]
  split_ifs
  all_goals first | exact hT | skip
  all_goals
    split
    · exact hT
    · rename_i V hV
      obtain ⟨h1, h2⟩ := termOf_size hS he hv V hV
      exact hT.put (weightTerm_size hS.wt h2 he _ h1 _ _ _) _

theorem shiftAll_size (hS : Small K q I s W M₀ X) (hv : v.After W M₀ X k) (up : Bool) (c d y : ℤ) : ∀ (es : List Entry), (∀ e ∈ es, e.term.Near X) → ∀ (T : Table TermName),
    TabAfter (cap W M₀ X) W (k + 1) T → TabAfter (cap W M₀ X) W (k + 1) (shiftAll K q I s g v up c d y es T).val
  | [], _, T, h => h
  | e :: es, he, T, h => by
    simp only [shiftAll, val_bind]
    exact shiftAll_size hS hv up c d y es (fun e h => he e (List.mem_cons_of_mem _ h)) _ (shiftOne_size hS (he e List.mem_cons_self) hv up c d y h)

theorem Name.After.next (hv : v.After W M₀ X k) : v.After W M₀ X (k + 1) := ⟨hv.b.mono (by push_cast; omega) (by push_cast; omega), fun i N h => (hv.t i N h).mono (Nat.le_succ k)⟩

/-- **An edit of the input**, on any interval. -/
theorem shift_size (hS : Small K q I s W M₀ X) (hv : v.After W M₀ X k) (g : Geo σs σl) (up : Bool) (c d : ℤ) : (shift K q I s g v up c d).val.1.After W M₀ X (k + 1) := by
  have hc : (v.cold I).Small W := ⟨fun i => hS.wt v.i i, fun _ _ => by
    have := (abs_nonneg _).trans (hS.wt 0 0); simpa [Name.cold, Cold.points] using this⟩
  have hs : |sign up| ≤ 1 := by unfold sign; split_ifs <;> simp
  simp only [shift, val_bind, val_ite]
  have b := (Vec.add_one hc le_rfl hv.b c d hs).mono (O' := ((k + 1 : ℕ) : ℤ)) (V' := W + ((k + 1 : ℕ) : ℤ)) (by push_cast; omega) (by push_cast; omega)
  have t := shiftAll_size (g := g) hS hv up c d (d + 1) _ (fun e he => hS.term e (near_entries (d + 1) s.p e he)) _
    (shiftAll_size (g := g) hS hv up c d c _ (fun e he => hS.term e (near_entries c s.p e he)) _ hv.next.t)
  split_ifs <;> first | exact hv.next | exact ⟨b, t⟩

theorem repairAll_size (hS : Small K q I s W M₀ X) (hv : v.After W M₀ X k) (t : Ticket σs σl) : ∀ (xs : List (Entry × TermEdit)), (∀ x ∈ xs, x.1.term.Near X) → ∀ (T : Table TermName),
    TabAfter (cap W M₀ X) W (k + 1) T → TabAfter (cap W M₀ X) W (k + 1) (repairAll K q I s t v xs T).val.1
  | [], _, T, h => h
  | x :: xs, he, T, h => by
    simp only [repairAll, val_bind]
    have he' : ∀ x ∈ xs, x.1.term.Near X := fun x h => he x (List.mem_cons_of_mem _ h)
    split
    · rename_i V G' h1 h2
      obtain ⟨h3, h4⟩ := termOf_size hS (he x List.mem_cons_self) hv V h1
      exact repairAll_size hS hv t xs he' _ (h.put (repair_size hS.wt h4 (he x List.mem_cons_self) _ _ h3 _ _) _)
    · exact repairAll_size hS hv t xs he' _ h

/-- **A ticket**, whatever its masks are. -/
theorem apply_size (hS : Small K q I s W M₀ X) (hv : v.After W M₀ X k) (t : Ticket σs σl) (ht : ∀ x ∈ t.ts, x.1.term.Near X) : (apply K q I s t v).val.1.After W M₀ X (k + 1) := by
  simp only [apply, val_bind, val_ite]
  have r := repairAll_size hS hv t _ ht _ hv.next.t
  split_ifs <;> exact ⟨hv.next.b, r⟩

/-! ### What a name returns -/

/-- The value of an answer is at most `Y`. -/
def AnsSize (Y : ℤ) (o : Option (ℤ × ℤ × ℤ)) : Prop := ∀ r, o = some r → |r.1| ≤ Y

theorem bestOf_size {Y : ℤ} : ∀ (l : List (Option (ℤ × ℤ × ℤ))), (∀ o ∈ l, AnsSize Y o) → AnsSize Y (bestOf l).val
  | [], _ => fun r h => by simp [bestOf] at h
  | x :: xs, h => by
    have h1 := h x List.mem_cons_self
    have h2 := bestOf_size xs fun o ho => h o (List.mem_cons_of_mem _ ho)
    simp only [bestOf, val_bind, val_pure]
    generalize (bestOf xs).val = y at h2
    intro r hr
    cases x with
    | none => exact h2 r (by simpa [better] using hr)
    | some x =>
      cases y with
      | none => exact h1 r (by simpa [better] using hr)
      | some y =>
        simp only [better] at hr
        split_ifs at hr
        · exact h2 r hr
        · exact h1 r hr
        · obtain rfl := Option.some.inj hr; exact h1 x rfl

theorem askTerm_size (hI : ∀ i z, |(I.wt i z).val| ≤ W) {t : Term} {B : Birth σs σl} (hB : BirthSmall K q B M₀ X) (ht : t.Near X) (G : TermGeo σs σl) {N : TermName}
    (hN : N.After (cap W M₀ X) W k) (x : ℤ) : AnsSize (cap W M₀ X + 5 * k) (askTerm K q I t B G N x).val := by
  unfold askTerm
  split
  · intro r hr
    simp only [val_bind, val_pure, Option.some.injEq] at hr
    subst hr
    exact Cell.ask_size (ctxS_small hI hB ht _) ht.2.2 hN _ _
  · rename_i Ls Cs hL
    simp only [val_bind, val_eachFrom]
    refine bestOf_size _ fun o ho => ?_
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 ho
    unfold askLayer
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
        exact Cell.ask_size b1 b2 (hN j _ h2).2 (G.eyeB K q j) x
      · intro r hr; simp at hr
    · intro r hr; simp at hr
  · intro r hr; simp at hr

end RangeLIS.BelowHalf.Piece
