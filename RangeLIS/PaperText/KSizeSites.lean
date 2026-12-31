import RangeLIS.PaperText.KSizeName

/-!
# The size of the numbers in a version of an input: rows, first columns, and the search tree

**`NameT.Sites`**: the number of the input, the range of its search tree, and the rows and the first columns of all its live maxima; `shift_sitesT` and `apply_sitesT`: the two changes keep it.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below

open RangeLIS.BelowHalf RangeLIS.BelowHalf.Piece
open RangeLIS.Steps WaveLIS RangeLIS.BelowHalf.Store RangeLIS.BelowHalf.Sel
open RangeLIS.BelowHalf.Dual (first_near last_near)

variable {σs σl : Type} {K : Piece.Inner σs σl} {q : Spot} {I : Ink} {s : Inst σs σl} {Y : ℤ}

/-! ### Cells and terms -/

/-- All live maxima of the term. -/
def TermVerT.Sites (Y : ℤ) : TermVerT → Prop
  | .short C => C.Sites Y
  | .high Cs => ∀ (j : ℕ) C, Cs.getD j none = some C → C.1.Sites Y ∧ C.2.Sites Y

theorem makeTerm_sitesT {t : Term} {B : Birth σs σl} (hY : 1 ≤ Y) (ht : t.In Y) (hB : BirthNear Y B) {i c : ℤ} (hi : |i| ≤ Y) : ∀ N, (makeTermT K q I t B i c).val = some N → N.Sites Y := by
  obtain ⟨t1, t2, t3, t4⟩ := ht
  intro N hN
  unfold makeTermT at hN
  split at hN
  · simp only [val_bind, val_pure, Option.map_eq_some_iff] at hN
    obtain ⟨C, h1, rfl⟩ := hN
    refine cellT_sites hi t1 t2 t4 (fun z h1 h2 => ?_) C h1
    change |max t.v z| ≤ Y
    change t.l ≤ z at h1; change z ≤ t.h at h2
    rw [abs_le] at *; omega
  · rename_i Ls hL
    simp only [val_bind, val_pure, Option.some.injEq] at hN
    subst hN
    intro j C e
    have e := each_some e
    unfold makeLayerT at e
    split at e
    · simp at e
    · rename_i L h3
      have hL' := hB.high Ls hL j L h3
      have m1 := hL'.size
      simp only [val_bind] at e
      split at e
      · rename_i h1 h2
        simp only [val_pure, Option.some.injEq] at e
        subst e
        refine ⟨cellT_sites hi t1 t2 (by change |(L.ps.size : ℤ) - 1| ≤ Y; rw [abs_le]; omega) (fun z _ _ => ?_) _ h1, cellT_sites hi (by change |(0 : ℤ)| ≤ Y; simp; omega) (by change |(L.ps.size : ℤ) - 1| ≤ Y; rw [abs_le]; omega) t4 (fun p _ _ => ?_) _ h2⟩
        · have key : ∀ p : ℤ → Steps Bool, |(DynLIS.CubeBlock.K3.first 0 ((L.ps.size : ℤ) - 1) p).val| ≤ Y := fun p => by
            have := first_near p 0 ((L.ps.size : ℤ) - 1); rw [abs_le]; omega
          exact key _
        · change |max t.v (L.ps.getD p.toNat (0, 0)).2| ≤ Y
          have : |(L.ps.getD p.toNat (0, 0)).2| ≤ Y := by
            rw [Array.getD_eq_getD_getElem?]
            cases h : L.ps[p.toNat]? with
            | none => simp; omega
            | some x => exact (hL'.marks x (Array.mem_of_getElem? h)).2
          exact abs_max_le_max_abs_abs.trans (max_le t3 this)
      · simp at e

theorem weightTerm_sitesT {t : Term} {B : Birth σs σl} (G : TermGeo σs σl) {N : TermVerT} (hN : N.Sites Y) (up : Bool) (c d : ℤ) : (weightTermT K q I t B G N up c d).val.Sites Y := by
  unfold weightTermT
  split
  · exact CellT.weightT_sites hN _ _ _
  · intro j C e
    have e := each_some e
    unfold weightLayerT at e
    split at e
    · rename_i L D h1 h2
      simp only [val_bind, val_pure, Option.some.injEq] at e
      subst e
      have h := hN j _ h2
      exact ⟨CellT.weightT_sites h.1 _ _ _, CellT.weightT_sites h.2 _ _ _⟩
    · simp at e
  · exact hN

theorem repair_sitesT {t : Term} {B : Birth σs σl} (G G' : TermGeo σs σl) {N : TermVerT} (hN : N.Sites Y) (up : Bool) (D : TermEdit) : (repairT K q I t B G G' N up D).val.1.Sites Y := by
  unfold repairT
  split
  · exact CellT.matrixT_sites hN _ _
  · intro j C e
    simp only [val_bind, val_pure, val_mapL, val_toArrayL, val_eachFrom, List.map_map, Nat.zero_add] at e
    have e := range_some e
    simp only [Function.comp_apply] at e
    unfold editLayerT at e
    split at e
    · rename_i L C₀ D h1 h2 h3
      simp only [val_bind, val_pure, Option.some.injEq] at e
      subst e
      have h := hN j _ h2
      exact ⟨CellT.matrixT_sites h.1 _ _, CellT.weightT_sites h.2 _ _ _⟩
    · rename_i L C₀ D h1 h2 h3
      simp only [val_bind, val_pure, Option.some.injEq] at e
      subst e
      have h := hN j _ h2
      exact ⟨h.1, CellT.matrixT_sites h.2 _ _⟩
    · simp only [val_bind, val_pure] at e
      exact hN j _ e
  · exact hN

/-! ### Names -/

def TabSitesT (Y : ℤ) (T : Table TermVerT) : Prop := T.Slim Y ∧ ∀ i N, (T.get i).val = some N → N.Sites Y

theorem TabSitesT.put {T : Table TermVerT} (h : TabSitesT Y T) {N : TermVerT} (hN : N.Sites Y) (i : ℤ) : TabSitesT Y (T.put i N).val :=
  ⟨h.1.put _ _, fun j N' e => (Arr.look_put j i N N' _ _ _ _ e).elim (fun e => e ▸ hN) (h.2 j N')⟩

/-- **All live maxima of the input**, its number and its table. -/
def NameT.Sites (Y : ℤ) (v : NameT) : Prop := |v.i| ≤ Y ∧ TabSitesT Y v.t

variable {v : NameT} {g : Geo σs σl}

theorem name_sitesT (hS : Near Y s) {i : ℤ} (hi : |i| ≤ Y) : (nameT q I s i).val.Sites Y := by
  refine ⟨hi, ?_, fun i N h => by simp [nameT, Table.start, Table.get, Arr.look] at h⟩
  change (Table.start s.birth.lo s.birth.hi).val.Slim Y
  rw [hS.tab.1]; exact slim_start hS.tab.2.1

theorem termOf_sitesT (hS : Near Y s) {e : Entry} (he : e.term.In Y) (hv : v.Sites Y) : ∀ V, (termOfT K q I s g v e).val = some V → V.N.Sites Y := by
  intro V h
  simp only [termOfT, val_bind, val_ite] at h
  split_ifs at h
  split at h
  · rename_i B G N h1 h2 h3
    simp only [val_pure, Option.some.injEq] at h
    subst h
    exact hv.2.2 _ _ h3
  · rename_i B G h1 h2 h3
    simp only [val_bind, val_pure, Option.map_eq_some_iff] at h
    obtain ⟨N, h4, rfl⟩ := h
    exact makeTerm_sitesT hS.pos he (hS.birth _ _ h1) hv.1 N h4
  · simp at h

theorem shiftOne_sitesT (hS : Near Y s) {e : Entry} (he : e.term.In Y) (hv : v.Sites Y) (up : Bool) (c d y : ℤ) {T : Table TermVerT} (hT : TabSitesT Y T) :
    TabSitesT Y (shiftOneT K q I s g v up c d y e T).val := by
  simp only [shiftOneT, val_bind, val_ite]
  split_ifs
  all_goals first | exact hT | skip
  all_goals
    split
    · exact hT
    · rename_i V hV
      exact hT.put (weightTerm_sitesT _ (termOf_sitesT hS he hv V hV) _ _ _) _

theorem shiftAll_sitesT (hS : Near Y s) (hv : v.Sites Y) (up : Bool) (c d y : ℤ) : ∀ (es : List Entry), (∀ e ∈ es, e.term.In Y) → ∀ (T : Table TermVerT), TabSitesT Y T →
    TabSitesT Y (shiftAllT K q I s g v up c d y es T).val
  | [], _, T, h => h
  | e :: es, he, T, h => by
    simp only [shiftAllT, val_bind]
    exact shiftAll_sitesT hS hv up c d y es (fun e h => he e (List.mem_cons_of_mem _ h)) _ (shiftOne_sitesT hS (he e List.mem_cons_self) hv up c d y h)

/-- An edit of the input. -/
theorem shift_sitesT (hS : Near Y s) (hv : v.Sites Y) (g : Geo σs σl) (up : Bool) (c d : ℤ) : (shiftT K q I s g v up c d).val.1.Sites Y := by
  simp only [shiftT, val_bind, val_ite]
  have t := shiftAll_sitesT (K := K) (q := q) (I := I) (g := g) hS hv up c d (d + 1) _ (fun e he => hS.term e (near_entries (d + 1) s.p e he)) _
    (shiftAll_sitesT (K := K) (q := q) (I := I) (g := g) hS hv up c d c _ (fun e he => hS.term e (near_entries c s.p e he)) _ hv.2)
  split_ifs <;> first | exact hv | exact ⟨hv.1, t⟩

theorem repairAll_sitesT (hS : Near Y s) (hv : v.Sites Y) (t : Ticket σs σl) : ∀ (xs : List (Entry × TermEdit)), (∀ x ∈ xs, x.1.term.In Y) → ∀ (T : Table TermVerT), TabSitesT Y T →
    TabSitesT Y (repairAllT K q I s t v xs T).val.1
  | [], _, T, h => h
  | x :: xs, he, T, h => by
    simp only [repairAllT, val_bind]
    have he' : ∀ x ∈ xs, x.1.term.In Y := fun x h => he x (List.mem_cons_of_mem _ h)
    split
    · rename_i V G' h1 h2
      exact repairAll_sitesT hS hv t xs he' _ (h.put (repair_sitesT _ _ (termOf_sitesT hS (he x List.mem_cons_self) hv V h1) _ _) _)
    · exact repairAll_sitesT hS hv t xs he' _ h

/-- A ticket. -/
theorem apply_sitesT (hS : Near Y s) (hv : v.Sites Y) (t : Ticket σs σl) (ht : ∀ x ∈ t.ts, x.1.term.In Y) : (ticketT K q I s t v).val.1.Sites Y := by
  simp only [ticketT, val_bind, val_ite]
  have r := repairAll_sitesT (K := K) (q := q) (I := I) hS hv t _ ht _ hv.2
  split_ifs <;> exact ⟨hv.1, r⟩

end RangeLIS.PaperText.Below
