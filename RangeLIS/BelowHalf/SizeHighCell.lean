module

public import RangeLIS.BelowHalf.SizeHighBirth

/-!
# The size of the numbers in a private copy: its sites and its first argument

`Cell.After` (`SizeSel.lean`) bounds the values and tags in the four stores of a cell. A cell also keeps the number of its name, its first and last site, the first argument of the first site, and
the ends of the stores; no event changes them. Here they are bounded by the coordinates `Y` of the terms and of the marks (`Near`, `SizeHighBirth.lean`). **`Name.Sites`**: all cells of a name, its number, and the range of its table; `shift` and
`apply` keep it (`shift_sites`, `apply_sites`).
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Piece

open Steps WaveLIS Store Sel
open RangeLIS.BelowHalf.Dual (first_near last_near)

variable {σs σl : Type} {K : Inner σs σl} {q : Spot} {I : Ink} {s : Inst σs σl} {Y : ℤ}

/-! ### Cells and terms -/

/-- The ends of the four stores. -/
def _root_.RangeLIS.BelowHalf.Dual.Roots.In (Y : ℤ) (R : Dual.Roots) : Prop := R.b.In Y ∧ R.G.In Y ∧ R.u.In Y ∧ R.z.In Y

theorem dual_edit_in {B : Dual.Base} {R : Dual.Roots} {M M' : ℤ → ℤ → Steps ℤ} {E : Dual.Event} (h : R.In Y) : (Dual.edit B M M' R E).val.1.In Y := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have two : ∀ {C : Cold} {v : Vec} {r s : ℤ × ℤ} {c : ℤ}, v.In Y → (Dual.addTwo C v r s c).val.In Y := fun h => by
    simp only [Dual.addTwo, val_ite, val_bind]; split_ifs <;> exact h
  have pl : ∀ {w : ℤ → Steps ℤ} {e : ℕ → ℤ → Steps ℤ} (ks : List ℕ) {u : Vec}, u.In Y → (Dual.place B w e u ks).val.In Y := by
    intro w e ks
    induction ks with
    | nil => exact fun h => h
    | cons k ks ih =>
      intro u h
      simp only [Dual.place, val_bind, val_ite]
      split_ifs
      · exact ih h
      · exact ih h
  simp only [Dual.edit, val_bind]
  cases E.wt <;> simp only [val_ite, val_bind, val_pure] <;> split_ifs <;> exact ⟨h1, h2, pl _ h3, two (two h4)⟩

/-- First and last site, first argument, number of the name, and the ends of the stores. -/
structure Cell.Sites (Y : ℤ) (C : Cell) : Prop where
  lo : |C.s.lo| ≤ Y
  hi : |C.s.hi| ≤ Y
  x0 : |C.x0| ≤ Y
  num : |C.s.i| ≤ Y
  ends : C.R.In Y

theorem Cell.weight_sites {X : Ctx} {m : ℤ → ℤ → Steps ℤ} {C : Cell} (h : C.Sites Y) (up : Bool) (v w : ℤ) : (C.weight X m up v w).val.1.Sites Y := ⟨h.lo, h.hi, h.x0, h.num, dual_edit_in h.ends⟩

theorem Cell.matrix_sites {X : Ctx} {m m' : ℤ → ℤ → Steps ℤ} {C : Cell} (h : C.Sites Y) (up : Bool) (D : Mask) : (C.matrix X m m' up D).val.1.Sites Y := ⟨h.lo, h.hi, h.x0, h.num, dual_edit_in h.ends⟩

theorem Cell.make_sites {X : Ctx} {i c : ℤ} (hi : |i| ≤ Y) (h0 : |X.B.s0| ≤ Y) (h1 : |X.B.s1| ≤ Y) (hx : |X.B.x1| ≤ Y) (ha : ∀ z, X.B.s0 ≤ z → z ≤ X.B.s1 → |(X.S.adm z).val| ≤ Y) :
    ∀ C, (Cell.make X i c).val = some C → C.Sites Y := by
  intro C h
  simp only [Cell.make, Seed.make, val_bind, val_pure] at h
  split at h
  · simp at h
  · rename_i s hs
    have hl := (last_near (fun z => do let t ← X.S.adm z; return decide (t ≤ X.B.x1)) X.B.s0 X.B.s1).2
    split_ifs at hs with h2
    simp only [Option.some.injEq] at hs
    simp only [val_bind, val_pure, Option.some.injEq] at h
    subst hs h
    have a := ha _ (le_max_right (X.S.low i).val X.B.s0) (h2.trans hl)
    have l1 : |max (X.S.low i).val X.B.s0| ≤ Y := by rw [abs_le] at *; omega
    have l2 : |(DynLIS.CubeBlock.K3.last X.B.s0 X.B.s1 fun z => do let t ← X.S.adm z; return decide (t ≤ X.B.x1)).val| ≤ Y := by rw [abs_le] at *; omega
    exact ⟨l1, l2, a, hi, vec_in l1 l2, vec_in a hx, vec_in l1 l2, vec_in l1 l2⟩

/-- All cells of the term. -/
def TermName.Sites (Y : ℤ) : TermName → Prop
  | .short C => C.Sites Y
  | .high Cs => ∀ (j : ℕ) C, Cs.getD j none = some C → C.1.Sites Y ∧ C.2.Sites Y

theorem makeTerm_sites {t : Term} {B : Birth σs σl} (hY : 1 ≤ Y) (ht : t.In Y) (hB : BirthNear Y B) {i c : ℤ} (hi : |i| ≤ Y) : ∀ N, (makeTerm K q I t B i c).val = some N → N.Sites Y := by
  obtain ⟨t1, t2, t3, t4⟩ := ht
  intro N hN
  unfold makeTerm at hN
  split at hN
  · simp only [val_bind, val_pure, Option.map_eq_some_iff] at hN
    obtain ⟨C, h1, rfl⟩ := hN
    refine Cell.make_sites hi t1 t2 t4 (fun z h1 h2 => ?_) C h1
    change |max t.v z| ≤ Y
    change t.l ≤ z at h1; change z ≤ t.h at h2
    rw [abs_le] at *; omega
  · rename_i Ls hL
    simp only [val_bind, val_pure, Option.some.injEq] at hN
    subst hN
    intro j C e
    have e := each_some e
    unfold makeLayer at e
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
        refine ⟨Cell.make_sites hi t1 t2 (by change |(L.ps.size : ℤ) - 1| ≤ Y; rw [abs_le]; omega) (fun z _ _ => ?_) _ h1, Cell.make_sites hi (by change |(0 : ℤ)| ≤ Y; simp; omega) (by change |(L.ps.size : ℤ) - 1| ≤ Y; rw [abs_le]; omega) t4 (fun p _ _ => ?_) _ h2⟩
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

theorem weightTerm_sites {t : Term} {B : Birth σs σl} (G : TermGeo σs σl) {N : TermName} (hN : N.Sites Y) (up : Bool) (c d : ℤ) : (weightTerm K q I t B G N up c d).val.Sites Y := by
  unfold weightTerm
  split
  · exact Cell.weight_sites hN _ _ _
  · intro j C e
    have e := each_some e
    unfold weightLayer at e
    split at e
    · rename_i L D h1 h2
      simp only [val_bind, val_pure, Option.some.injEq] at e
      subst e
      have h := hN j _ h2
      exact ⟨Cell.weight_sites h.1 _ _ _, Cell.weight_sites h.2 _ _ _⟩
    · simp at e
  · exact hN

theorem repair_sites {t : Term} {B : Birth σs σl} (G G' : TermGeo σs σl) {N : TermName} (hN : N.Sites Y) (up : Bool) (D : TermEdit) : (repair K q I t B G G' N up D).val.1.Sites Y := by
  unfold repair
  split
  · exact Cell.matrix_sites hN _ _
  · intro j C e
    simp only [val_bind, val_pure, val_mapL, val_toArrayL, val_eachFrom, List.map_map, Nat.zero_add] at e
    have e := range_some e
    simp only [Function.comp_apply] at e
    unfold editLayer at e
    split at e
    · rename_i L C₀ D h1 h2 h3
      simp only [val_bind, val_pure, Option.some.injEq] at e
      subst e
      have h := hN j _ h2
      exact ⟨Cell.matrix_sites h.1 _ _, Cell.weight_sites h.2 _ _ _⟩
    · rename_i L C₀ D h1 h2 h3
      simp only [val_bind, val_pure, Option.some.injEq] at e
      subst e
      have h := hN j _ h2
      exact ⟨h.1, Cell.matrix_sites h.2 _ _⟩
    · simp only [val_bind, val_pure] at e
      exact hN j _ e
  · exact hN

/-! ### Names -/

def TabSites (Y : ℤ) (T : Table TermName) : Prop := T.Slim Y ∧ ∀ i N, (T.get i).val = some N → N.Sites Y

theorem TabSites.put {T : Table TermName} (h : TabSites Y T) {N : TermName} (hN : N.Sites Y) (i : ℤ) : TabSites Y (T.put i N).val :=
  ⟨h.1.put _ _, fun j N' e => (Arr.look_put j i N N' _ _ _ _ e).elim (fun e => e ▸ hN) (h.2 j N')⟩

/-- **All cells of the name**, its number and its table. -/
def Name.Sites (Y : ℤ) (v : Name) : Prop := |v.i| ≤ Y ∧ TabSites Y v.t

variable {v : Name} {g : Geo σs σl}

theorem name_sites (hS : Near Y s) {i : ℤ} (hi : |i| ≤ Y) : (name q I s i).val.Sites Y := by
  refine ⟨hi, ?_, fun i N h => by simp [name, Table.start, Table.get, Arr.look] at h⟩
  change (Table.start s.birth.lo s.birth.hi).val.Slim Y
  rw [hS.tab.1]; exact slim_start hS.tab.2.1

theorem termOf_sites (hS : Near Y s) {e : Entry} (he : e.term.In Y) (hv : v.Sites Y) : ∀ V, (termOf K q I s g v e).val = some V → V.N.Sites Y := by
  intro V h
  simp only [termOf, val_bind, val_ite] at h
  split_ifs at h
  split at h
  · rename_i B G N h1 h2 h3
    simp only [val_pure, Option.some.injEq] at h
    subst h
    exact hv.2.2 _ _ h3
  · rename_i B G h1 h2 h3
    simp only [val_bind, val_pure, Option.map_eq_some_iff] at h
    obtain ⟨N, h4, rfl⟩ := h
    exact makeTerm_sites hS.pos he (hS.birth _ _ h1) hv.1 N h4
  · simp at h

theorem shiftOne_sites (hS : Near Y s) {e : Entry} (he : e.term.In Y) (hv : v.Sites Y) (up : Bool) (c d y : ℤ) {T : Table TermName} (hT : TabSites Y T) :
    TabSites Y (shiftOne K q I s g v up c d y e T).val := by
  simp only [shiftOne, val_bind, val_ite]
  split_ifs
  all_goals first | exact hT | skip
  all_goals
    split
    · exact hT
    · rename_i V hV
      exact hT.put (weightTerm_sites _ (termOf_sites hS he hv V hV) _ _ _) _

theorem shiftAll_sites (hS : Near Y s) (hv : v.Sites Y) (up : Bool) (c d y : ℤ) : ∀ (es : List Entry), (∀ e ∈ es, e.term.In Y) → ∀ (T : Table TermName), TabSites Y T →
    TabSites Y (shiftAll K q I s g v up c d y es T).val
  | [], _, T, h => h
  | e :: es, he, T, h => by
    simp only [shiftAll, val_bind]
    exact shiftAll_sites hS hv up c d y es (fun e h => he e (List.mem_cons_of_mem _ h)) _ (shiftOne_sites hS (he e List.mem_cons_self) hv up c d y h)

/-- An edit of the input. -/
theorem shift_sites (hS : Near Y s) (hv : v.Sites Y) (g : Geo σs σl) (up : Bool) (c d : ℤ) : (shift K q I s g v up c d).val.1.Sites Y := by
  simp only [shift, val_bind, val_ite]
  have t := shiftAll_sites (K := K) (q := q) (I := I) (g := g) hS hv up c d (d + 1) _ (fun e he => hS.term e (near_entries (d + 1) s.p e he)) _
    (shiftAll_sites (K := K) (q := q) (I := I) (g := g) hS hv up c d c _ (fun e he => hS.term e (near_entries c s.p e he)) _ hv.2)
  split_ifs <;> first | exact hv | exact ⟨hv.1, t⟩

theorem repairAll_sites (hS : Near Y s) (hv : v.Sites Y) (t : Ticket σs σl) : ∀ (xs : List (Entry × TermEdit)), (∀ x ∈ xs, x.1.term.In Y) → ∀ (T : Table TermName), TabSites Y T →
    TabSites Y (repairAll K q I s t v xs T).val.1
  | [], _, T, h => h
  | x :: xs, he, T, h => by
    simp only [repairAll, val_bind]
    have he' : ∀ x ∈ xs, x.1.term.In Y := fun x h => he x (List.mem_cons_of_mem _ h)
    split
    · rename_i V G' h1 h2
      exact repairAll_sites hS hv t xs he' _ (h.put (repair_sites _ _ (termOf_sites hS (he x List.mem_cons_self) hv V h1) _ _) _)
    · exact repairAll_sites hS hv t xs he' _ h

/-- A ticket. -/
theorem apply_sites (hS : Near Y s) (hv : v.Sites Y) (t : Ticket σs σl) (ht : ∀ x ∈ t.ts, x.1.term.In Y) : (apply K q I s t v).val.1.Sites Y := by
  simp only [apply, val_bind, val_ite]
  have r := repairAll_sites (K := K) (q := q) (I := I) hS hv t _ ht _ hv.2
  split_ifs <;> exact ⟨hv.1, r⟩

end RangeLIS.BelowHalf.Piece
