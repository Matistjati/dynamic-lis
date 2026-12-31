import RangeLIS.Short.ShortSizeCross
import RangeLIS.Short.ShortSizeLevels
import RangeLIS.Short.UnitState

/-!
# Short proof, sizes 20: the state of a group

**Paper:** `sec:limits`, with `sec:periods`.

| what is kept | Lean |
|---|---|
| for each unit: its points at the birth or at `τ₀`, its events before and since the last save with their dates, its age, the counter `k`, the state of the programs that work now | `partN` |
| the height tree, the starting unit, the date of the last save | `treeN`, `groupN` |

`Parts`: the predicates for the programs of the units; `Sound`: they hold, with one exponent `e`.  **`group_num`**: `groupN` at every time.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Clock

open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.PaperText.Below (Ev)

/-- What is said of the states of the programs of the units. -/
structure Parts (A : Makers) where
  leaf : ℕ → A.leaf.State → Prop
  cross : ℕ → A.cross.State → Prop
  leg : ℕ → A.leg.State → Prop
  bottom : ℕ → A.bottom.State → Prop
  fixLeg : ℕ → A.fixLeg.State → Prop
  fixTrans : ℕ → A.fixTrans.State → Prop

variable {A : Makers}

def soleN {B : SMaker} (N : ℕ → B.State → Prop) (M : ℕ) (x : Sole B) : Prop := N M x.s ∧ Query.boxIn M x.box ∧ (x.rows.length ≤ M ∧ ∀ y ∈ x.rows, |y| ≤ (M : ℤ)) ∧ x.points ≤ M

def kindN (N : Parts A) : (κ : Kind) → ℕ → (A.maker κ).State → Prop
  | .leaf => N.leaf
  | .cross => N.cross
  | .leg => N.leg
  | .bottom => N.bottom
  | .fixLeg => N.fixLeg
  | .fixTrans => soleN N.fixTrans

/-- Events with their dates. -/
def evsIn (M : ℕ) (l : List (ℕ × Ev)) : Prop := l.length ≤ M ∧ ∀ v ∈ l, v.1 ≤ M ∧ pIn M v.2.c

def partN (N : Parts A) (M : ℕ) (U : UPart A) : Prop :=
  givenIn M U.G ∧ (U.base.length ≤ M ∧ ∀ c ∈ U.base, pIn M c) ∧ (evsIn M U.old ∧ evsIn M U.new) ∧ (U.age ≤ M ∧ U.k ≤ M) ∧ kindN N U.κ M U.s

def treeN (N : Parts A) (M : ℕ) : UTree A → Prop
  | .leaf U => partN N M U
  | .cross U lo hi => partN N M U ∧ treeN N M lo ∧ treeN N M hi

/-- **The state of a group.** -/
def groupN (N : Parts A) (M : ℕ) (s : UState A) : Prop := givenIn M s.G ∧ treeN N M s.tree ∧ (∀ U, s.start = some U → partN N M U) ∧ s.save ≤ M

/-- The programs of the units keep small numbers. -/
structure Sound (A : Makers) (N : Parts A) (E : Env) (h e : ℕ) : Prop where
  leaf : GNum A.leaf E (fun _ _ => True) e N.leaf
  inner : ∀ h', h = h' + 1 → GNum A.cross E (InCross h') e N.cross ∧ SNum A.leg E (InUnit h') e N.leg
  bottom : SNum A.bottom E (fun _ _ => True) e N.bottom
  fixLeg : SNum A.fixLeg E (fun _ r => Once r) e N.fixLeg
  fixTrans : SNum A.fixTrans E (fun _ r => Once r ∧ r.G.src = []) e N.fixTrans

/-! ### The names of the units of the tree begin with 0 -/

def FromZero (T : Tree) : Prop := ∀ P ∈ T.parts, P.G.i₀ = 0

theorem FromZero.node {V : Part} {lo hi : Tree} (a : V.G.i₀ = 0) (b : FromZero lo) (c : FromZero hi) : FromZero (.cross V lo hi) := fun P hP => by
  rcases List.mem_cons.1 hP with rfl | hP
  · exact a
  · rcases List.mem_append.1 hP with hP | hP
    · exact b P hP
    · exact c P hP

theorem FromZero.sub {V : Part} {lo hi : Tree} (h : FromZero (.cross V lo hi)) : V.G.i₀ = 0 ∧ FromZero lo ∧ FromZero hi :=
  ⟨h V List.mem_cons_self, fun P hP => h P (List.mem_cons_of_mem _ (List.mem_append_left _ hP)), fun P hP => h P (List.mem_cons_of_mem _ (List.mem_append_right _ hP))⟩

theorem FromZero.one {V : Part} (a : V.G.i₀ = 0) : FromZero (.leaf V) := fun P hP => by rw [List.mem_singleton.1 hP]; exact a

theorem build_zero (G : Given) (D : ℕ) : ∀ (f : ℕ) (d e : ℤ) (Z : List PaperText.Below.Pt), FromZero (build G D f d e Z)
  | 0, d, e, Z => .one rfl
  | f + 1, d, e, Z => by
    unfold build; split_ifs
    · exact .one rfl
    · exact .node rfl (build_zero G D f _ _ _) (build_zero G D f _ _ _)

theorem step_zero {G : Given} (R : Rule) (τ D : ℕ) : ∀ T : Tree, FromZero T → (∀ v, FromZero (T.event R τ D v)) ∧ FromZero (T.finish R τ D) ∧ FromZero (T.renew D G) := by
  intro T
  induction T with
  | leaf Q =>
    intro h
    have q := h Q (List.mem_singleton_self _)
    refine ⟨fun v => ?_, .one (by rw [(finish_keep R τ D Q).1]; exact q), ?_⟩
    · unfold Tree.event; split_ifs
      · exact .one (by rw [(event_keep R τ D v Q).1]; exact q)
      · exact h
    · unfold Tree.renew; split
      · exact build_zero _ _ _ _ _ _
      · exact .one (by rw [Q.renew_keep.1]; exact q)
  | cross Q lo hi ih ih' =>
    intro h
    obtain ⟨q, l, l'⟩ := h.sub
    obtain ⟨a1, a2, a3⟩ := ih l
    obtain ⟨b1, b2, b3⟩ := ih' l'
    refine ⟨fun v => ?_, .node (by rw [(finish_keep R τ D Q).1]; exact q) a2 b2, ?_⟩
    · unfold Tree.event; split_ifs
      · exact .node (by rw [(event_keep R τ D v Q).1]; exact q) (a1 v) (b1 v)
      · exact h
    · show FromZero (.cross (Tree.recross D G Q) (lo.renew D G) (hi.renew D G))
      refine .node ?_ a3 b3
      unfold Tree.recross; split
      · rfl
      · rw [Q.renew_keep.1]; exact q

theorem clock_zero (R : Rule) (r : Life) : ∀ k, k ≤ r.cs.length → FromZero (clock R r k).tree
  | 0, _ => build_zero _ _ _ _ _ _
  | k + 1, hk => by
    have hc : r.cs[k]? = some r.cs[k] := List.getElem?_eq_getElem (by omega)
    obtain ⟨⟨D', c⟩, hc'⟩ : ∃ c, c = r.cs[k] := ⟨_, rfl⟩
    rw [← hc'] at hc
    rw [clock_succ hc]
    have ih := clock_zero R r k (by omega)
    cases c with
    | event v => exact (step_zero (G := r.G) R _ _ _ ih).1 v
    | finish => exact (step_zero (G := r.G) R _ _ _ ih).2.1
    | renew => exact (step_zero (G := r.G) R (clock R r k).save _ _ ih).2.2

/-! ### What a unit is given, and its events -/

variable {W : Truth} {E : Env} {r : Life} {G : Given} {P : Part} {u τ D k h e b c M : ℕ} {fin : Prop}

theorem size_small {S m : ℕ} (S1 : 1 ≤ S) : sizeOf S m ≤ m + 1 := by
  unfold sizeOf
  refine max_le (by omega) (Nat.div_le_of_le_mul ?_)
  have : 1 ≤ S ^ 2 := Nat.one_le_pow _ _ S1
  have : m ≤ S ^ 2 * m := Nat.le_mul_of_pos_left _ (by omega)
  rw [Nat.mul_add]; omega

/-- Every unit of a group is tame. -/
theorem part_tame (ok : r.Ok W E) (T : Tame W r.G) (hk : k ≤ r.cs.length) (hu : 1 ≤ quota W.n r.G.N.S) : ∀ P ∈ (clk W r k).parts, Tame W P.G := by
  intro P hP
  have co := clock_ok ok.truth hu ok.right hk
  obtain ⟨f, g⟩ := co.good P hP
  have right := f.right
  have l1 : 0 ≤ P.G.I.d := right.place.labels.1
  have l2 : P.G.I.e ≤ (W.n : ℤ) := right.place.labels.2.2
  have S1 := (sizes_plain ok.nums.2).2.2
  have len : P.G.Z.length ≤ W.n := by rw [right.list]; exact Fixed.pts_le ok.truth right.place _
  have sz : ∀ m, m ≤ W.n → sizeOf r.G.N.S m ≤ W.n + 1 := fun m hm => (size_small S1).trans (by omega)
  have x : P.G.x ≤ W.n + 1 := by
    unfold Part.Good at g
    split at g
    · rw [g.2.2]; omega
    · rw [g.2.2]; exact sz _ len
    · rw [g.2]; exact sz _ len
    all_goals first | (rw [g.2]; omega) | exact g.elim
  rcases List.mem_append.1 hP with q | q
  · have z := clock_zero (paper (quota W.n r.G.N.S)) r k hk P q
    have fl := clock_flat (paper (quota W.n r.G.N.S)) r k hk P q
    have kd : P.kind = .leaf ∨ P.kind = .cross := by
      have : ∀ {T : Tree} {d e : ℤ}, T.Ok (quota W.n r.G.N.S) W r.G (r.saved k) (r.date k) (r.fin k) d e → ∀ P ∈ T.parts, P.kind = .leaf ∨ P.kind = .cross := by
        intro T
        induction T with
        | leaf Q => intro d e x V hV; rw [List.mem_singleton.1 hV]; exact Or.inl x.2.2.1.1
        | cross Q lo hi ih ih' =>
          intro d e x V hV
          rcases List.mem_cons.1 hV with rfl | hV
          · exact Or.inr x.2.2.1.1
          · rcases List.mem_append.1 hV with hV | hV
            · exact ih x.2.2.2.2.1 V hV
            · exact ih' x.2.2.2.2.2 V hV
      exact this co.tree P q
    unfold Part.Good at g
    rcases kd with a | a <;> rw [a] at g
    · exact ⟨by rw [z], by rw [z, g.1]; simp only [List.length_nil]; omega, x, by rw [fl a]; exact ⟨le_rfl, Int.natCast_nonneg _⟩⟩
    · exact ⟨by rw [z], by rw [z, g.1]; simp only [List.length_nil]; omega, x, by have := g.2.1; omega⟩
  · obtain ⟨D₀, Z, x', e⟩ := (co.start P (Option.mem_toList.1 q)).given
    rw [e] at x ⊢
    exact ⟨T.first, T.last, x, T.mid⟩

/-- The events of a right life. -/
theorem told_in {L : Life} (R : L.Right W) (hW : W.Ok b) (hM : 12 * W.n + 5 ≤ M) (now : L.now ≤ M) : evsIn M (evs L.cs) := by
  have e := Right.evs R
  have len : (evs L.cs).length ≤ M := by rw [e, Place.dated_len R.span.1]; exact (own_few _ _ _).trans now
  refine ⟨len, fun v hv => ⟨?_, ?_⟩⟩
  · obtain ⟨c, hc, q⟩ := List.mem_filterMap.1 hv
    obtain ⟨w, -, rfl⟩ := Option.map_eq_some_iff.1 q
    exact (R.inside c hc).2.trans now
  · have m : v.2 ∈ L.G.I.own W L.G.I.D₀ L.now := by
      rw [← dated_snd L.G.I R.span.1, ← e]; exact List.mem_map_of_mem hv
    obtain ⟨a1, a2, a3, a4⟩ := of_decide_eq_true (List.mem_filter.1 m).2
    have s1 := R.place.slab; have s2 := R.place.labels; have X := hW.pos.2
    constructor <;> rw [abs_le] <;> omega

theorem evsIn.part {l l' : List (ℕ × Ev)} (h : evsIn M l) (len : l'.length ≤ l.length) (s : ∀ v ∈ l', v ∈ l) : evsIn M l' := ⟨len.trans h.1, fun v hv => h.2 v (s v hv)⟩

end RangeLIS.Short.Clock
