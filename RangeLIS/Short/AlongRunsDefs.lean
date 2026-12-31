import RangeLIS.Short.AlongPoints

/-!
# The short proof, §11.3: lem:along (b), the program and one turn of its list

"We halve the intervals `Z_j` again and again, all at the same time. At each depth we first solve all ends of the present intervals by (a). The intervals of rows are cut at the best rows of the solved columns on both sides, so they form an
ordered list. An interval `[z',z'']` with at most two columns is finished: both values are known, and we record them separately. A longer interval is finished if `Δg_{i_j}` is equal at both ends, `ΔF_{i_j}` is constant on the hull `W`, the
service returns a constant for `Δσ` on `W × [z',z'']`, and lem:hull applies with `X = W`. The old least best rows come from the old live maxima. … At the end we join neighbouring runs."

| text | here |
|---|---|
| a solved end: column, present and old least best row, `Δg` | `End`; `EndOk` |
| a present interval with its hull `W = [a.s, b.s]` and the runs of `ΔF` on `W` | `Strip`; `StripOk` |
| finished? | `Strip.judge` (the test of lem:hull is `Item.accept`) |
| the middle columns, solved by (a) and the old live maxima | `askT`, `endsT` |
| one depth; all depths; joining | `runStep`; `runsT` |

An end belongs to the intervals on both sides of it, so the answer of an interval leaves its last column out; the last column of `Z_j` is added at the end.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Steps
open RangeLIS.Curve
open RangeLIS.BelowHalf.Meet (Shape Mat Rising Top Wins)
open RangeLIS.BelowHalf.Store (Splits)
open OldRow (Old Req)

/-- A solved column `z`: its present and its old least best row, and the change of the maximum. -/
structure End where
  (z s o d : ℤ)

/-- An interval of columns `a.z … b.z` of the input `i`, both ends solved; `runs`: `ΔF_i` on the hull `a.s … b.s`. -/
structure Strip where
  i : ℤ
  (a b : End)
  runs : List Piece

/-- `ΔF` is constant if there is one run. -/
def constOf : List Piece → Option ℤ
  | [p] => some p.2.2
  | _ => none

/-- The box of the interval and what is known of it; `t`: the answer of the service. -/
def Strip.item (S : Strip) (t : Option ℤ) : Item := ⟨⟨S.i, S.i, S.a.z, S.b.z⟩, S.a.s, S.b.s, S.a.o, S.b.o, constOf S.runs, t, S.a.d, S.b.d⟩

/-- The box for the service: hull × columns. -/
def Strip.box (S : Strip) : Box := ⟨S.a.s, S.b.s, S.a.z, S.b.z⟩

/-- The runs of `Δg` on `a.z … b.z - 1`, if the interval is finished. -/
def Strip.judge (S : Strip) (t : Option ℤ) : Option (List Piece) :=
  if S.a.z = S.b.z then some []
  else if S.b.z ≤ S.a.z + 1 then some [(S.a.z, S.a.z, S.a.d)]
  else (S.item t).accept.map fun c => [(S.a.z, S.b.z - 1, c)]

/-- The request for the middle column. -/
def Strip.ask (S : Strip) : Req := ⟨S.i, (S.a.z + S.b.z) / 2, S.a.s, S.b.s, S.runs⟩

def askT : List Strip → List (Option ℤ) → Steps (List Req)
  | S :: L, t :: T => do
    tick
    let r ← askT L T
    return if (S.judge t).isSome then r else S.ask :: r
  | _, _ => do tick; return []

/-- The old maxima at the solved columns. -/
def endsT {τ : Type} (E : Old τ) : List Req → List (ℤ × ℤ) → Steps (List End)
  | R :: rs, p :: ps => do
    tick
    let s ← E.start R.i
    let o ← (E.live R.i).ask s R.z
    let r ← endsT E rs ps
    return ⟨R.z, p.1, o.2.1, p.2 - o.1⟩ :: r
  | _, _ => do tick; return []

/-- Columns are solved: (a), and the old live maxima. -/
def solveT {τ : Type} (E : Old τ) (X : Axis) (Q : Screen) (d W : ℕ) (rs : List Req) : Steps (List End) := do
  let A ← pointsT E X Q d W rs
  endsT E rs A

/-- Finished intervals give their runs, the others are cut at the solved middle, in columns and in rows. -/
def mixT : List Strip → List (Option ℤ) → List End → Steps (List (Turn Strip (List Piece) Unit))
  | S :: L, t :: T, es => do
    tick
    match S.judge t, es with
    | some B, es => do
      let r ← mixT L T es
      return .done B :: r
    | none, e :: es => do
      let P ← cutLowT e.s S.runs
      let R ← cutHighT e.s S.runs
      let r ← mixT L T es
      return .split ⟨S.i, S.a, e, P⟩ ⟨S.i, e, S.b, R⟩ () :: r
    | none, [] => return []
  | _, _, _ => do tick; return []

/-- One depth. -/
def runStep {τ : Type} (E : Old τ) (X : Axis) (Q : Screen) (d W : ℕ) (L : List Strip) : Steps (List (Turn Strip (List Piece) Unit)) := do
  let B ← mapL Strip.box L
  let T ← Q.test B
  let rs ← askT L T
  let es ← solveT E X Q d W rs
  mixT L T es

/-! ### What is right -/

section
variable (X : Axis) (F σ g F' σ' g' : Mat)

/-- The numbers of a solved column of the input `i`. -/
structure EndOk (i : ℤ) (e : End) : Prop where
  has : X.Has i e.z
  new : First X F' σ' g' i e.z e.s
  old : First X F σ g i e.z e.o
  gain : e.d = g' i e.z - g i e.z

structure StripOk (S : Strip) : Prop where
  fst : EndOk X F σ g F' σ' g' S.i S.a
  lst : EndOk X F σ g F' σ' g' S.i S.b
  le : S.a.z ≤ S.b.z
  runs : Splits (fun s => F' S.i s - F S.i s) S.b.s S.a.s S.runs

/-- The order of the intervals. -/
def Strip.Before (S S' : Strip) : Prop := S.i ≤ S'.i ∧ S.b.z ≤ S'.a.z

/-- The answer of the service. -/
def ServOk (S : Strip) (t : Option ℤ) : Prop := ∀ c ∈ t, ∀ s z, S.box.Has s z → σ' s z - σ s z = c

end

variable {X : Axis} {F σ g F' σ' g' : Mat}

theorem EndOk.up (P' : Product X F' σ' g') {i i' : ℤ} {e e' : End} (h : EndOk X F σ g F' σ' g' i e) (h' : EndOk X F σ g F' σ' g' i' e') (hi : i ≤ i') (hz : e.z ≤ e'.z) : e.s ≤ e'.s :=
  h.new.le P' h.has h'.has hi hz h'.new.1

theorem StripOk.rows (P' : Product X F' σ' g') {S : Strip} (h : StripOk X F σ g F' σ' g' S) : S.a.s ≤ S.b.s := h.fst.up P' h.lst le_rfl h.le

theorem splits_pos {f : ℤ → ℤ} {l r : ℤ} {P : List Piece} (h : Splits f r l P) (le : l ≤ r) : 1 ≤ P.length := by
  cases P with
  | nil => exact absurd h (not_lt.2 le)
  | cons p P => simp

theorem constOf_some {f : ℤ → ℤ} {l r : ℤ} {P : List Piece} (h : Splits f r l P) {c : ℤ} (hc : c ∈ constOf P) : ∀ s, l ≤ s → s ≤ r → f s = c := by
  match P, h, hc with
  | [p], h, hc =>
    simp only [constOf, Option.mem_def, Option.some.injEq] at hc
    obtain ⟨-, h2, h3⟩ := h
    have h3 : r < p.2.1 + 1 := h3
    intro s s1 s2
    rw [h2 s s1 (by omega), hc]

/-- One place is in one run only: cutting makes at most one run more. -/
theorem cut_length {f : ℤ → ℤ} {h q : ℤ} : ∀ {P : List Piece} {l : ℤ}, Splits f h l P → (cutLow q P).length + (cutHigh q P).length ≤ P.length + 1
  | [], _, _ => by simp [cutLow, cutHigh]
  | r :: P, l, ⟨h1, h2, h3⟩ => by
    have i := cut_length (q := q) h3
    rcases lt_or_ge r.2.1 q with c | c
    · have e : cutHigh q (r :: P) = cutHigh q P := by rw [cutHigh, List.filter_cons_of_neg (by simp only [decide_eq_true_eq]; omega)]; rfl
      have e2 : (cutLow q (r :: P)).length = (cutLow q P).length + 1 := by rw [cutLow, List.filter_cons_of_pos (by simp only [decide_eq_true_eq]; omega)]; simp [cutLow]
      rw [e, e2, List.length_cons]; omega
    · have e : cutLow q P = [] := cutLow_none (by omega) h3
      have e2 : (cutLow q (r :: P)).length ≤ 1 := by
        have : (cutLow q (r :: P)).length ≤ (cutLow q P).length + 1 := by
          simp only [cutLow, List.length_map, List.filter_cons]; split_ifs <;> simp
        rw [e] at this; simpa using this
      have := cutHigh_length q (r :: P)
      simp only [List.length_cons] at this ⊢; omega

/-- All runs of a list of intervals, and the breaks between them. -/
def stripRuns (L : List Strip) : ℕ := (L.map fun S => S.runs.length).sum
def breaks (L : List Strip) : ℕ := (L.map fun S => S.runs.length - 1).sum

theorem stripRuns_eq : ∀ {L : List Strip}, (∀ S ∈ L, 1 ≤ S.runs.length) → stripRuns L = breaks L + L.length
  | [], _ => rfl
  | S :: L, h => by
    have := stripRuns_eq fun S hS => h S (List.mem_cons_of_mem _ hS)
    have := h S List.mem_cons_self
    simp only [stripRuns, breaks, List.map_cons, List.sum_cons, List.length_cons] at *; omega

/-! ### The questions -/

theorem askT_mem : ∀ {L : List Strip} {T : List (Option ℤ)}, ∀ R ∈ (askT L T).val, ∃ S ∈ L, R = S.ask
  | [], T, R, h => by cases T <;> simp [askT] at h
  | S :: L, [], R, h => by simp [askT] at h
  | S :: L, t :: T, R, h => by
    have ih := askT_mem (L := L) (T := T)
    simp only [askT, val_bind, val_pure] at h
    split_ifs at h with c
    · obtain ⟨S', h1, h2⟩ := ih R h
      exact ⟨S', List.mem_cons_of_mem _ h1, h2⟩
    · rcases List.mem_cons.1 h with rfl | h
      · exact ⟨S, List.mem_cons_self, rfl⟩
      · obtain ⟨S', h1, h2⟩ := ih R h
        exact ⟨S', List.mem_cons_of_mem _ h1, h2⟩

theorem askT_num : ∀ {L : List Strip} {T : List (Option ℤ)}, L.length = T.length → (askT L T).val.length = (List.zipWith Strip.item L T).countP (fun I => I.accept.isNone && decide (I.box.c₁ + 1 < I.box.c₂)) ∧
    runsOf (askT L T).val ≤ stripRuns L ∧ (askT L T).cost = L.length + 1
  | [], [], _ => ⟨rfl, le_rfl, rfl⟩
  | S :: L, t :: T, h => by
    obtain ⟨i1, i2, i3⟩ := askT_num (L := L) (T := T) (by simpa using h)
    have key : (S.judge t).isSome = !((S.item t).accept.isNone && decide ((S.item t).box.c₁ + 1 < (S.item t).box.c₂)) := by
      have e1 : (S.item t).box.c₁ = S.a.z := rfl
      have e2 : (S.item t).box.c₂ = S.b.z := rfl
      rw [e1, e2, Strip.judge]
      split_ifs with a b
      · simp [a]
      · simp [show ¬S.a.z + 1 < S.b.z by omega]
      · have : S.a.z + 1 < S.b.z := by omega
        cases (S.item t).accept <;> simp [this]
    simp only [askT, val_bind, cost_bind, cost_tick, val_pure, cost_pure, List.zipWith_cons_cons, List.countP_cons, stripRuns, List.map_cons, List.sum_cons, List.length_cons, i3, key] at i2 ⊢
    refine ⟨?_, ?_, by omega⟩
    · cases ((S.item t).accept.isNone && decide ((S.item t).box.c₁ + 1 < (S.item t).box.c₂)) <;> simp [i1]
    · split_ifs
      · omega
      · simp only [runsOf, List.map_cons, List.sum_cons] at i2 ⊢
        have : S.ask.runs = S.runs := rfl
        rw [this]; omega

/-- "The intervals of rows are cut at the best rows of the solved columns on both sides, so they form an ordered list." -/
theorem ask_listed (P' : Product X F' σ' g') {L : List Strip} {T : List (Option ℤ)} (ok : ∀ S ∈ L, StripOk X F σ g F' σ' g' S) (ord : L.Pairwise Strip.Before) : Listed X F F' σ' g' (askT L T).val := by
  have mid : ∀ S ∈ L, X.Has S.i S.ask.z ∧ S.a.z ≤ S.ask.z ∧ S.ask.z ≤ S.b.z := fun S hS => by
    have h := ok S hS
    have a := h.fst.has
    have b := h.lst.has
    have := h.le
    unfold Strip.ask Axis.Has at *
    simp only
    omega
  refine ⟨?_, fun R hR => ?_, fun R hR => ?_, fun R hR => ?_, fun R hR s hs => ?_⟩
  · clear mid
    induction L generalizing T with
    | nil => cases T <;> simp [askT]
    | cons S L ih =>
      cases T with
      | nil => simp [askT]
      | cons t T =>
        obtain ⟨o1, o2⟩ := List.pairwise_cons.1 ord
        have ih := ih (T := T) (fun S hS => ok S (List.mem_cons_of_mem _ hS)) o2
        simp only [askT, val_bind, val_pure]
        split_ifs
        · exact ih
        · refine List.pairwise_cons.2 ⟨fun R hR => ?_, ih⟩
          obtain ⟨S', h1, rfl⟩ := askT_mem R hR
          have a := ok S List.mem_cons_self
          have b := ok S' (List.mem_cons_of_mem _ h1)
          have := o1 S' h1
          have := a.lst.up P' b.fst this.1 this.2
          have := a.le
          have := b.le
          unfold Strip.Before Strip.ask at *
          simp only
          omega
  all_goals obtain ⟨S, hS, rfl⟩ := askT_mem R hR
  · exact (mid S hS).1
  · exact ⟨(best_iff.1 (ok S hS).fst.new.1).1.1.1, (best_iff.1 (ok S hS).lst.new.1).1.1.2⟩
  · exact (ok S hS).runs
  · obtain ⟨m1, m2, m3⟩ := mid S hS
    have h := ok S hS
    exact ⟨h.fst.new.le P' h.fst.has m1 le_rfl m2 hs.1, hs.le P' m1 h.lst.has le_rfl m3 h.lst.new.1⟩

end RangeLIS.Short
