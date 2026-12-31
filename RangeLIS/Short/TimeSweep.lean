import RangeLIS.Short.TimeSave

/-!
# Short proof, the bill: the sweeps

**Paper:** `lem:units` (c): "the sizes of all crossing units inside have the sum `≤ K x`"; `lem:structure-time`: "By lem:units (c) all sweeps of one save cost `≤ K g² S R`".

* **`sizes_sum`**: the sizes of the crossings of a height tree have at most the sum `2 (ℓ + 1) ⌊P/S²⌋`, where `P` counts the points that were ever there;
* `renew_total`: if at each save the weights of the present units have at most the sum `A`, then `q` saves cost at most `q A`, whatever is replaced.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Clock

open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve.Ind (Place Truth)

variable {b u τ D ℓ k : ℕ} {W : Truth} {G : Given} {fin : Prop} {r : Life}

/-- `x` for a crossing. -/
def crossW (κ : Kind) (G : Given) : ℕ := if κ = .cross then G.x else 0
/-- One for a starting unit with a leg calculation. -/
def legW (κ : Kind) (_ : Given) : ℕ := if κ = .leg then 1 else 0

/-- **lem:units (c)** for one height tree. -/
theorem sizes_sum (hW : W.Ok b) (hS : 1 ≤ G.N.S) : ∀ {t : Tree} {d e : ℤ} (ℓ : ℕ), t.Ok u W G τ D fin d e → e - d < 2 ^ ℓ →
    t.sum (fun U => crossW U.kind U.G) ≤ 2 * (ℓ + 1) * (told' W G.I D d e / G.N.S ^ 2) := by
  intro t
  induction t with
  | leaf U =>
    rintro d e ℓ ⟨-, -, x, -⟩ hl
    rw [Tree.sum_leaf]; unfold crossW; rw [x.1]; exact Nat.zero_le _
  | cross U lo hi ih ih' =>
    rintro d e ℓ ⟨h, f, x, y, a, a'⟩ hl
    rw [Tree.sum_cross]
    obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by
      rcases ℓ with _ | m
      · have := y.1; simp at hl; omega
      · rfl⟩
    rw [pow_succ] at hl
    have i := ih m a (by omega)
    have i' := ih' m a' (by omega)
    have q0 : 0 < G.N.S ^ 2 := by positivity
    have t1 := told_pop hW y.2
    have t2 : U.G.Z.length ≤ told' W G.I D d e := by have := f.told hW; rw [h.1, h.2] at this; omega
    have t3 := (Nat.add_div_le_add_div _ _ _).trans (Nat.div_le_div_right (c := G.N.S ^ 2) (told_split (W := W) (G := G) (D := D) (d := d) (m := (d + e + 1) / 2 - 1) (m' := (d + e + 1) / 2) (e := e) (by omega) (by omega) (by omega)))
    have x1 : crossW U.kind U.G ≤ 2 * (told' W G.I D d e / G.N.S ^ 2) := by
      unfold crossW; rw [ite_eq_left x.1, x.2.2.1, f.same.1]
      have h1 : 1 ≤ told' W G.I D d e / G.N.S ^ 2 := (Nat.one_le_div_iff q0).2 t1.le
      have h2 : (U.G.Z.length + G.N.S ^ 2 - 1) / G.N.S ^ 2 ≤ told' W G.I D d e / G.N.S ^ 2 + 1 := by
        rw [← Nat.add_div_right _ q0]; exact Nat.div_le_div_right (by omega)
      unfold sizeOf; omega
    have t4 := Nat.mul_le_mul_left (2 * (m + 1)) t3
    rw [Nat.mul_add] at t4
    have e1 : 2 * (m + 1 + 1) * (told' W G.I D d e / G.N.S ^ 2) = 2 * (m + 1) * (told' W G.I D d e / G.N.S ^ 2) + 2 * (told' W G.I D d e / G.N.S ^ 2) := by ring
    rw [e1]; omega

/-! ### Weights at the saves -/

variable (w : Kind → Given → ℕ)

/-- The weight of a job for each save that it finished. -/
def Job.tolls (J : Job) : ℕ := J.life.finishes J.len * w J.kind J.life.G
def tolls (Js : List Job) : ℕ := (Js.map (Job.tolls w)).sum
def Part.tolls (U : Part) : ℕ := (⟨U.kind, ⟨U.G, U.cs, 0⟩⟩ : Job).tolls w

variable {w}

theorem tolls_append (A B : List Job) : tolls w (A ++ B) = tolls w A + tolls w B := by unfold tolls; rw [List.map_append, List.sum_append]

theorem tolls_push {κ : Kind} {cs : List (ℕ × Cmd)} {c : ℕ × Cmd} {now : ℕ} : (⟨κ, ⟨G, cs ++ [c], now⟩⟩ : Job).tolls w = (⟨κ, ⟨G, cs, 0⟩⟩ : Job).tolls w + if c.2.isFinish then w κ G else 0 := by
  unfold Job.tolls Life.finishes Job.len; dsimp only
  rw [List.take_length, List.take_length, List.countP_append]
  cases h : c.2.isFinish <;> simp [h, Nat.add_mul]

/-- The structures of lem:fixed have no weight. -/
theorem part_tolls (hw : ∀ G, w .fixTrans G = 0 ∧ w .fixLeg G = 0) (U : Part) : tolls w (U.jobs D) = U.tolls w := by
  have f : ∀ L, (⟨U.fixKind, L⟩ : Job).tolls w = 0 := fun L => by
    unfold Job.tolls Part.fixKind; dsimp only; split <;> simp [hw]
  unfold Part.jobs tolls
  cases U.sus with
  | none => simp; rfl
  | some q => simp [f]; rfl

theorem event_tolls {R : Rule} {v : Ev} (U : Part) : (U.event R τ D v).tolls w = U.tolls w := by
  have a : ∀ c : List (ℕ × Cmd), (⟨U.kind, ⟨U.G, c ++ [(D, .event v)], 0⟩⟩ : Job).tolls w = (⟨U.kind, ⟨U.G, c, 0⟩⟩ : Job).tolls w := fun c => by rw [tolls_push]; simp [Cmd.isFinish]
  unfold Part.event; split
  · rfl
  · dsimp only; split_ifs <;> exact a _

theorem finish_tolls {R : Rule} (U : Part) : (U.finish R τ D).tolls w ≤ U.tolls w + w U.kind U.G := by
  unfold Part.finish; dsimp only
  by_cases q : U.sus.isNone ∧ R.tired U.age U.G.x
  · rw [ite_eq_left q]; exact Nat.le_add_right _ _
  · rw [ite_eq_right q]; split
    · exact Nat.le_add_right _ _
    · split_ifs
      · exact Nat.le_add_right _ _
      · unfold Part.tolls; dsimp only; rw [tolls_push]; exact le_rfl

theorem renew_tolls (U : Part) : (U.renew D).tolls w = U.tolls w := by
  unfold Part.renew; split_ifs
  · rfl
  · unfold Part.tolls; dsimp only; rw [tolls_push]; simp [Cmd.isFinish]

theorem new_tolls {κ : Kind} {H : Given} {n : ℕ} {q : Option Fix} : (⟨κ, H, [], n, q⟩ : Part).tolls w = 0 := by unfold Part.tolls Job.tolls Life.finishes; simp

theorem build_tolls : ∀ (f : ℕ) {d e : ℤ} {Z : List PaperText.Below.Pt}, (build G D f d e Z).sum (Part.tolls w) = 0
  | 0, d, e, Z => by unfold build; rw [Tree.sum_leaf]; exact new_tolls
  | f + 1, d, e, Z => by
    unfold build; split_ifs
    · rw [Tree.sum_leaf]; exact new_tolls
    · dsimp only; rw [Tree.sum_cross, build_tolls f, build_tolls f]; exact new_tolls

theorem tree_event_tolls {R : Rule} {v : Ev} : ∀ t : Tree, (t.event R τ D v).sum (Part.tolls w) = t.sum (Part.tolls w)
  | .leaf U => by unfold Tree.event; split_ifs <;> simp only [Tree.sum_leaf, event_tolls]
  | .cross U lo hi => by unfold Tree.event; split_ifs <;> simp only [Tree.sum_cross, event_tolls, tree_event_tolls lo, tree_event_tolls hi]

theorem tree_finish_tolls {R : Rule} : ∀ t : Tree, (t.finish R τ D).sum (Part.tolls w) ≤ t.sum (Part.tolls w) + t.sum fun U => w U.kind U.G
  | .leaf U => by unfold Tree.finish; simp only [Tree.sum_leaf]; exact finish_tolls U
  | .cross U lo hi => by
    have i := tree_finish_tolls (R := R) lo
    have i' := tree_finish_tolls (R := R) hi
    have i₀ := finish_tolls (w := w) (R := R) (τ := τ) (D := D) U
    unfold Tree.finish; simp only [Tree.sum_cross]; omega

theorem deads_tolls (hw : ∀ G, w .fixTrans G = 0 ∧ w .fixLeg G = 0) (U : Part) (Us : List Part) : tolls w (deads D (U :: Us)) = (if U.sus.isSome then U.tolls w else 0) + tolls w (deads D Us) := by
  rw [deads_cons, tolls_append]; split_ifs
  · rw [part_tolls hw]
  · rfl

theorem tree_renew_tolls (hw : ∀ G, w .fixTrans G = 0 ∧ w .fixLeg G = 0) : ∀ t : Tree, tolls w (deads D t.parts) + (t.renew D G).sum (Part.tolls w) ≤ t.sum (Part.tolls w)
  | .leaf U => by
    show tolls w (deads D [U]) + _ ≤ _
    rw [deads_tolls hw, Tree.sum_leaf]
    unfold Tree.renew
    cases U.sus with
    | none => rw [Tree.sum_leaf, renew_tolls]; simp [deads, tolls]
    | some q => dsimp only; rw [build_tolls]; simp [deads, tolls]
  | .cross U lo hi => by
    have i := tree_renew_tolls hw lo
    have i' := tree_renew_tolls hw hi
    show tolls w (deads D (U :: (lo.parts ++ hi.parts))) + _ ≤ _
    rw [deads_tolls hw, deads_append, tolls_append]
    unfold Tree.renew
    rw [Tree.sum_cross, Tree.sum_cross]
    have k : (if U.sus.isSome then U.tolls w else 0) + (Tree.recross D G U).tolls w ≤ U.tolls w := by
      unfold Tree.recross
      cases U.sus with
      | none => dsimp only; rw [renew_tolls]; simp
      | some q => dsimp only; unfold treePart; rw [new_tolls]; simp
    omega

end RangeLIS.Short.Clock
