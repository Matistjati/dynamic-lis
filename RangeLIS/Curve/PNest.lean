import RangeLIS.Curve.PRoleStatements

/-!
# A node of a starting tree is a row of P4

**Paper:** `lem:sources`, `lem:row`.

`Nest.Ok.slots`: the sources of a node lie in its slab.  `Nest.Ok.row`: the row of a node is a row of physical names (`Low.Src.Ok`), so all assumptions of P4 are true for it.  `Served.desk`: the services of a role serve the row.
`counts_le`: "At a tree depth sum the event counts of parent nodes, which are on disjoint slabs".
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Pass

open RangeLIS.PaperText.Below
open RangeLIS.Curve.Net (Role Visit)
open RangeLIS.Curve.Low (scores)
open RangeLIS.BelowHalf.Meet (Shape Mat)
open Steps

/-! ### Sources and events -/

variable {W : Field} {F : ℕ} {w y lo hi : ℤ}

theorem Field.Good.sub (h : W.Good lo hi) {lo' hi' : ℤ} (h1 : lo ≤ lo') (h2 : hi' ≤ hi) : W.Good lo' hi' :=
  ⟨h.one, h.run, fun i i' a b c => h.order i i' (h1.trans a) b (c.trans h2), fun i a b => h.labels i (h1.trans a) (b.trans h2)⟩

theorem Tools.Good.sub {ν : Type} {T : Tools ν} {κ : ℕ} (h : T.Good W lo hi κ) {lo' hi' : ℤ} (h1 : lo ≤ lo') (h2 : hi' ≤ hi) : T.Good W lo' hi' κ :=
  ⟨h.ends, fun i a b => h.low i (h1.trans a) (b.trans h2)⟩

theorem countP_two {α : Type} (p q r : α → Bool) (h : ∀ x, p x = true → r x = true) (h' : ∀ x, q x = true → r x = true) (h'' : ∀ x, p x = true → q x = true → False) : ∀ L : List α, L.countP p + L.countP q ≤ L.countP r
  | [] => by simp
  | x :: L => by
    have ih := countP_two p q r h h' h'' L
    have a := h x; have b := h' x; have c := h'' x
    simp only [List.countP_cons]
    cases hp : p x <;> cases hq : q x <;> cases hr : r x <;> simp_all <;> omega

theorem Field.count_add {x₀ x₁ x₂ : ℤ} (h : x₀ ≤ x₁) (h' : x₁ ≤ x₂) : W.count x₀ x₁ + W.count x₁ x₂ ≤ W.count x₀ x₂ :=
  countP_two _ _ _ (fun e q => by rw [decide_eq_true_eq] at q ⊢; exact ⟨q.1, q.2.1.trans h', q.2.2⟩) (fun e q => by rw [decide_eq_true_eq] at q ⊢; exact ⟨lt_of_le_of_lt h q.1, q.2⟩)
    (fun e q q' => by rw [decide_eq_true_eq] at q q'; exact absurd q'.1 (not_lt.2 q.2.1)) _

theorem Field.count_mono {x₀ x₁ y₀ y₁ : ℤ} (h : y₀ ≤ x₀) (h' : x₁ ≤ y₁) : W.count x₀ x₁ ≤ W.count y₀ y₁ :=
  List.countP_mono_left fun e _ q => by rw [decide_eq_true_eq] at q ⊢; exact ⟨lt_of_le_of_lt h q.1, q.2.1.trans h', q.2.2⟩

/-! ### The cuts of a node -/

theorem down_all {g : ℕ} {a : ℕ → ℤ} (h : ∀ k < g, a (k + 1) ≤ a k) {k m : ℕ} (hkm : k ≤ m) (hm : m ≤ g) : a m ≤ a k := by
  induction m, hkm using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact (h m (by omega)).trans (ih (by omega))

theorem up_all {g : ℕ} {c : ℕ → ℤ} (h : ∀ k < g, c k ≤ c (k + 1)) {k m : ℕ} (hkm : k ≤ m) (hm : m ≤ g) : c k ≤ c m := by
  induction m, hkm using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact (ih (by omega)).trans (h m (by omega))

/-- Every source begins at one cut. -/
theorem start_exists {g : ℕ} {a : ℕ → ℤ} {n₁ i : ℤ} (h : ∀ k < g, a (k + 1) ≤ a k) (h1 : a g ≤ i) (h2 : i ≤ n₁) : ∃ k ≤ g, a k ≤ i ∧ i ≤ top n₁ a k ∧ ∀ k' < k, i < a k' := by
  classical
  have hex : ∃ k, a k ≤ i := ⟨g, h1⟩
  refine ⟨Nat.find hex, Nat.find_min' hex h1, Nat.find_spec hex, ?_, fun k' hk' => not_le.1 (Nat.find_min hex hk')⟩
  match hk : Nat.find hex with
  | 0 => exact h2
  | k + 1 => have := Nat.find_min hex (m := k) (by omega); show i ≤ a k - 1; omega

theorem top_le {g : ℕ} {a : ℕ → ℤ} {n₁ : ℤ} (h : ∀ k < g, a (k + 1) ≤ a k) (h0 : a 0 ≤ n₁ + 1) {k : ℕ} (hk : k ≤ g) : top n₁ a k ≤ n₁ := by
  cases k with
  | zero => exact le_rfl
  | succ k => have := down_all (a := a) h (Nat.zero_le k) (by omega); show a k - 1 ≤ n₁; omega

/-- "At a tree depth sum the event counts of parent nodes, which are on disjoint slabs." -/
theorem counts_le {cut : ℕ → ℤ} : ∀ g : ℕ, w ≤ cut 0 → (∀ k < g, cut k ≤ cut (k + 1)) → ∑ k ∈ Finset.range (g + 1), W.count (west w cut k) (cut k) ≤ W.count w (cut g)
  | 0, _, _ => by rw [Finset.sum_range_one]; exact le_rfl
  | g + 1, h0, h => by
    rw [Finset.sum_range_succ]
    have h1 := counts_le g h0 fun k hk => h k (by omega)
    have h2 := up_all (c := cut) h (Nat.zero_le g) (by omega)
    exact (Nat.add_le_add_right h1 _).trans (Field.count_add (h0.trans h2) (h g (Nat.lt_succ_self g)))

theorem sum_range_list (f : ℕ → ℕ) : ∀ g, ((List.range g).map f).sum = ∑ k ∈ Finset.range g, f k
  | 0 => rfl
  | g + 1 => by rw [List.range_succ, List.map_append, List.sum_append, sum_range_list f g, Finset.sum_range_succ]; simp

theorem sum_flatMap_list {α : Type} (f : α → ℕ) (A : ℕ → List α) : ∀ L : List ℕ, ((L.flatMap A).map f).sum = (L.map fun k => ((A k).map f).sum).sum
  | [] => rfl
  | k :: L => by rw [List.flatMap_cons, List.map_append, List.sum_append, sum_flatMap_list f A L, List.map_cons, List.sum_cons]

namespace Nest

theorem allow_row {PG : Role → ℕ} {h g : ℕ} {w' : ℤ} {cut a : ℕ → ℤ} {n₁ : ℤ} {id : ℕ → ℕ} {kid : ℕ → Nest h} :
    (row w' g cut a n₁ id kid).allow PG = ∑ k ∈ Finset.range g, PG (roleOf cut a n₁ id k) + ∑ k ∈ Finset.range (g + 1), (kid k).allow PG := by
  unfold allow
  rw [roles, List.map_append, List.sum_append, List.map_map, sum_flatMap_list, sum_range_list, sum_range_list]; rfl

theorem Tight.width {h : ℕ} {N : Nest h} (hN : N.Tight F) (hF : 1 ≤ F) : N.width + 1 ≤ F := by
  cases N with
  | zero => exact hF
  | row => exact hN.1

theorem Tight.below {h : ℕ} {N : Nest h} (hN : N.Tight F) : N.Below F := by
  cases N with
  | zero => trivial
  | row => exact hN.2.2

/-! ### Right trees -/

theorem Ok.le : ∀ {h : ℕ} {N : Nest h} {w y lo hi : ℤ}, N.Ok W w y lo hi → w ≤ y
  | _, zero, _, _, _, _, h => h.1
  | _, row w' g cut a n₁ id kid, w, y, lo, hi, h => by
    obtain ⟨⟨-, rfl, -⟩, h1, h2⟩ := h
    exact (Ok.le (h2 0 (Nat.zero_le g))).trans (up_all (c := cut) (fun k hk => (h1 k hk).1.le) (Nat.zero_le g) le_rfl)

/-- The facts on the cuts of a node. -/
structure Cuts (W : Field) (w : ℤ) (g : ℕ) (cut a : ℕ → ℤ) (n₁ : ℤ) : Prop where
  some : a g ≤ n₁
  last : a 0 ≤ n₁ + 1
  names : ∀ k < g, a (k + 1) ≤ a k
  first : w ≤ cut 0
  cuts : ∀ k < g, cut k ≤ cut (k + 1)
  slots : ∀ k ≤ g, ∀ i, a k ≤ i → i ≤ top n₁ a k → west w cut k ≤ (W.p i).1 ∧ (W.p i).1 ≤ cut k

theorem west_ge {g : ℕ} {cut : ℕ → ℤ} (h0 : w ≤ cut 0) (h : ∀ k < g, cut k ≤ cut (k + 1)) {k : ℕ} (hk : k ≤ g) : w ≤ west w cut k := by
  cases k with
  | zero => exact le_rfl
  | succ k => exact h0.trans (up_all (c := cut) h (Nat.zero_le k) (by omega))

theorem Cuts.all {g : ℕ} {cut a : ℕ → ℤ} {n₁ : ℤ} (h : Cuts W w g cut a n₁) {i : ℤ} (h1 : a g ≤ i) (h2 : i ≤ n₁) : w ≤ (W.p i).1 ∧ (W.p i).1 ≤ cut g := by
  obtain ⟨k, hk, a1, a2, -⟩ := start_exists h.names h1 h2
  obtain ⟨b1, b2⟩ := h.slots k hk i a1 a2
  exact ⟨(west_ge h.first h.cuts hk).trans b1, b2.trans (up_all (c := cut) h.cuts hk le_rfl)⟩

theorem Ok.slots : ∀ {h : ℕ} {N : Nest h} {w y lo hi : ℤ}, N.Ok W w y lo hi → ∀ i, lo ≤ i → i ≤ hi → w ≤ (W.p i).1 ∧ (W.p i).1 ≤ y
  | _, zero, _, _, _, _, h, i, h1, h2 => by
    obtain ⟨a1, a2, a3⟩ := h
    have e : i = _ := le_antisymm (h2.trans a2) h1
    rw [e, a3 (le_antisymm (h1.trans h2) a2)]; exact ⟨a1, le_rfl⟩
  | _, row w' g cut a n₁ id kid, w, y, lo, hi, h, i, h1, h2 => by
    obtain ⟨⟨-, rfl, rfl, rfl, h0, h0'⟩, h3, h4⟩ := h
    exact Cuts.all (g := g) (cut := cut) (a := a) ⟨h0, h0', fun k hk => (h3 k hk).2, Ok.le (h4 0 (Nat.zero_le g)), fun k hk => (h3 k hk).1.le, fun k hk i a1 a2 => Ok.slots (h4 k hk) i a1 a2⟩ h1 h2

theorem Ok.cuts {h g : ℕ} {w' : ℤ} {cut a : ℕ → ℤ} {n₁ : ℤ} {id : ℕ → ℕ} {kid : ℕ → Nest h} (hN : (row w' g cut a n₁ id kid).Ok W w y lo hi) : Cuts W w g cut a n₁ := by
  obtain ⟨⟨-, rfl, rfl, rfl, h0, h0'⟩, h3, h4⟩ := hN
  exact ⟨h0, h0', fun k hk => (h3 k hk).2, Ok.le (h4 0 (Nat.zero_le g)), fun k hk => (h3 k hk).1.le, fun k hk i a1 a2 => Ok.slots (h4 k hk) i a1 a2⟩

end Nest

/-! ### The row of a node -/

/-- The physical names of a node. -/
def Field.src (W : Field) (g : ℕ) (cut a : ℕ → ℤ) (n₁ : ℤ) : Low.Src := ⟨g, cut, W.d, W.e, n₁, a, W.p, W.P, W.es⟩

variable {g : ℕ} {cut a : ℕ → ℤ} {n₁ : ℤ}

theorem Nest.Cuts.ok (h : Nest.Cuts W w g cut a n₁) (hW : W.Good (a g) n₁) : (W.src g cut a n₁).Ok w where
  one := hW.one
  run := hW.run
  cuts := h.cuts
  names := h.names
  begun k hk i h1 h2 := by
    have hk : k ≤ g := hk
    obtain ⟨m, hm, a1, a2, a3⟩ := start_exists h.names ((down_all (a := a) h.names hk le_rfl).trans h1) h2
    have : m ≤ k := by by_contra c; exact absurd h1 (not_le.2 (a3 k (by omega)))
    exact (h.slots m hm i a1 a2).2.trans (up_all (c := cut) h.cuts this hk)
  order i i' h1 h2 h3 := by
    rcases eq_or_lt_of_le h2 with rfl | h2
    · exact ⟨le_rfl, le_rfl⟩
    · have := hW.order i i' h1 h2 h3; exact ⟨this.1, this.2.le⟩
  labels := hW.labels
  west i h1 h2 := (h.all h1 h2).1

/-- **The assumptions of P4 are true for a node**: `D` are the events in its slab. -/
theorem Nest.Cuts.good (h : Nest.Cuts W w g cut a n₁) (hW : W.Good (a g) n₁) : (W.src g cut a n₁).row.Good (W.count w (cut g)) := (h.ok hW).good le_rfl

/-- **The services of a role serve every node that has it.** -/
theorem Served.desk {ν : Type} {Note : Role → ℤ → ℤ → ν → Prop} {κ φ : ℕ} {id : ℕ → ℕ} {Q : Desk ν} {k P D : ℕ} (h : Served W Note κ φ w (roleOf cut a n₁ id k) Q P) (hD : W.count w (cut (k + 1)) ≤ D) :
    Q.Good (W.src g cut a n₁).row (Note (roleOf cut a n₁ id k)) k κ φ D (W.count (cut k) (cut (k + 1))) P where
  points L o hL := by
    obtain ⟨h1, h2⟩ := h.points L o fun p hp => ⟨(hL p hp).pair, (hL p hp).sites, (hL p hp).holds, (hL p hp).runs⟩
    refine ⟨h1, h2.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ ?_) _)⟩
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left hD _) _) _
  frozen L o hL := h.frozen L o hL
  before := h.before
  screen := h.screen

end RangeLIS.Curve.Pass
