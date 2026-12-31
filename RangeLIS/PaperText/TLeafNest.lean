import RangeLIS.PaperText.TLeafAsk
import RangeLIS.BelowHalf.PieceCEdit
import RangeLIS.BelowHalf.PieceCBuild

/-!
# The inner partition of a leaf, its state and its loops

* `NestAt`: the state is right for the points `Z`: the partition is that of the last build, and the structure of each term is right for the points of its span (`NodeAt`).  The potential is the sum of those of the terms.
* `nodes_edit`: the loop over the incident terms: the price of all of them is paid on average.  `sum_part`: the other terms keep their potential.
* **`nest_new`**: the build of all terms costs `Õ(m+S)` (the text has `Õ(S²)` for a leaf: "Initial and subsequent builds cost at most `Õ(S²)` each.").
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.PaperText.Below.Trade
open RangeLIS.Steps RangeLIS.BelowHalf RangeLIS.BelowHalf.Store
open WaveLIS (Point Sorted)
open RangeLIS.BelowHalf.Piece (Spot Setup Seat Turns Keep Imported Covered seat_of part_is tab_spec fill_spec fillAll_eq fillAll ids_nodup parts_few fit_lg massC perNode_bound sum_mul build_price)
open DynLIS.CubeOuter (Price lg)

variable {σs σl τ : Type} {K : BelowHalf.Piece.Inner σs σl} {O : PickOps σl τ} {V : Keep σs σl} {inv : RowInvQ σl τ} {PL PS R : Price} {A : Setup}

/-- A term of the inner partition: where it lies, and a rectangle has its starts below its ends. -/
theorem nest_seat (hA : A.Good) {e : Entry} (he : e ∈ (A.q.part A.Z₀).entries) : Seat A.q A.Z₀ e ∧ (e.term.kind = .high → e.term.h < e.term.v) :=
  ⟨seat_of hA.spot hA.holds he, fun h => ((part_is hA.spot hA.holds).entry e he).cross (by rw [h]; exact Kind.noConfusion)⟩

variable (K V inv PL R) in
/-- **The state `x` is right** for the points `Z`, at most `age` events after the build (`A`: the slab, and the points of the build), with the potential `φ`.  `F`: what the table holds; `J`: the potentials of the terms. -/
structure NestAt (A : Setup) (x : NestQ σs σl τ) (Z : List Point) (age φ : ℕ) : Prop where
  holds : A.q.Holds Z
  part : x.p = A.q.part A.Z₀
  tabs : ∃ (m : ℕ) (F : ℤ → Option (NodeQ σs σl τ)) (J : ℕ → ℕ), lg m + 2 ≤ 30 * lg A.q.n ∧ Table.Is 0 (m : ℤ) x.nodes F ∧ φ = ((A.q.part A.Z₀).entries.map fun e => J e.id).sum ∧
    ∀ e ∈ (A.q.part A.Z₀).entries, e.id ≤ m ∧ ∃ N, F e.id = some N ∧ NodeAt K V inv PL R A.q e (A.layers e) (band Z e.term.l e.term.w) age N (J e.id)

/-! ### The loop over the incident terms -/

theorem sum_same {l : List Entry} {f g : Entry → ℕ} (h : ∀ e ∈ l, f e = g e) : (l.map f).sum = (l.map g).sum := by rw [List.map_congr_left h]

theorem sum_part {p : Entry → Bool} {f g : Entry → ℕ} : ∀ l : List Entry, (∀ e ∈ l, p e = false → f e = g e) → (l.map f).sum + ((l.filter p).map g).sum = (l.map g).sum + ((l.filter p).map f).sum
  | [], _ => rfl
  | e :: l, h => by
    have ih := sum_part l fun x hx => h x (List.mem_cons_of_mem _ hx)
    cases hp : p e with
    | true => rw [List.filter_cons_of_pos hp]; simp only [List.map_cons, List.sum_cons]; omega
    | false =>
      have := h e List.mem_cons_self hp
      rw [List.filter_cons_of_neg (by simp [hp])]; simp only [List.map_cons, List.sum_cons]; omega

theorem nodes_edit {q : Spot} {z : Point} {up : Bool} {m C : ℕ} (good : Entry → NodeQ σs σl τ → ℕ → Prop) : ∀ (es : List Entry) (T : Table (NodeQ σs σl τ)) (F : ℤ → Option (NodeQ σs σl τ)) (J : ℕ → ℕ),
    Table.Is 0 (m : ℤ) T F → (es.map Entry.id).Nodup →
    (∀ e ∈ es, e.id ≤ m ∧ ∃ N, F e.id = some N ∧ ∃ φ', good e (nodeEdit K O q e.term z up N).val φ' ∧ (nodeEdit K O q e.term z up N).cost + φ' ≤ J e.id + C) →
    ∃ (F' : ℤ → Option (NodeQ σs σl τ)) (J' : ℕ → ℕ), Table.Is 0 (m : ℤ) (nodesEdit K O q z up es T).val F' ∧ (∀ e ∈ es, ∃ N', F' e.id = some N' ∧ good e N' (J' e.id)) ∧
      (∀ i : ℕ, (∀ e ∈ es, e.id ≠ i) → F' i = F i ∧ J' i = J i) ∧
      (nodesEdit K O q z up es T).cost + (es.map fun e => J' e.id).sum ≤ (es.map fun e => J e.id).sum + (es.length * (2 * (lg m + 2) + 1 + C) + 1)
  | [], T, F, J, H, _, _ => ⟨F, J, H, fun e he => by simp at he, fun _ _ => ⟨rfl, rfl⟩, by simp [nodesEdit]⟩
  | e :: es, T, F, J, H, hd, h => by
    obtain ⟨i, N, h1, φ', h2, h3⟩ := h e List.mem_cons_self
    obtain ⟨hd1, hd2⟩ := List.nodup_cons.1 hd
    have out : ∀ e' ∈ es, e'.id ≠ e.id := fun e' he h => hd1 (by rw [← h]; exact List.mem_map_of_mem he)
    obtain ⟨⟨g1, g2⟩, p⟩ := (tab_spec (m := m)).2.2 T F H e.id i
    obtain ⟨p1, p2⟩ := p (nodeEdit K O q e.term z up N).val
    rw [h1] at g1
    obtain ⟨F', J', c1, c2, c3, c4⟩ := nodes_edit good es _ _ (fun i => if i = e.id then φ' else J i) p1 hd2 fun e' he' => by
      obtain ⟨i', N', h1', φ'', h2', h3'⟩ := h e' (List.mem_cons_of_mem _ he')
      have ne := out e' he'
      exact ⟨i', N', by rw [if_neg (by exact_mod_cast ne)]; exact h1', φ'', h2', by rw [if_neg ne]; exact h3'⟩
    obtain ⟨own1, own2⟩ := c3 e.id out
    rw [if_pos rfl] at own1 own2
    rw [sum_same (g := fun e => J e.id) fun e' he' => if_neg (out e' he')] at c4
    simp only [nodesEdit, val_bind, cost_bind, cost_tick, g1]
    refine ⟨F', J', c1, fun e' he' => ?_, fun j hj => ?_, ?_⟩
    · rcases List.mem_cons.1 he' with rfl | he'
      · exact ⟨_, own1, by rw [own2]; exact h2⟩
      · exact c2 e' he'
    · have ne : j ≠ e.id := fun h => hj e List.mem_cons_self h.symm
      obtain ⟨d1, d2⟩ := c3 j fun e' he' => hj e' (List.mem_cons_of_mem _ he')
      rw [if_neg (by exact_mod_cast ne)] at d1
      rw [if_neg ne] at d2
      exact ⟨d1, d2⟩
    · simp only [List.map_cons, List.sum_cons, List.length_cons, own2]
      have : (es.length + 1) * (2 * (lg m + 2) + 1 + C) = es.length * (2 * (lg m + 2) + 1 + C) + (2 * (lg m + 2) + 1 + C) := by ring
      omega

/-! ### Build -/

/-- The price of one term. -/
def nodeU (PL PS R : Price) (n : ℕ) : ℕ := 45 * lg n + 5 * (PL.unit n 0 + pickU PL R n) + PS.unit n 0 + 30

/-- The price of the build without the square for the number of layers. -/
def nestNewU (PL PS R : Price) (n : ℕ) : ℕ :=
  (8 * ((400 * (lg n + 1)) ^ 2 + 1) + 60 * lg n) * (3 * lg n + 2) + nodeU PL PS R n * massC n + (30 * lg n + 5) * (((400 * (lg n + 1)) ^ 2 + 1 + 1) * lg n + 1) + 60 * lg n + 2

/-- **Build**: `Õ(m + S)`. -/
theorem nest_new (H : Imported K V PL PS) (hO : LayerPick O inv R) (hA : A.Good) : let r := nestNew K O A.q A.Z₀
    NestAt K V inv PL R A r.val A.Z₀ 0 0 ∧ r.cost ≤ nestNewU PL PS R A.q.n * (A.q.ws.length + 1) ^ 2 * (A.Z₀.length + A.q.T) := by
  have hq := hA.spot
  have few := parts_few hA
  obtain ⟨n1, n2⟩ := next_eq A.q.B A.q.T A.q.T ((A.q.b - A.q.a).toNat + 1) A.q.a A.q.b 0 A.Z₀
  have cost := partS_cost (P := A.q.T) hq.bins.1 hq.scale.1 hA.holds.sorted (fun z hz => (hA.holds.inside z hz).1) hA.holds.size ((A.q.b - A.q.a).toNat + 1) A.q.a A.q.b 0 _ hq.heights.2.1
    (Nat.lt_succ_self _) (fit_lg hq)
  rw [hA.holds.band] at cost
  change _ ≤ BelowHalf.nodeCost A.q.B A.q.n * (2 * (A.q.part A.Z₀).splits + 1 + (lg A.q.n + 1) * A.Z₀.length) at cost
  change (A.q.part A.Z₀).entries.map Entry.id = List.range' 0 (A.q.part A.Z₀).entries.length at n1
  change _ = 0 + (A.q.part A.Z₀).entries.length at n2
  rw [Nat.zero_add] at n2
  have ids : ∀ e ∈ (A.q.part A.Z₀).entries, e.id ≤ (A.q.part A.Z₀).entries.length := fun e he => by
    have := List.mem_map_of_mem (f := Entry.id) he
    rw [n1, List.mem_range'_1] at this; omega
  have one := fun e (he : e ∈ (A.q.part A.Z₀).entries) => node_new (e := e) H hO hA (nest_seat hA he).1 (nest_seat hA he).2
  obtain ⟨t1, t2, -⟩ := tab_spec (α := NodeQ σs σl τ) (m := (A.q.part A.Z₀).entries.length)
  obtain ⟨F, f1, f2, -, f4⟩ := fill_spec (nodeNew K O A.q) (A.q.part A.Z₀).entries _ _ t1 ids (ids_nodup _ _)
  obtain ⟨g1, g2⟩ := fillAll_eq (nodeNew K O A.q) (A.q.part A.Z₀) (Table.start 0 ((A.q.part A.Z₀).entries.length : ℤ)).val
  rw [← g1] at f1
  have run : (nestNew K O A.q A.Z₀).val = ⟨A.q.part A.Z₀, (fillAll (nodeNew K O A.q) (A.q.part A.Z₀) (Table.start 0 ((A.q.part A.Z₀).entries.length : ℤ)).val).val⟩ := by
    simp only [nestNew, val_bind, val_pure, n2]; rfl
  have runC : (nestNew K O A.q A.Z₀).cost = (partS A.q.B A.q.T A.q.T ((A.q.b - A.q.a).toNat + 1) A.q.a A.q.b 0 A.Z₀).cost + ((Table.start (α := NodeQ σs σl τ) 0 ((A.q.part A.Z₀).entries.length : ℤ)).cost +
      (fillAll (nodeNew K O A.q) (A.q.part A.Z₀) (Table.start 0 ((A.q.part A.Z₀).entries.length : ℤ)).val).cost) := by
    simp only [nestNew, cost_bind, cost_pure, Nat.add_zero, n2]; rfl
  refine ⟨?_, ?_⟩
  · rw [run]
    refine ⟨hA.holds, rfl, _, F, fun _ => 0, few.deep, f1, by simp, fun e he => ⟨ids e he, _, f2 e he, ?_⟩⟩
    have := (one e he).1
    rwa [(nest_seat hA he).1.pts] at this
  · have sum := sum_mul (fun e => (nodeNew K O A.q e).cost) (fun e => e.pts.length + A.q.T) (nodeU PL PS R A.q.n * (A.q.ws.length + 1)) (A.q.part A.Z₀).entries fun e he => by
      rw [Nat.mul_assoc]; exact (one e he).2
    have sum := sum.trans (Nat.mul_le_mul_left _ few.mass)
    have big := build_price (g := lg A.q.n) (Q := (400 * (lg A.q.n + 1)) ^ 2 + 1) (N := (A.q.part A.Z₀).entries.length) (C := 8 * ((400 * (lg A.q.n + 1)) ^ 2 + 1) + 60 * lg A.q.n) (tN := 0)
      (M := massC A.q.n) (p := (A.q.part A.Z₀).splits) (z := A.Z₀.length) (x := A.Z₀.length + A.q.T) (U := nodeU PL PS R A.q.n) (tF := (fillAll (nodeNew K O A.q) (A.q.part A.Z₀) (Table.start 0 ((A.q.part A.Z₀).entries.length : ℤ)).val).cost)
      (by have := hq.scale.1; omega) (Nat.le_add_right _ _) (Eq.refl (A.q.ws.length + 1)) few.splits
      (few.count.trans (by have := perNode_bound hq.bins.2; gcongr)) few.deep (cost.trans (by unfold BelowHalf.nodeCost; have := perNode_bound hq.bins.2; gcongr)) (by omega) (le_refl (nestNewU PL PS R A.q.n))
    rw [runC]
    omega

end RangeLIS.PaperText.Below.Trade
