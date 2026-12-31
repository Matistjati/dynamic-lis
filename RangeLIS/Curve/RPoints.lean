import RangeLIS.Curve.RTask
import RangeLIS.Curve.RLines

/-!
# R3, given columns of a list of subproblems: `manyPointsT` is right, and its price

**Paper:** `lem:new-maxima`.

"Batch the corresponding depths of all searches. Each list inside a box stays in that box, hence each concatenated list is ordered."  `PInv`: what is known of the list of tasks at one depth.  At most `a + 2 m` tasks: the first list has one for each box, and a task is only split if it has a requested column.
The unit shifts of one depth: the variation of `D` on the ordered lines, at most `4 k`, for the new function and once more for the old one ("at most `8 k`").
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat Rising Top Wins)
open RangeLIS.BelowHalf.Store (Splits)
open DynLIS.CubeOuter (Price lg)

variable {σ : Type} {S : Shape} {M M' : Mat} {κ φ ρ k : ℕ} {top : Bool} {Q : Screen}

/-! ### The turns of a list -/

/-- `P` has the values of `M' - M` on the bracket at the midpoint. -/
def Matches (M M' : Mat) (v : Task σ) (P : List Piece) : Prop := Splits (fun p => M' p ((v.a + v.b) / 2) - M p ((v.a + v.b) / 2)) v.r v.l P

/-- A sum over tasks. -/
def total' (f : Task σ → ℕ) (L : List (Task σ)) : ℕ := (L.map f).sum

theorem tasksT_spec : ∀ (L : List (Task σ)) (Ps : List (List Piece)), List.Forall₂ (fun v P => (∃ X, TaskIs M M' κ top X v) ∧ Matches M M' v P) L Ps →
    let r := tasksT top L Ps
    List.Forall₂ (fun v t => ∃ P, TurnIs M M' κ top v P t) L r.val ∧
      (own r.val ≤ total' (fun v => v.xs.length) L ∧ r.val.countP Turn.isSplit ≤ total' (fun v => v.xs.length) L ∧
        total' (fun v => v.xs.length) (kids r.val) ≤ total' (fun v => v.xs.length) L ∧ total' (fun v => v.old.length) (kids r.val) ≤ 2 * tot Ps ∧
        total' (fun v => swing v.old) (kids r.val) ≤ (Ps.map swing).sum) ∧
      r.cost ≤ ((Ps.map swing).sum + total' (fun v => swing v.old) L) * (κ + 1) + 6 * tot Ps + 2 * total' (fun v => v.old.length) L +
        2 * total' (fun v => v.xs.length) L + (κ + 11) * L.length + 1
  | [], [], _ => by simp [tasksT, own, kids, total', tot]
  | v :: L, P :: Ps, List.Forall₂.cons h hL => by
    obtain ⟨a1, ⟨a2, a3, a4, a5, a6⟩, a7⟩ := tasksT_spec L Ps hL
    obtain ⟨b1, b2⟩ := taskT_spec h.1 h.2
    revert b1 b2 a1 a2 a3 a4 a5 a6 a7
    simp only [tasksT, val_bind, cost_bind, cost_tick, val_pure, cost_pure]
    generalize taskT top v P = t
    generalize tasksT top L Ps = R
    intro a1 a2 a3 a4 a5 a6 a7 b1 b2
    refine ⟨List.Forall₂.cons ⟨P, b1⟩ a1, ?_, ?_⟩
    · obtain ⟨-, b3, b4⟩ := b1
      simp only [own, total', tot] at *
      cases h' : t.val with
      | done A =>
        have := b3 A h'
        simp only [own, total', tot, kids, List.map_cons, List.sum_cons, List.countP_cons, Turn.isSplit, Bool.false_eq_true, ↓reduceIte]
        omega
      | split x y c =>
        obtain ⟨c1, -, -, c2, c3, c4⟩ := b4 x y c h'
        have : 0 < v.xs.length := List.length_pos_iff.2 c1.2
        simp only [own, total', tot, kids, List.map_cons, List.sum_cons, List.countP_cons, Turn.isSplit, ↓reduceIte]
        omega
    · simp only [total', tot, List.map_cons, List.sum_cons, List.length_cons] at *
      have e1 : (swing P + (Ps.map swing).sum + (swing v.old + (L.map fun v => swing v.old).sum)) * (κ + 1) =
          (swing P + swing v.old) * (κ + 1) + ((Ps.map swing).sum + (L.map fun v => swing v.old).sum) * (κ + 1) := by ring
      have e2 : (κ + 11) * (L.length + 1) = (κ + 11) * L.length + (κ + 11) := by ring
      rw [e1, e2]; omega

/-! ### One depth -/

/-- **What is known of the tasks of one depth**, with `d` depths to go; `e` depths are enough for the rows, `a` boxes and `m` requested columns in all. -/
structure PInv (S : Shape) (M M' : Mat) (κ : ℕ) (top : Bool) (e a m k Z : ℕ) (d : ℕ) (L : List (Task σ)) : Prop where
  is : ∀ v ∈ L, ∃ X : Prob, TaskIs M M' κ top X v ∧ (⟨X.r₀, X.r₁, X.c₀, X.c₁⟩ : Box).In S
  ord : L.Pairwise fun v w => v.r ≤ w.l ∧ v.b ≤ w.a
  short : ∀ v ∈ L, 2 * (v.b - v.a) + 2 ≤ 2 ^ d
  rows : ∀ v ∈ L, 2 * (v.r - v.l) + 2 ≤ 2 ^ e
  len : L.length ≤ a + 2 * m
  asked : total' (fun v => v.xs.length) L ≤ m
  olds : total' (fun v => v.old.length) L ≤ Z
  swings : total' (fun v => swing v.old) L ≤ 4 * k

/-- One turn of the whole list. -/
def tasksTurnT (Q : Screen) (e : ℕ) (top : Bool) (L : List (Task σ)) : Steps (List (Turn (Task σ) (List (ℤ × ℤ)) Unit)) := do
  let S ← mapL Task.line L
  let P ← linesT Q e S
  tasksT top L P

/-- The price of a turn of `N` tasks. -/
def turnC (e N m k Z κ φ ρ : ℕ) : ℕ := N + 1 + linesC e N κ φ ρ + (8 * k * (κ + 1) + 6 * (e * (N + 2 * φ)) + 2 * Z + 2 * m + (κ + 11) * N + 1)

theorem linesC_mono {d N N' κ φ ρ : ℕ} (h : N ≤ N') : linesC d N κ φ ρ ≤ linesC d N' κ φ ρ := by unfold linesC; gcongr

theorem points_step (hQ : Q.Good S (fun p j => M' p j - M p j) κ φ ρ) (hk : Masks S k fun p j => M' p j - M p j) {e a m Z d : ℕ} {L : List (Task σ)}
    (hZ : 2 * (e * (a + 2 * m + 2 * φ)) ≤ Z) (H : PInv S M M' κ top e a m k Z (d + 1) L) :
    (List.Forall₂ (fun v t => ∃ P, TurnIs M M' κ top v P t) L (tasksTurnT Q e top L).val ∧ PInv S M M' κ top e a m k Z d (kids (tasksTurnT Q e top L).val)) ∧
      ((tasksTurnT Q e top L).cost ≤ turnC e (a + 2 * m) m k Z κ φ ρ ∧ (tasksTurnT Q e top L).val.length ≤ a + 2 * m) ∧ own (tasksTurnT Q e top L).val ≤ m := by
  -- the lines
  have hin : ∀ v ∈ L, v.line.box.In S ∧ v.l ≤ v.r ∧ v.a ≤ v.b := fun v hv => by
    obtain ⟨X, h1, h2⟩ := H.is v hv
    have a1 := h1.rows
    have a2 := h1.cols
    refine ⟨⟨⟨a1.2.1, le_rfl⟩, fun p j h => h2.2 p j ?_⟩, a1.2.1, a2.2.1⟩
    simp only [Task.line, Line.box, Box.Has] at h ⊢
    omega
  have hmem : ∀ s ∈ L.map Task.line, s.box.In S := fun s hs => by obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hs; exact (hin v hv).1
  have hord : Ordered ((L.map Task.line).map Line.box) := by
    refine List.pairwise_map.2 (List.pairwise_map.2 (H.ord.imp_of_mem fun {v w} hv hw h => ⟨h.1, ?_⟩))
    have := (hin v hv).2.2
    have := (hin w hw).2.2
    simp only [Task.line, Line.box]; omega
  obtain ⟨l1, l2, l3⟩ := linesT_spec hQ (d := e) hmem (fun s hs => by obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hs; exact H.rows v hv) hord
  rw [List.length_map] at l2 l3
  have hsum := hk.lines hord hmem
  have l1' : List.Forall₂ (fun v P => LOk (fun p j => M' p j - M p j) (Task.line v) P) L (linesT Q e (L.map Task.line)).val := List.forall₂_map_left_iff.1 l1
  have match_ : List.Forall₂ (fun v P => (∃ X, TaskIs M M' κ top X v) ∧ Matches M M' v P) L (linesT Q e (L.map Task.line)).val := by
    refine (forall₂_mem l1').imp fun v P h => ⟨?_, h.2⟩
    obtain ⟨X, h1, -⟩ := H.is v h.1
    exact ⟨X, h1⟩
  -- the shifts
  have hsw : ((linesT Q e (L.map Task.line)).val.map swing).sum ≤ 4 * k := by
    refine le_trans (le_of_eq ?_) hsum
    have : List.Forall₂ (fun v P => v ∈ L ∧ Matches M M' v P) L (linesT Q e (L.map Task.line)).val := forall₂_mem l1'
    unfold lineSum
    rw [List.map_map]
    clear hsum match_ l1 l1' l2 l3
    revert this
    generalize (linesT Q e (L.map Task.line)).val = Ps
    intro this
    have hin' := fun v hv => (hin v hv).2.1
    clear hin hmem hord H
    have : List.Forall₂ (fun (v : Task σ) P => swing P = ((fun s : Line => vary (fun p => M' p s.x - M p s.x) s.l s.r) ∘ Task.line) v) L Ps :=
      this.imp fun v P h => swing_eq (hin' v h.1) h.2
    exact congrArg List.sum (List.forall₂_eq_eq_eq ▸ (List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 this.flip)) : _ = _)
  obtain ⟨t1, ⟨t2, t3, t4, t5, t6⟩, t7⟩ := tasksT_spec L _ match_
  have ev : (tasksTurnT Q e top L).val = (tasksT top L (linesT Q e (L.map Task.line)).val).val := rfl
  have ec : (tasksTurnT Q e top L).cost = L.length + 1 + ((linesT Q e (L.map Task.line)).cost + (tasksT top L (linesT Q e (L.map Task.line)).val).cost) := rfl
  rw [ev, ec]
  have hl := H.len
  have hx := H.asked
  have ho := H.olds
  have hs := H.swings
  have tl := t1.length_eq
  have en : e * (L.length + 2 * φ) ≤ e * (a + 2 * m + 2 * φ) := Nat.mul_le_mul_left _ (by omega)
  refine ⟨⟨t1, ?_⟩, ⟨?_, by omega⟩, t2.trans hx⟩
  · have hsplit : ∀ {x y : Task σ} {c}, Turn.split x y c ∈ (tasksT top L (linesT Q e (L.map Task.line)).val).val → ∃ v ∈ L, ∃ P, TurnIs M M' κ top v P (.split x y c) := by
      intro x y c h
      obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.1 h
      obtain ⟨P, hP⟩ := List.forall₂_iff_get.1 t1 |>.2 i (by omega) hi
      simp only [List.get_eq_getElem, he] at hP
      exact ⟨_, List.getElem_mem _, P, hP⟩
    refine ⟨fun z hz => ?_, kids_pairwise H.ord ?_, fun z hz => ?_, fun z hz => ?_, by rw [kids_length]; omega, t4.trans hx, by omega, t6.trans hsw⟩
    · obtain ⟨x, y, c, h1, h2⟩ := mem_kids hz
      obtain ⟨v, hv, P, hP⟩ := hsplit h1
      obtain ⟨X, h3, h4⟩ := H.is v hv
      have := (hP.parts x y c rfl).2.1 X h3
      rcases h2 with rfl | rfl
      exacts [⟨X, this.1, h4⟩, ⟨X, this.2, h4⟩]
    · refine (forall₂_mem t1).imp fun v t h x y c hc => ?_
      obtain ⟨hv, P, hP⟩ := h
      obtain ⟨⟨h1, -⟩, h2, ⟨h3, h4, h5, h6, h7, h8, h9⟩, -⟩ := hP.parts x y c hc
      obtain ⟨X, h10, -⟩ := H.is v hv
      have r1 := (h2 X h10).1.rows
      have r2 := (h2 X h10).2.rows
      refine ⟨by omega, fun z hz => by omega, fun z hz => by omega⟩
    · obtain ⟨x, y, c, h1, h2⟩ := mem_kids hz
      obtain ⟨v, hv, P, hP⟩ := hsplit h1
      obtain ⟨⟨h1, -⟩, -, ⟨h3, h4, h5, h6, h7, h8, h9⟩, -⟩ := hP.parts x y c rfl
      have := halve h1 (H.short v hv)
      rcases h2 with rfl | rfl
      · rw [h6, h7]; exact this.1
      · rw [h8, h9]; exact this.2
    · obtain ⟨x, y, c, h1, h2⟩ := mem_kids hz
      obtain ⟨v, hv, P, hP⟩ := hsplit h1
      obtain ⟨-, h2', ⟨h3, h4, h5, -⟩, -⟩ := hP.parts x y c rfl
      obtain ⟨X, h10, -⟩ := H.is v hv
      have r1 := (h2' X h10).1.rows
      have r2 := (h2' X h10).2.rows
      have := H.rows v hv
      rcases h2 with rfl | rfl <;> omega
  · have lc := l3.trans (linesC_mono (φ := φ) (κ := κ) (ρ := ρ) (d := e) hl)
    unfold turnC
    have m1 : (((linesT Q e (L.map Task.line)).val.map swing).sum + total' (fun v => swing v.old) L) * (κ + 1) ≤ 8 * k * (κ + 1) := Nat.mul_le_mul_right _ (by omega)
    have m2 : (κ + 11) * L.length ≤ (κ + 11) * (a + 2 * m) := Nat.mul_le_mul_left _ hl
    omega

end RangeLIS.Curve
