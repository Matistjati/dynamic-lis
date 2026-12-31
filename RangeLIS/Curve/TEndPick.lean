import RangeLIS.Curve.TEndDefs
import RangeLIS.Curve.RBatch
import RangeLIS.CubeOuter.Contracts

/-!
# T3: maxima on ordered intervals of pivots, by the screens of the two leg differences

**Paper:** `lem:endpoints`.

`Peak f l r a`: `a = (value, place)` is the maximum of `f` on `l … r` with its first place.
`bidsT_spec`: "On a success for both differences the old restricted oracle plus the two constants is exact.  At a singleton read both legs … At most `≲ k` intervals continue at any subdivision depth."
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat Rising)
open DynLIS.CubeOuter (Price lg)

/-! ### Maxima with the first place -/

/-- `a.1` is the maximum of `f` on `l … r`, and `a.2` its first place. -/
def Peak (f : ℤ → ℤ) (l r : ℤ) (a : ℤ × ℤ) : Prop :=
  (l ≤ a.2 ∧ a.2 ≤ r) ∧ a.1 = f a.2 ∧ (∀ q, l ≤ q → q ≤ r → f q ≤ a.1) ∧ ∀ q, l ≤ q → q < a.2 → f q < a.1

variable {f g : ℤ → ℤ} {l r m : ℤ} {a b : ℤ × ℤ}

theorem Peak.congr (h : Peak f l r a) (e : ∀ q, l ≤ q → q ≤ r → g q = f q) : Peak g l r a :=
  ⟨h.1, h.2.1.trans (e _ h.1.1 h.1.2).symm, fun q h1 h2 => (e q h1 h2).le.trans (h.2.2.1 q h1 h2), fun q h1 h2 => (e q h1 (h2.le.trans h.1.2)).le.trans_lt (h.2.2.2 q h1 h2)⟩

/-- "the old restricted oracle plus the two constants" -/
theorem Peak.add {f' : ℤ → ℤ} (h : Peak f l r a) {c : ℤ} (e : ∀ q, l ≤ q → q ≤ r → f' q = f q + c) : Peak f' l r (a.1 + c, a.2) := by
  refine ⟨h.1, ?_, fun q h1 h2 => ?_, fun q h1 h2 => ?_⟩
  · dsimp only; rw [e _ h.1.1 h.1.2, h.2.1]
  · dsimp only; rw [e q h1 h2]; have := h.2.2.1 q h1 h2; omega
  · dsimp only at h2 ⊢; rw [e q h1 (h2.le.trans h.1.2)]; have := h.2.2.2 q h1 h2; omega

theorem Peak.unique (h : Peak f l r a) (h' : Peak f l r b) : a = b := by
  have h1 := h.2.2.1 b.2 h'.1.1 h'.1.2
  have h2 := h'.2.2.1 a.2 h.1.1 h.1.2
  rw [← h'.2.1] at h1; rw [← h.2.1] at h2
  have e : a.1 = b.1 := le_antisymm h2 h1
  refine Prod.ext e (le_antisymm (not_lt.1 fun hc => ?_) (not_lt.1 fun hc => ?_))
  · have := h.2.2.2 b.2 h'.1.1 hc; rw [← h'.2.1] at this; omega
  · have := h'.2.2.2 a.2 h.1.1 hc; rw [← h.2.1] at this; omega

/-- "take the first tie" -/
theorem Peak.join (h : Peak f l m a) (h' : Peak f (m + 1) r b) (hl : l ≤ m) (hr : m + 1 ≤ r) : Peak f l r (if a.1 < b.1 then b else a) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨k1, k2, k3, k4⟩ := h'
  split_ifs with hc
  · refine ⟨⟨by omega, k1.2⟩, k2, fun q q1 q2 => ?_, fun q q1 q2 => ?_⟩
    · by_cases hq : q ≤ m
      · exact (h3 q q1 hq).trans hc.le
      · exact k3 q (by omega) q2
    · by_cases hq : q ≤ m
      · exact (h3 q q1 hq).trans_lt hc
      · exact k4 q (by omega) q2
  · refine ⟨⟨h1.1, by omega⟩, h2, fun q q1 q2 => ?_, h4⟩
    by_cases hq : q ≤ m
    · exact h3 q q1 hq
    · exact (k3 q (by omega) q2).trans (not_lt.1 hc)

theorem Peak.exists (f : ℤ → ℤ) (h : l ≤ r) : ∃ a, Peak f l r a := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, r = l + k := ⟨(r - l).toNat, by omega⟩
  clear h
  induction k with
  | zero => exact ⟨(f l, l), ⟨le_rfl, by simp⟩, rfl, fun q h1 h2 => by simp at h2; rw [show q = l by omega], fun q h1 h2 => by dsimp only at h2; omega⟩
  | succ k ih =>
    obtain ⟨a, ha⟩ := ih
    have hb : Peak f (l + k + 1) (l + (k + 1 : ℕ)) (f (l + k + 1), l + k + 1) :=
      ⟨⟨le_rfl, by push_cast; omega⟩, rfl, fun q h1 h2 => by rw [show q = l + k + 1 by push_cast at h2; omega], fun q h1 h2 => by dsimp only at h2; omega⟩
    exact ⟨_, ha.join hb (by omega) (by push_cast; omega)⟩

/-- A smaller interval that has the first place has the same maximum. -/
theorem Peak.shrink {l' r' : ℤ} (h : Peak f l r a) (h1 : l ≤ l') (h2 : r' ≤ r) (h3 : l' ≤ a.2) (h4 : a.2 ≤ r') : Peak f l' r' a :=
  ⟨⟨h3, h4⟩, h.2.1, fun q q1 q2 => h.2.2.1 q (h1.trans q1) (q2.trans h2), fun q q1 q2 => h.2.2.2 q (h1.trans q1) q2⟩

/-! ### A batch: answers and price together -/

section Batch

variable {α β γ : Type}

theorem batch_price {turn : List α → Steps (List (Turn α β γ))} {glue : γ → β → β → Steps β} {Ok : α → β → Prop} {Inv : ℕ → List α → Prop} {C N J : ℕ} (h0 : ∀ L, Inv 0 L → L = [])
    (hs : ∀ d L, L ≠ [] → Inv (d + 1) L → List.Forall₂ (Fits Ok glue) L (turn L).val ∧ Inv d (kids (turn L).val) ∧ (turn L).cost ≤ C ∧ (turn L).val.length ≤ N ∧
      ∀ A, List.Forall₂ Ok (kids (turn L).val) A → (joinT glue (turn L).val A).cost ≤ J) :
    ∀ d L, Inv d L → List.Forall₂ Ok L (batchT turn glue d L).val ∧ (batchT turn glue d L).cost ≤ d * (C + N + J + 2) + 1
  | 0, L, h => by rw [h0 L h]; exact ⟨.nil, by simp [batchT]⟩
  | d + 1, [], _ => ⟨.nil, by simp [batchT]⟩
  | d + 1, a :: L, h => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hs d _ (List.cons_ne_nil a L) h
    obtain ⟨i1, i2⟩ := batch_price h0 hs d _ h2
    obtain ⟨k1, k2⟩ := kidsT_spec (turn (a :: L)).val
    have h6 := h5 _ i1
    simp only [batchT, val_bind, cost_bind, cost_tick, k1, k2]
    refine ⟨joinT_ok h1 i1, ?_⟩
    have e : (d + 1) * (C + N + J + 2) = d * (C + N + J + 2) + (C + N + J + 2) := by ring
    omega

theorem joinT_one {glue : γ → β → β → Steps β} (hg : ∀ g b b', (glue g b b').cost ≤ 1) : ∀ (R : List (Turn α β γ)) (A : List β), (joinT glue R A).cost ≤ 2 * R.length + 1
  | [], A => by simp [joinT]
  | .done b :: R, A => by have := joinT_one hg R A; simp [joinT]; omega
  | .split x y g :: R, b :: b' :: A => by have := joinT_one hg R A; have := hg g b b'; simp [joinT]; omega
  | .split x y g :: R, [b] => by simp [joinT]
  | .split x y g :: R, [] => by simp [joinT]

end Batch

/-! ### One layer at two dates -/

/-- "at that endpoint `v`": the eligible pivots and the restricted oracle for `A, C`. -/
structure Fixed.Good (L : Fixed) (ht : ℤ → ℤ) (x₀ x₁ z₀ z₁ : ℤ) (A C : Mat) (κ n : ℕ) : Prop where
  axis : L.p₁ - L.p₀ < 2 ^ L.d
  depth : L.d ≤ lg n + 1
  /-- the first pivot with height at least `x` -/
  lo : ∀ x, x₀ ≤ x → x ≤ x₁ → (L.p₀ ≤ (L.lo x).val ∧ (L.lo x).val ≤ L.p₁ + 1) ∧ (∀ p, L.p₀ ≤ p → p ≤ L.p₁ → (x ≤ ht p ↔ (L.lo x).val ≤ p)) ∧ (L.lo x).cost ≤ κ
  /-- the last pivot with height at most `j` -/
  hi : ∀ j, z₀ ≤ j → j ≤ z₁ → (L.p₀ - 1 ≤ (L.hi j).val ∧ (L.hi j).val ≤ L.p₁) ∧ (∀ p, L.p₀ ≤ p → p ≤ L.p₁ → (ht p ≤ j ↔ p ≤ (L.hi j).val)) ∧ (L.hi j).cost ≤ κ
  /-- "Obtain direct scores and first pivots for any restriction to an interval of pivots." -/
  ask : ∀ x j l r, x₀ ≤ x → x ≤ x₁ → z₀ ≤ j → j ≤ z₁ → (L.lo x).val ≤ l → l ≤ r → r ≤ (L.hi j).val → Peak (fun p => A x p + C p j) l r (L.ask x j l r).val ∧ (L.ask x j l r).cost ≤ κ

/-- The entries of the first leg: starts `x₀ … x₁`, pivots with height at least `x`. -/
def Fixed.shapeA (L : Fixed) (x₀ x₁ : ℤ) : Shape := ⟨x₀, x₁ + 1, L.p₁ + 1, fun x => (L.lo x).val⟩

/-- The entries of the second leg: pivots, ends `z₀ … z₁` from the height of the pivot on. -/
def Fixed.shapeC (L : Fixed) (ht : ℤ → ℤ) (z₀ z₁ : ℤ) : Shape := ⟨L.p₀, L.p₁ + 1, z₁ + 1, fun p => max z₀ (ht p)⟩

variable {L : Fixed} {ht : ℤ → ℤ} {x₀ x₁ z₀ z₁ : ℤ} {A C A' C' : Mat} {κ n φ φ' ρ ρ' : ℕ} {QA QC : Screen}

/-- A task of `bidsT`: a pair of the cell with an interval of eligible pivots. -/
structure Bid.In (L : Fixed) (x₀ x₁ z₀ z₁ : ℤ) (a : Bid) : Prop where
  x : x₀ ≤ a.x ∧ a.x ≤ x₁
  j : z₀ ≤ a.j ∧ a.j ≤ z₁
  l : (L.lo a.x).val ≤ a.l
  r : a.r ≤ (L.hi a.j).val
  le : a.l ≤ a.r

/-- In order, also the intervals of pivots. -/
def Bid.Before (a b : Bid) : Prop := (a.x ≤ b.x ∧ a.j ≤ b.j) ∧ a.r ≤ b.l

theorem Bid.In.feasA (hL : L.Good ht x₀ x₁ z₀ z₁ A C κ n) {a : Bid} (h : a.In L x₀ x₁ z₀ z₁) {p : ℤ} (h1 : a.l ≤ p) (h2 : p ≤ a.r) : (L.shapeA x₀ x₁).Feas a.x p := by
  have := h.x; have := h.l; have := h.r; have := (hL.hi a.j h.j.1 h.j.2).1.2
  unfold Fixed.shapeA Shape.Feas Shape.Row; dsimp only; omega

theorem Bid.In.feasC (hL : L.Good ht x₀ x₁ z₀ z₁ A C κ n) {a : Bid} (h : a.In L x₀ x₁ z₀ z₁) {p : ℤ} (h1 : a.l ≤ p) (h2 : p ≤ a.r) : (L.shapeC ht z₀ z₁).Feas p a.j := by
  have := h.x; have := h.l; have := h.r; have := (hL.hi a.j h.j.1 h.j.2).1.2; have := (hL.lo a.x h.x.1 h.x.2).1.1
  have := ((hL.hi a.j h.j.1 h.j.2).2.1 p (by omega) (by omega)).2 (by omega)
  have := h.j
  unfold Fixed.shapeC Shape.Feas Shape.Row; dsimp only; omega

/-- The function whose maximum is asked, at the date `s`. -/
def Bid.val (A' C' : Mat) (a : Bid) : ℤ → ℤ := fun p => A' a.x p + C' p a.j

/-- One depth: every interval is answered or halved; the number of halved intervals is at most the number of flags. -/
theorem pickTurn_spec (hL : L.Good ht x₀ x₁ z₀ z₁ A C κ n) : ∀ (K : List Bid) (U V : List (Option ℤ)) (Y Z : List ℤ), (∀ a ∈ K, a.In L x₀ x₁ z₀ z₁) →
    List.Forall₂ (fun a u => ∀ c ∈ u, ∀ p, a.l ≤ p → p ≤ a.r → A' a.x p - A a.x p = c) K U → List.Forall₂ (fun a v => ∀ c ∈ v, ∀ p, a.l ≤ p → p ≤ a.r → C' p a.j - C p a.j = c) K V →
    Y = K.map (fun a => A' a.x a.l - A a.x a.l) → Z = K.map (fun a => C' a.l a.j - C a.l a.j) → let R := pickTurnT L K U V Y Z
    List.Forall₂ (fun a t => Fits (fun a b => Peak (a.val A' C') a.l a.r b) (fun _ => betterT) a t ∧ ∀ y z g, t = Turn.split y z g → a.l < a.r ∧ y = ⟨a.x, a.j, a.l, (a.l + a.r) / 2⟩ ∧ z = ⟨a.x, a.j, (a.l + a.r) / 2 + 1, a.r⟩) K R.val ∧
      R.val.countP Turn.isSplit ≤ U.countP Option.isNone + V.countP Option.isNone ∧ R.cost ≤ (κ + 1) * K.length + 1
  | [], _, _, _, _, _, .nil, .nil, rfl, rfl => by simp [pickTurnT]
  | a :: K, u :: U, v :: V, _, _, hK, .cons hu hU, .cons hv hV, rfl, rfl => by
    obtain ⟨i1, i2, i3⟩ := pickTurn_spec hL K U V _ _ (fun b hb => hK b (List.mem_cons_of_mem _ hb)) hU hV rfl rfl
    have ha := hK a List.mem_cons_self
    obtain ⟨q1, q2⟩ := hL.ask a.x a.j a.l a.r ha.x.1 ha.x.2 ha.j.1 ha.j.2 ha.l ha.le ha.r
    have e3 : (κ + 1) * (a :: K).length + 1 = (κ + 1) * K.length + 1 + (κ + 1) := by rw [List.length_cons]; ring
    rw [e3]
    have one : a.l = a.r → Peak (a.val A' C') a.l a.r ((L.ask a.x a.j a.l a.r).val.1 + (A' a.x a.l - A a.x a.l) + (C' a.l a.j - C a.l a.j), (L.ask a.x a.j a.l a.r).val.2) := by
      intro he
      have := q1.add (f' := a.val A' C') (c := (A' a.x a.l - A a.x a.l) + (C' a.l a.j - C a.l a.j)) fun q h1 h2 => by rw [show q = a.l by omega]; unfold Bid.val; ring
      rwa [← add_assoc] at this
    have two : ∀ g : Unit, a.l < a.r → Fits (fun a b => Peak (a.val A' C') a.l a.r b) (fun _ => betterT) a (.split ⟨a.x, a.j, a.l, (a.l + a.r) / 2⟩ ⟨a.x, a.j, (a.l + a.r) / 2 + 1, a.r⟩ g) := by
      intro g hlt b b' h1 h2
      have := Peak.join (f := a.val A' C') h1 h2 (by dsimp only; omega) (by dsimp only; omega)
      have e : (betterT b b').val = if b.1 < b'.1 then b' else b := by unfold betterT; simp only [val_bind]; split_ifs <;> rfl
      dsimp only; rw [e]; exact this
    cases u with
    | some c =>
      cases v with
      | some c' =>
        simp only [pickTurnT, List.map_cons, val_bind, cost_bind, cost_tick, val_pure, cost_pure, List.countP_cons, Turn.isSplit, Option.isNone_some, Bool.false_eq_true, if_false, add_zero]
        refine ⟨.cons ⟨?_, fun _ _ _ h => by cases h⟩ i1, i2, by omega⟩
        have := q1.add (f' := a.val A' C') (c := c + c') fun q h1 h2 => by have := hu c rfl q h1 h2; have := hv c' rfl q h1 h2; unfold Bid.val; omega
        rwa [← add_assoc] at this
      | none =>
        by_cases he : a.l = a.r
        · simp only [pickTurnT, List.map_cons, val_bind, cost_bind, cost_tick, he, if_true, val_pure, cost_pure, List.countP_cons, Turn.isSplit, Option.isNone_some, Option.isNone_none, Bool.false_eq_true, if_false, add_zero]
          rw [he] at one q2
          exact ⟨.cons ⟨by change Peak _ a.l a.r _; rw [he]; exact one rfl, fun _ _ _ h => by cases h⟩ i1, by omega, by omega⟩
        · simp only [pickTurnT, List.map_cons, val_bind, cost_bind, cost_tick, he, if_false, val_pure, cost_pure, List.countP_cons, Turn.isSplit, Option.isNone_some, Option.isNone_none, Bool.false_eq_true, if_true, add_zero]
          have hlt : a.l < a.r := lt_of_le_of_ne ha.le he
          exact ⟨.cons ⟨two _ hlt, fun _ _ _ h => by cases h; exact ⟨hlt, rfl, rfl⟩⟩ i1, by omega, by omega⟩
    | none =>
      by_cases he : a.l = a.r
      · simp only [pickTurnT, List.map_cons, val_bind, cost_bind, cost_tick, he, if_true, val_pure, cost_pure, List.countP_cons, Turn.isSplit, Option.isNone_none, Bool.false_eq_true, if_false, add_zero]
        rw [he] at one q2
        exact ⟨.cons ⟨by change Peak _ a.l a.r _; rw [he]; exact one rfl, fun _ _ _ h => by cases h⟩ i1, by omega, by omega⟩
      · simp only [pickTurnT, List.map_cons, val_bind, cost_bind, cost_tick, he, if_false, val_pure, cost_pure, List.countP_cons, Turn.isSplit, Option.isNone_none, if_true, add_zero]
        have hlt : a.l < a.r := lt_of_le_of_ne ha.le he
        exact ⟨.cons ⟨two _ hlt, fun _ _ _ h => by cases h; exact ⟨hlt, rfl, rfl⟩⟩ i1, by omega, by omega⟩

end RangeLIS.Curve
