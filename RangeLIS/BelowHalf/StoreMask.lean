module

public import RangeLIS.BelowHalf.StoreContracts
public import RangeLIS.BelowHalf.OrderMask

/-!
# Part 3, stores: the directory of a mask while it is built

* `LowOf n U Q A`: on `-n … n` the function `A z` is the least `w` among the pairs `Q p w` with `p ≤ z`, or `U` if that is less. Each of the four
  stores of a directory is of this form. `cut_spec`: `cut n m p w` adds the pair `(p, w)`, with one search and one assignment.
* `Dir.Holds`: the four functions of a directory, for the set `S` of its rectangles. `put_holds`: one rectangle more.
* `putAll_holds`: all rectangles, in any order; empty ones are left out (`Rect.Pos`). What the directory then answers: `StoreMaskRead.lean`.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Store

open Steps DynLIS.CubeBlock Ord
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (last Down last_iff last_range last_cost_le Cheap)

variable {n : ℕ} {L U R R' p w z : ℤ} {A : ℤ → ℤ} {Q : ℤ → ℤ → Prop} {m : SegMap}

/-! ### One function of a directory -/

def LowOf (n : ℕ) (U : ℤ) (Q : ℤ → ℤ → Prop) (A : ℤ → ℤ) : Prop :=
  ∀ z, Fit n z → (A z = U ∨ ∃ p, p ≤ z ∧ Q p (A z)) ∧ A z ≤ U ∧ ∀ p w, Q p w → p ≤ z → A z ≤ w

theorem LowOf.anti (H : LowOf n U Q A) {z z' : ℤ} (h1 : Fit n z) (h2 : Fit n z') (h : z ≤ z') : A z' ≤ A z := by
  rcases (H z h1).1 with e | ⟨p, hp, hq⟩
  · rw [e]; exact (H z' h2).2.1
  · exact (H z' h2).2.2 p _ hq (hp.trans h)

theorem LowOf.put (H : LowOf n U Q A) (hw : w ≤ U) : LowOf n U (fun p' w' => Q p' w' ∨ p' = p ∧ w' = w) fun z => if p ≤ z then min (A z) w else A z := by
  intro z hz
  obtain ⟨h1, h2, h3⟩ := H z hz
  beta_reduce
  by_cases c : p ≤ z
  · simp only [c, ↓reduceIte]
    refine ⟨?_, by omega, ?_⟩
    · rcases le_total (A z) w with e | e
      · rw [min_eq_left e]
        rcases h1 with h1 | ⟨p', h4, h5⟩
        · exact Or.inl h1
        · exact Or.inr ⟨p', h4, Or.inl h5⟩
      · rw [min_eq_right e]; exact Or.inr ⟨p, c, Or.inr ⟨rfl, rfl⟩⟩
    · rintro p' w' (h | ⟨rfl, rfl⟩) h'
      · have := h3 p' w' h h'; omega
      · omega
  · simp only [c, ↓reduceIte]
    refine ⟨?_, h2, ?_⟩
    · rcases h1 with h1 | ⟨p', h4, h5⟩
      · exact Or.inl h1
      · exact Or.inr ⟨p', h4, Or.inl h5⟩
    · rintro p' w' (h | ⟨rfl, rfl⟩) h'
      · exact h3 p' w' h h'
      · omega

theorem LowOf.congr {Q' : ℤ → ℤ → Prop} (H : LowOf n U Q A) (h : ∀ p w, Q p w ↔ Q' p w) : LowOf n U Q' A := by
  rwa [show Q' = Q from funext fun p => funext fun w => propext (h p w).symm]

theorem mapInv_congr {F G : ℤ → ℤ} (H : mapInv n m F) (h : ∀ i, Fit n i → F i = G i) : mapInv n m G :=
  ⟨H.1, H.2.1, H.2.2.1, fun i hi => (H.2.2.2 i hi).trans (h i hi)⟩

theorem cut_spec {P : Price} (hP : MapGood mapOps mapInv P) (Hm : mapInv n m A) (H : LowOf n U Q A) (hp : Fit n p) :
    mapInv n (cut n m p w).val (fun z => if p ≤ z then min (A z) w else A z) ∧
      (cut n m p w).cost ≤ lg (2 * n) * (P.unit n 0 + 1) + 1 + P.unit n 0 := by
  obtain ⟨hset, hget⟩ := (hP n).2 m A Hm
  simp only [mapOps] at hset hget
  have fit : ∀ i, p ≤ i → i ≤ n → Fit n i := fun i h1 h2 => ⟨hp.1.trans h1, h2⟩
  have down : Down p n fun i => do let x ← m.get i; return decide (w < x) := fun i j h1 h2 h3 h => by
    simp only [val_bind, val_pure, decide_eq_true_eq, (hget i (fit i h1 (h2.trans h3))).1, (hget j (fit j (h1.trans h2) h3)).1] at h ⊢
    exact h.trans_le (H.anti (fit i h1 (h2.trans h3)) (fit j (h1.trans h2) h3) h2)
  have key := fun i h1 h2 => last_iff down (i := i) h1 h2
  have rng := last_range (fun i => do let x ← m.get i; return decide (w < x)) (show p ≤ n + 1 by have := hp.2; omega)
  have cst := last_cost_le (N := 2 * n) (κ := P.unit n 0) (p := fun i => do let x ← m.get i; return decide (w < x))
    (show (n : ℤ) - p ≤ (2 * n : ℕ) by have := hp.1; push_cast; omega) fun i h1 h2 => by simpa using (hget i (fit i h1 h2)).2
  simp only [val_bind, val_pure, decide_eq_true_eq] at key
  simp only [cut, val_bind, val_ite, cost_bind, cost_ite, val_pure, cost_pure]
  generalize (last p n fun i => do let x ← m.get i; return decide (w < x)) = e at key rng cst
  by_cases c : p ≤ e.val
  · simp only [c, ↓reduceIte]
    obtain ⟨s1, s2⟩ := hset p e.val w hp (fit _ c rng.2)
    refine ⟨mapInv_congr s1 fun i hi => ?_, by omega⟩
    by_cases hpi : p ≤ i
    · have := key i hpi hi.2
      rw [(hget i hi).1] at this
      by_cases hie : i ≤ e.val
      · have := this.2 hie; simp only [hpi, hie, and_self, ↓reduceIte]; omega
      · have : ¬ w < A i := fun h => hie (this.1 h)
        simp only [hpi, hie, and_false, ↓reduceIte]; omega
    · simp only [hpi, false_and, ↓reduceIte]
  · simp only [c, ↓reduceIte]
    refine ⟨mapInv_congr Hm fun i hi => ?_, by omega⟩
    by_cases hpi : p ≤ i
    · have := key i hpi hi.2
      rw [(hget i hi).1] at this
      have : ¬ w < A i := fun h => by have := this.1 h; omega
      simp only [hpi, ↓reduceIte]; omega
    · simp only [hpi, ↓reduceIte]

/-! ### A directory -/

/-- The pairs that a set of rectangles gives to one of the functions. -/
def pairs (S : Rect → Prop) (f g : Rect → ℤ) (p w : ℤ) : Prop := ∃ r, S r ∧ f r = p ∧ g r = w

/-- The four functions. -/
structure Dir.Holds (n : ℕ) (L U : ℤ) (T : Dir) (S : Rect → Prop) : Prop where
  lo : ∃ A, mapInv n T.lo A ∧ LowOf n U (pairs S Rect.a Rect.u) A
  up : ∃ A, mapInv n T.up A ∧ LowOf n (-L) (pairs S (fun r => 1 - r.b) fun r => -r.v) A
  past : ∃ A, mapInv n T.past A ∧ LowOf n n (pairs S Rect.a fun r => -r.b) A
  next : ∃ A, mapInv n T.next A ∧ LowOf n (n + 1) (pairs S (fun r => 1 - r.b) Rect.a) A

theorem const_holds {P : Price} (hP : MapGood mapOps mapInv P) (U : ℤ) (f g : Rect → ℤ) :
    ∃ A, mapInv n (SegMap.const n U).val A ∧ LowOf n U (pairs (fun _ => False) f g) A :=
  ⟨_, ((hP n).1 U).1, fun _ _ => ⟨Or.inl rfl, le_rfl, fun _ _ ⟨_, h, _⟩ => h.elim⟩⟩

theorem empty_holds {P : Price} (hP : MapGood mapOps mapInv P) (n : ℕ) (L U : ℤ) :
    (Dir.empty n L U).val.Holds n L U (fun _ => False) ∧ (Dir.empty n L U).cost ≤ 4 * P.unit n 0 := by
  refine ⟨⟨const_holds hP _ _ _, const_holds hP _ _ _, const_holds hP _ _ _, const_holds hP _ _ _⟩, ?_⟩
  have a := ((hP n).1 U).2; have b := ((hP n).1 (-L)).2; have c := ((hP n).1 n).2; have d := ((hP n).1 (n + 1)).2
  simp only [mapOps] at a b c d
  simp only [Dir.empty, cost_bind, cost_pure]; omega

theorem pairs_put (S : Rect → Prop) (f g : Rect → ℤ) (r : Rect) (p w : ℤ) :
    (pairs S f g p w ∨ p = f r ∧ w = g r) ↔ pairs (fun q => S q ∨ q = r) f g p w := by
  constructor
  · rintro (⟨q, h1, h2, h3⟩ | ⟨rfl, rfl⟩)
    · exact ⟨q, Or.inl h1, h2, h3⟩
    · exact ⟨r, Or.inr rfl, rfl, rfl⟩
  · rintro ⟨q, h1 | rfl, h2, h3⟩
    · exact Or.inl ⟨q, h1, h2, h3⟩
    · exact Or.inr ⟨h2.symm, h3.symm⟩

/-- The rows are in `-n … n`, the columns in `[L, U)`. -/
def Rect.Ok (r : Rect) (n : ℕ) (L U : ℤ) : Prop := -n ≤ r.a ∧ r.b ≤ n + 1 ∧ L ≤ r.u ∧ r.v ≤ U

/-- Not empty. -/
def Rect.Pos (r : Rect) : Prop := r.a < r.b ∧ r.u < r.v

theorem put_holds {P : Price} (hP : MapGood mapOps mapInv P) {T : Dir} {S : Rect → Prop} (H : T.Holds n L U S) {r : Rect} (hr : r.Ok n L U) :
    (T.put n r).val.Holds n L U (fun q => S q ∨ q = r ∧ r.Pos) ∧
      (T.put n r).cost ≤ 4 * (lg (2 * n) * (P.unit n 0 + 1) + 1 + P.unit n 0) := by
  obtain ⟨r1, r2, r3, r4⟩ := hr
  by_cases c : r.a < r.b ∧ r.u < r.v
  · obtain ⟨⟨A1, a1, b1⟩, ⟨A2, a2, b2⟩, ⟨A3, a3, b3⟩, ⟨A4, a4, b4⟩⟩ := H
    have f1 : Fit n r.a := ⟨r1, by omega⟩
    have f2 : Fit n (1 - r.b) := ⟨by omega, by omega⟩
    obtain ⟨x1, y1⟩ := cut_spec (w := r.u) hP a1 b1 f1
    obtain ⟨x2, y2⟩ := cut_spec (w := -r.v) hP a2 b2 f2
    obtain ⟨x3, y3⟩ := cut_spec (w := -r.b) hP a3 b3 f1
    obtain ⟨x4, y4⟩ := cut_spec (w := r.a) hP a4 b4 f2
    have e : (fun q => S q ∨ q = r ∧ r.Pos) = fun q => S q ∨ q = r := funext fun q => by simp only [Rect.Pos, c, and_self, and_true]
    simp only [Dir.put, c, and_self, ↓reduceIte, val_bind, val_pure, cost_bind, cost_pure, e]
    exact ⟨⟨⟨_, x1, (b1.put (by omega)).congr fun p w => pairs_put S _ _ r p w⟩, ⟨_, x2, (b2.put (by omega)).congr fun p w => pairs_put S _ _ r p w⟩,
      ⟨_, x3, (b3.put (by omega)).congr fun p w => pairs_put S _ _ r p w⟩, ⟨_, x4, (b4.put (by omega)).congr fun p w => pairs_put S _ _ r p w⟩⟩, by omega⟩
  · have e : (fun q => S q ∨ q = r ∧ r.Pos) = S := funext fun q => by simp only [Rect.Pos, c, and_false, or_false]
    simp only [Dir.put, c, ↓reduceIte, val_pure, cost_pure, e]
    exact ⟨H, Nat.zero_le _⟩

theorem putAll_holds {P : Price} (hP : MapGood mapOps mapInv P) : ∀ (rs : List Rect) (T : Dir) (S : Rect → Prop), T.Holds n L U S →
    (∀ r ∈ rs, r.Ok n L U) → (T.putAll n rs).val.Holds n L U (fun q => S q ∨ q ∈ rs ∧ q.Pos) ∧
      (T.putAll n rs).cost ≤ (4 * (lg (2 * n) * (P.unit n 0 + 1) + 1 + P.unit n 0) + 1) * rs.length + 1 := by
  intro rs
  induction rs with
  | nil => intro T S H _; simpa [Dir.putAll] using H
  | cons r rs ih =>
    intro T S H hr
    obtain ⟨a, b⟩ := put_holds hP H (hr r (by simp))
    obtain ⟨c, d⟩ := ih _ _ a fun q hq => hr q (by simp [hq])
    simp only [Dir.putAll, val_bind, cost_bind, cost_tick, List.length_cons]
    generalize 4 * (lg (2 * n) * (P.unit n 0 + 1) + 1 + P.unit n 0) = K at b d ⊢
    refine ⟨?_, by rw [Nat.mul_succ]; omega⟩
    rwa [show (fun q => S q ∨ q ∈ r :: rs ∧ q.Pos) = fun q => (S q ∨ q = r ∧ r.Pos) ∨ q ∈ rs ∧ q.Pos from funext fun q => propext ?_]
    simp only [List.mem_cons]
    constructor
    · rintro (h | ⟨rfl | h, h'⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr ⟨rfl, h'⟩)
      · exact Or.inr ⟨h, h'⟩
    · rintro ((h | ⟨rfl, h'⟩) | ⟨h, h'⟩)
      · exact Or.inl h
      · exact Or.inr ⟨Or.inl rfl, h'⟩
      · exact Or.inr ⟨Or.inr h, h'⟩

end RangeLIS.BelowHalf.Store
