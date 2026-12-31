import RangeLIS.Short.KindBase

/-!
# lem:fixed, part 1: the present points from the points of the birth and a log of events

**Paper:** `lem:fixed`: "For `k > S` we do this only when the helper is asked, in `≲ 1 + m + p + k` time": for this the present points must be found in `≲ 1 + m + k` time.  The text does not say how.

`nowT Z log`: `Z` are the old points, `log` the events, the newest one first.  All entries are sorted by slot and age; the youngest entry of a slot says if there is a point.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Fixed

open RangeLIS.Steps
open RangeLIS.Curve hiding Place
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L lg_le_L)
open RangeLIS.PaperText.Below (Ev Pt)

/-- Entries with their ages. -/
def agesT : ℕ → List Ev → Steps (List (ℕ × Ev))
  | _, [] => do tick; return []
  | i, v :: l => do
    tick
    let r ← agesT (i + 1) l
    return (i, v) :: r

/-- The order by slot and age. -/
def bySlot (x y : ℕ × Ev) : Bool := decide (x.2.c.1 < y.2.c.1 ∨ x.2.c.1 = y.2.c.1 ∧ x.1 ≤ y.1)

/-- The youngest entry of each slot, if it is a point; `s`: the slot before. -/
def topsT : Option ℤ → List (ℕ × Ev) → Steps (List PaperText.Below.Pt)
  | _, [] => do tick; return []
  | s, x :: l => do
    tick
    let r ← topsT (some x.2.c.1) l
    if s = some x.2.c.1 ∨ x.2.ins = false then return r else return x.2.c :: r

/-- **The present points.** -/
def nowT (Z : List PaperText.Below.Pt) (log : List Ev) : Steps (List PaperText.Below.Pt) := do
  let A ← mapL (fun c => (⟨c, true⟩ : Ev)) Z
  let B ← appendL log A
  let B ← agesT 0 B
  let B ← sortT bySlot B
  topsT none B

theorem ages_spec : ∀ (l : List Ev) (i : ℕ), (agesT i l).cost = l.length + 1 ∧ (agesT i l).val.length = l.length ∧ (agesT i l).val.Pairwise (fun x y => x.1 < y.1) ∧ ∀ x, x ∈ (agesT i l).val ↔ ∃ j, l[j]? = some x.2 ∧ x.1 = i + j
  | [], i => ⟨rfl, rfl, List.Pairwise.nil, fun x => by simp [agesT]⟩
  | v :: l, i => by
    obtain ⟨h1, h2, h3, h4⟩ := ages_spec l (i + 1)
    have ev : (agesT i (v :: l)).val = (i, v) :: (agesT (i + 1) l).val := rfl
    refine ⟨?_, by rw [ev, List.length_cons, h2, List.length_cons], ?_, fun x => ?_⟩
    · simp only [agesT, cost_bind, cost_tick, cost_pure, h1, List.length_cons]; omega
    · rw [ev]
      refine List.pairwise_cons.2 ⟨fun x hx => ?_, h3⟩
      obtain ⟨j, -, e⟩ := (h4 x).1 hx
      dsimp only; omega
    · rw [ev, List.mem_cons, h4]
      constructor
      · rintro (rfl | ⟨j, e, e'⟩)
        · exact ⟨0, rfl, rfl⟩
        · exact ⟨j + 1, by simpa using e, by omega⟩
      · rintro ⟨j, e, e'⟩
        cases j with
        | zero => left; simp only [List.getElem?_cons_zero, Option.some.injEq] at e; exact Prod.ext e' e.symm
        | succ j => right; exact ⟨j, by simpa using e, by omega⟩

theorem tops_spec : ∀ (l : List (ℕ × Ev)) (s : Option ℤ), l.Pairwise (fun x y => x.2.c.1 < y.2.c.1 ∨ x.2.c.1 = y.2.c.1 ∧ x.1 < y.1) → (∀ x ∈ l, ∀ t ∈ s, t ≤ x.2.c.1) →
    (topsT s l).cost = l.length + 1 ∧ (topsT s l).val.length ≤ l.length ∧ (topsT s l).val.Pairwise (fun c c' => c.1 < c'.1) ∧
      ∀ c, c ∈ (topsT s l).val ↔ s ≠ some c.1 ∧ ∃ i, (i, (⟨c, true⟩ : Ev)) ∈ l ∧ ∀ y ∈ l, y.2.c.1 = c.1 → i ≤ y.1
  | [], s, _, _ => ⟨rfl, le_rfl, List.Pairwise.nil, fun x => by simp [topsT]⟩
  | x :: l, s, h, hs => by
    rw [List.pairwise_cons] at h
    obtain ⟨h1, h2, h3, h4⟩ := tops_spec l (some x.2.c.1) h.2 fun y hy t ht => by
      obtain rfl := Option.mem_some_iff.1 ht
      have := h.1 y hy; omega
    have ev : (topsT s (x :: l)).val = if s = some x.2.c.1 ∨ x.2.ins = false then (topsT (some x.2.c.1) l).val else x.2.c :: (topsT (some x.2.c.1) l).val := by
      simp only [topsT, val_bind]; split_ifs <;> rfl
    have ec : (topsT s (x :: l)).cost = l.length + 1 + 1 := by
      simp only [topsT, cost_bind, cost_tick, h1]; split_ifs <;> simp only [cost_pure] <;> omega
    -- the tail: other slots
    have tail : ∀ c, c ∈ (topsT (some x.2.c.1) l).val ↔ x.2.c.1 ≠ c.1 ∧ ∃ i, (i, (⟨c, true⟩ : Ev)) ∈ x :: l ∧ ∀ y ∈ x :: l, y.2.c.1 = c.1 → i ≤ y.1 := fun c => by
      rw [h4]
      constructor
      · rintro ⟨a, i, m, q⟩
        refine ⟨fun e => a (by rw [e]), i, List.mem_cons_of_mem _ m, fun y hy e => ?_⟩
        rcases List.mem_cons.1 hy with rfl | hy
        · exact (a (by rw [e])).elim
        · exact q y hy e
      · rintro ⟨a, i, m, q⟩
        rcases List.mem_cons.1 m with m | m
        · exact (a (by rw [← m])).elim
        · exact ⟨fun e => a (Option.some.inj e), i, m, fun y hy => q y (List.mem_cons_of_mem _ hy)⟩
    have big : ∀ c, c ∈ (topsT (some x.2.c.1) l).val → x.2.c.1 < c.1 := fun c hc => by
      obtain ⟨a, i, m, -⟩ := (h4 c).1 hc
      have k := h.1 _ m
      have : x.2.c.1 ≠ c.1 := fun e => a (by rw [e])
      dsimp only at k; omega
    refine ⟨by rw [ec]; rfl, ?_, ?_, fun c => ?_⟩
    · rw [ev]; split_ifs <;> simp only [List.length_cons] <;> omega
    · rw [ev]; split_ifs
      · exact h3
      · exact List.pairwise_cons.2 ⟨big, h3⟩
    · rw [ev]
      by_cases e : x.2.c.1 = c.1
      · have out : c ∉ (topsT (some x.2.c.1) l).val := fun hc => ((tail c).1 hc).1 e
        have only : (∃ i, (i, (⟨c, true⟩ : Ev)) ∈ x :: l ∧ ∀ y ∈ x :: l, y.2.c.1 = c.1 → i ≤ y.1) ↔ x.2 = ⟨c, true⟩ := by
          constructor
          · rintro ⟨i, m, q⟩
            rcases List.mem_cons.1 m with m | m
            · rw [← m]
            · have k := h.1 _ m
              have := q x List.mem_cons_self e
              dsimp only at k; omega
          · intro q
            refine ⟨x.1, by rw [← q]; exact List.mem_cons_self, fun y hy e' => ?_⟩
            rcases List.mem_cons.1 hy with rfl | hy
            · exact le_rfl
            · have := h.1 y hy; omega
        rw [only, ← e]
        split_ifs with q
        · refine iff_of_false out fun a => ?_
          rcases q with q | q
          · exact a.1 q
          · rw [a.2] at q; cases q
        · rw [not_or, Bool.not_eq_false] at q
          rw [List.mem_cons, or_iff_left out]
          refine ⟨fun a => ⟨q.1, ?_⟩, fun a => by rw [a.2]⟩
          rw [a, ← q.2]
      · have : c ∈ (if s = some x.2.c.1 ∨ x.2.ins = false then (topsT (some x.2.c.1) l).val else x.2.c :: (topsT (some x.2.c.1) l).val) ↔ c ∈ (topsT (some x.2.c.1) l).val := by
          split_ifs
          · rfl
          · rw [List.mem_cons, or_iff_right (fun a => e (by rw [a]))]
        rw [this, tail]
        refine ⟨fun a => ⟨fun hs' => ?_, a.2⟩, fun a => ⟨e, a.2⟩⟩
        obtain ⟨-, i, m, q⟩ := a
        have k1 := hs x List.mem_cons_self c.1 (by rw [hs']; rfl)
        have k2 := big c ((tail c).2 ⟨e, i, m, q⟩)
        omega

/-- The youngest entry of the slot of `c` is the point `c`. -/
def Alive (l : List Ev) (c : PaperText.Below.Pt) : Prop := ∃ i : ℕ, l[i]? = some (⟨c, true⟩ : Ev) ∧ ∀ (j : ℕ) (v : Ev), l[j]? = some v → v.c.1 = c.1 → i ≤ j

theorem now_spec (Z : List PaperText.Below.Pt) (log : List Ev) : (nowT Z log).val.Pairwise (fun c c' => c.1 < c'.1) ∧ (∀ c, c ∈ (nowT Z log).val ↔ Alive (log ++ Z.map fun c => ⟨c, true⟩) c) ∧
    (nowT Z log).val.length ≤ log.length + Z.length ∧ ∀ N : ℕ, log.length + Z.length ≤ N → (nowT Z log).cost ≤ (12 * DynLIS.CubeOuter.lg N + 18) * (log.length + Z.length + 1) := by
  set B := log ++ Z.map fun c => (⟨c, true⟩ : Ev) with hB
  have len : B.length = log.length + Z.length := by rw [hB, List.length_append, List.length_map]
  obtain ⟨a1, a2, a3, a4⟩ := ages_spec B 0
  obtain ⟨s1, s2, s3⟩ := sortT_spec bySlot (agesT 0 B).val
  have srt := s2 (fun a b c h h' => by unfold bySlot at *; rw [decide_eq_true_eq] at *; omega) fun a b => by unfold bySlot; rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]; omega
  have ne : (sortT bySlot (agesT 0 B).val).val.Pairwise fun x y => x.1 ≠ y.1 := (a3.imp fun h => Nat.ne_of_lt h).perm s1.symm fun h => h.symm
  have strict := (srt.and ne).imp (S := fun x y : ℕ × Ev => x.2.c.1 < y.2.c.1 ∨ x.2.c.1 = y.2.c.1 ∧ x.1 < y.1) fun {x y} h => by
    have h1 := h.1; unfold bySlot at h1; rw [decide_eq_true_eq] at h1
    have := h.2; omega
  obtain ⟨t1, t2, t3, t4⟩ := tops_spec _ none strict (by simp)
  have sl : (sortT bySlot (agesT 0 B).val).val.length = log.length + Z.length := by rw [s1.length_eq, a2, len]
  have ev : (nowT Z log).val = (topsT none (sortT bySlot (agesT 0 B).val).val).val := rfl
  have ec : (nowT Z log).cost = (Z.length + 1) + ((log.length + 1) + ((agesT 0 B).cost + ((sortT bySlot (agesT 0 B).val).cost + (topsT none (sortT bySlot (agesT 0 B).val).val).cost))) := rfl
  rw [ev, ec]
  refine ⟨t3, fun c => ?_, t2.trans sl.le, fun N hN => ?_⟩
  · rw [t4]
    constructor
    · rintro ⟨-, i, m, q⟩
      obtain ⟨j, e, e'⟩ := (a4 _).1 (s1.mem_iff.1 m)
      refine ⟨j, e, fun j' v ev' es => ?_⟩
      have := q (0 + j', v) (s1.mem_iff.2 ((a4 _).2 ⟨j', ev', rfl⟩)) es
      dsimp only at e' this; omega
    · rintro ⟨i, e, q⟩
      refine ⟨by simp, 0 + i, s1.mem_iff.2 ((a4 _).2 ⟨i, e, rfl⟩), fun y hy es => ?_⟩
      obtain ⟨j, e1, e2⟩ := (a4 _).1 (s1.mem_iff.1 hy)
      have := q j _ e1 es
      omega
  · have := s3 N (by rw [a2, len]; exact hN)
    rw [a2, len] at this
    rw [a1, t1, sl, len]
    nlinarith

/-! ### The log of a place -/

variable {b : ℕ} {W : Truth} {I : Place} {u D : ℕ}

/-- **The log of the events gives the present points.** -/
theorem alive_own (hW : W.Ok b) (h : u ≤ D) (c : PaperText.Below.Pt) : Alive ((I.own W u D).reverse ++ (ptsOf W I u).map fun c => ⟨c, true⟩) c ↔ c ∈ I.pop W D := by
  induction D, h using Nat.le_induction with
  | base =>
    rw [Place.own_self, List.reverse_nil, List.nil_append, ← Clock.mem_pts]
    constructor
    · rintro ⟨i, e, -⟩
      rw [List.getElem?_map] at e
      obtain ⟨c', h1, h2⟩ := Option.map_eq_some_iff.1 e
      obtain rfl : c' = c := congrArg Ev.c h2
      exact List.mem_of_getElem? h1
    · intro hc
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
      refine ⟨i, by rw [List.getElem?_map, List.getElem?_eq_getElem hi]; rfl, fun j v e es => ?_⟩
      rw [List.getElem?_map] at e
      obtain ⟨c', h1, rfl⟩ := Option.map_eq_some_iff.1 e
      obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 h1
      by_contra n
      have := List.pairwise_iff_getElem.1 (Clock.pts_rise (J := I) (D := u) hW) j i hj hi (by omega)
      dsimp only at es; omega
  | succ t ht ih =>
    rw [Place.own_split ht (Nat.le_succ t), List.reverse_append]
    rcases Ind.Tall.pop_step hW I t with ⟨h1, h2⟩ | ⟨v, h1, h2⟩
    · rw [h1, h2]; exact ih
    · rw [h1, List.reverse_singleton, List.append_assoc, List.singleton_append]
      set l := (I.own W u t).reverse ++ (ptsOf W I u).map fun c => (⟨c, true⟩ : Ev)
      have one := Ind.Tall.pop_single hW I t
      have one' := Ind.Tall.pop_single hW I (t + 1)
      have cons : Alive (v :: l) c ↔ v = ⟨c, true⟩ ∨ v.c.1 ≠ c.1 ∧ Alive l c := by
        constructor
        · rintro ⟨i, e, q⟩
          cases i with
          | zero => left; simpa using e
          | succ i =>
            right
            refine ⟨fun es => ?_, i, by simpa using e, fun j w ew es => ?_⟩
            · have := q 0 v rfl es; omega
            · have := q (j + 1) w (by simpa using ew) es; omega
        · rintro (rfl | ⟨a, i, e, q⟩)
          · exact ⟨0, rfl, fun _ _ _ _ => Nat.zero_le _⟩
          · refine ⟨i + 1, by simpa using e, fun j w ew es => ?_⟩
            cases j with
            | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at ew; subst ew; exact (a es).elim
            | succ j => have := q j w (by simpa using ew) es; omega
      rw [cons, ih]
      obtain ⟨vc, vi⟩ := v
      dsimp only at h2 ⊢
      cases vi with
      | true =>
        rw [if_pos rfl] at h2
        rw [h2.2, Finset.mem_insert]
        constructor
        · rintro (e | ⟨-, m⟩)
          · left; exact (congrArg Ev.c e).symm
          · exact Or.inr m
        · rintro (rfl | m)
          · exact Or.inl rfl
          · by_cases e : vc = c
            · left; rw [e]
            · refine Or.inr ⟨fun es => e ?_, m⟩
              exact one' _ (by rw [h2.2]; exact Finset.mem_insert_self _ _) _ (by rw [h2.2]; exact Finset.mem_insert_of_mem m) (Or.inl es)
      | false =>
        rw [if_neg (by simp)] at h2
        rw [h2.2, Finset.mem_erase]
        constructor
        · rintro (e | ⟨a, m⟩)
          · cases congrArg Ev.ins e
          · exact ⟨fun e => a (by rw [e]), m⟩
        · rintro ⟨a, m⟩
          exact Or.inr ⟨fun es => a (one _ m _ h2.1 (Or.inl es.symm)), m⟩

/-- **The present points are found.** -/
theorem now_own (hW : W.Ok b) (h : u ≤ D) : (nowT (ptsOf W I u) (I.own W u D).reverse).val = ptsOf W I D := by
  obtain ⟨h1, h2, -⟩ := now_spec (ptsOf W I u) (I.own W u D).reverse
  exact Clock.rise_eq h1 (Clock.pts_rise hW) fun c => by rw [h2, alive_own hW h, Clock.mem_pts]

end RangeLIS.Short.Fixed
