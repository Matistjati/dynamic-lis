module

public import RangeLIS.BelowHalf.PieceGeoSpec
public import RangeLIS.BelowHalf.StoreArr

/-!
# Part 7, the geometry of a small piece: the small programs of `PieceDefs.lean`

`eachFrom`, `each`, `climb`, `rects`, `top`, `fill`, `fillAll`: what they return and what they cost. An array with sharing has explicit costs here (`tab_spec`, `lg n' + 2` for `n'`
places), since the number of terms of a piece is only polynomial in `n`.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Piece

open Steps WaveLIS Store
open DynLIS.CubeOuter (lg)

variable {α β : Type} {n c : ℕ}

/-! ### Loops -/

theorem eachFrom_val (f : ℕ → Steps β) : ∀ d k, (eachFrom f k d).val = (List.range' k d).map fun i => (f i).val
  | 0, _ => rfl
  | d + 1, k => by simp only [eachFrom, val_bind, val_pure, eachFrom_val f d (k + 1), List.range'_succ, List.map_cons]

theorem eachFrom_cost (f : ℕ → Steps β) : ∀ d k, (∀ i, k ≤ i → i < k + d → (f i).cost ≤ c) → (eachFrom f k d).cost ≤ d * (c + 1) + 1
  | 0, _, _ => by simp [eachFrom]
  | d + 1, k, h => by
    have a := h k le_rfl (by omega)
    have b := eachFrom_cost f d (k + 1) fun i h1 h2 => h i (by omega) (by omega)
    simp only [eachFrom, cost_bind, cost_tick, cost_pure, Nat.succ_mul]; omega

theorem each_spec (d : ℕ) (f : ℕ → Steps β) (h : ∀ i < d, (f i).cost ≤ c) : (each d f).val.size = d ∧ (∀ i x, (each d f).val.getD i x = if i < d then (f i).val else x) ∧
    (each d f).cost ≤ d * (c + 2) + 2 := by
  have a := eachFrom_cost (c := c) f d 0 fun i _ h2 => h i (by omega)
  simp only [each, val_bind, val_toArrayL, cost_bind, cost_toArrayL, eachFrom_val]
  refine ⟨by simp, fun i x => ?_, by simp only [List.length_map, List.length_range', Nat.mul_add] at a ⊢; omega⟩
  by_cases hi : i < d <;> simp [hi]

theorem climb_spec {H S : ℕ} : ∀ f k, H ≤ S * 2 ^ (k + f) → let r := climb H f (S * 2 ^ k) k
    k ≤ r.val ∧ H ≤ S * 2 ^ r.val ∧ (r.val = k ∨ S * 2 ^ (r.val - 1) < H) ∧ r.cost = r.val - k + 1
  | 0, k, h => by simpa [climb] using h
  | f + 1, k, h => by
    by_cases c : H ≤ S * 2 ^ k
    · simpa [climb, c] using c
    · obtain ⟨a1, a2, a3, a4⟩ := climb_spec (H := H) (S := S) f (k + 1) (by rwa [Nat.add_right_comm])
      have e : 2 * (S * 2 ^ k) = S * 2 ^ (k + 1) := by ring
      simp only [climb, val_bind, val_ite, cost_bind, cost_ite, cost_tick, c, if_false, e]
      refine ⟨by omega, a2, Or.inr ?_, by omega⟩
      rcases a3 with a3 | a3
      · rw [a3, Nat.add_sub_cancel]; omega
      · exact a3

/-! ### Rectangles -/

theorem rects_spec (f : ℕ → α → Option Rect) : ∀ (xs : List α) (t : ℕ), (∀ R, R ∈ (rects (fun k x => return f k x) t xs).val ↔ (∃ j x, xs[j]? = some x ∧ f (t + j) x = some R) ∧ R.a < R.b ∧ R.u < R.v) ∧
    (rects (fun k x => return f k x) t xs).val.length ≤ xs.length ∧ (rects (fun k x => return f k x) t xs).cost = xs.length + 1
  | [], t => ⟨fun R => by simp [rects], by simp [rects], by simp [rects]⟩
  | x :: xs, t => by
    obtain ⟨a, b, c⟩ := rects_spec f xs (t + 1)
    have cut : ∀ R, (∃ j y, (x :: xs)[j]? = some y ∧ f (t + j) y = some R) ↔ f t x = some R ∨ ∃ j y, xs[j]? = some y ∧ f (t + 1 + j) y = some R := fun R => by
      constructor
      · rintro ⟨j, y, h1, h2⟩
        cases j with
        | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at h1; subst h1; exact Or.inl h2
        | succ j => exact Or.inr ⟨j, y, by simpa using h1, by rw [← h2]; congr 1; omega⟩
      · rintro (h | ⟨j, y, h1, h2⟩)
        · exact ⟨0, x, rfl, h⟩
        · exact ⟨j + 1, y, by simpa using h1, by rw [← h2]; congr 1; omega⟩
    simp only [cut, or_and_right]
    simp only [rects, val_bind, val_pure, cost_bind, cost_tick, cost_pure]
    cases e : f t x with
    | none =>
      simp only [val_pure, cost_pure, reduceCtorEq, false_and, false_or, List.length_cons]
      exact ⟨a, by omega, by omega⟩
    | some Q =>
      simp only [val_pure, cost_pure, List.length_cons, Option.some.injEq]
      split_ifs with h
      · refine ⟨fun R => ?_, by simpa using b, by omega⟩
        rw [List.mem_cons, a]
        refine or_congr ⟨fun h' => ⟨h'.symm, h' ▸ h⟩, fun h' => h'.1.symm⟩ Iff.rfl
      · refine ⟨fun R => ?_, by omega, by omega⟩
        rw [a]
        exact ⟨Or.inr, fun h' => h'.elim (fun h' => absurd (h'.1 ▸ h'.2) h) id⟩

/-! ### The best of a list -/

theorem top_spec : ∀ l : List (Option ℤ), (top l).cost = l.length + 1 ∧ match (top l).val with
    | none => ∀ x ∈ l, x = none
    | some v => some v ∈ l ∧ ∀ u, some u ∈ l → u ≤ v
  | [] => ⟨rfl, fun x hx => by cases hx⟩
  | x :: xs => by
    obtain ⟨a, b⟩ := top_spec xs
    simp only [top, val_bind, val_pure, cost_bind, cost_tick, cost_pure, List.length_cons]
    refine ⟨by omega, ?_⟩
    cases h : (top xs).val with
    | none =>
      rw [h] at b
      cases x with
      | none => simpa using b
      | some x =>
        refine ⟨by simp, fun u hu => ?_⟩
        rcases List.mem_cons.1 hu with e | e
        · exact (Option.some.inj e).le
        · exact absurd (b _ e) (by simp)
    | some v =>
      rw [h] at b
      cases x with
      | none => exact ⟨by simp [b.1], fun u hu => b.2 u (by simpa using hu)⟩
      | some x =>
        refine ⟨?_, fun u hu => ?_⟩
        · rcases le_total x v with e | e
          · rw [max_eq_right e]; simp [b.1]
          · rw [max_eq_left e]; simp
        · rcases List.mem_cons.1 hu with e | e
          · rw [Option.some.inj e]; exact le_max_left _ _
          · exact (b.2 u e).trans (le_max_right _ _)

/-- The maximum if it is attained and nothing is better. -/
theorem top_eq {l : List (Option ℤ)} {v : ℤ} (h1 : some v ∈ l) (h2 : ∀ u, some u ∈ l → u ≤ v) : (top l).val = some v := by
  have := (top_spec l).2
  cases h : (top l).val with
  | none => rw [h] at this; exact absurd (this _ h1) (by simp)
  | some w => rw [h] at this; exact congrArg some (le_antisymm (h2 _ this.1) (this.2 _ h1))

/-! ### Arrays with sharing, explicit costs -/

theorem tab_spec {m : ℕ} : (Table.Is 0 (m : ℤ) (Table.start (α := α) 0 (m : ℤ)).val fun _ => none) ∧ (Table.start (α := α) 0 (m : ℤ)).cost ≤ lg m + 1 ∧
    ∀ (T : Table α) (F : ℤ → Option α), Table.Is 0 (m : ℤ) T F → ∀ i : ℕ, i ≤ m → ((T.get i).val = F i ∧ (T.get i).cost ≤ lg m + 2) ∧
      ∀ x, Table.Is 0 (m : ℤ) (T.put i x).val (fun j => if j = i then some x else F j) ∧ (T.put i x).cost ≤ lg m + 2 := by
  obtain ⟨a, b, c, d⟩ := DynLIS.CubeBlock.K3.wide_spec m
  have sm : ∀ n : ℕ, (m : ℤ) - 0 ≤ n → lg m ≤ lg n := fun n h => DynLIS.CubeBlock.K3.lg_mono (by omega)
  refine ⟨⟨rfl, rfl, ?_, fun n hn => ?_, trivial, Nat.zero_le _, fun i _ _ => rfl⟩, ?_, fun T F H i hi => ⟨⟨?_, ?_⟩, fun x => ⟨?_, ?_⟩⟩⟩
  · simp only [Table.start, val_bind, val_pure, sub_zero, Int.toNat_natCast]; omega
  · have := sm n hn
    simp only [Table.start, val_bind, val_pure, sub_zero, Int.toNat_natCast]; omega
  · simp only [Table.start, cost_bind, cost_pure, sub_zero, Int.toNat_natCast]; omega
  · rw [Table.get, H.lo_eq, H.hi_eq]; exact H.val i (by omega) (by omega)
  · have := Arr.look_cost i T.t T.lo (T.hi + 1)
    have := H.dep; have := H.small m (by omega)
    rw [Table.get]; omega
  · obtain ⟨a, b, -, d⟩ := Arr.put_ok i x T.d 0 (m + 1) T.t H.ok H.dep (by have := H.wide; omega) (by omega) (by omega)
    refine ⟨H.lo_eq, H.hi_eq, H.wide, H.small, ?_, ?_, fun j j1 j2 => ?_⟩
    · simp only [Table.put, val_bind, val_pure, H.lo_eq, H.hi_eq]; exact a
    · simp only [Table.put, val_bind, val_pure, H.lo_eq, H.hi_eq]; exact b
    · simp only [Table.put, val_bind, val_pure, H.lo_eq, H.hi_eq]; rw [d j j1 (by omega), H.val j j1 j2]
  · obtain ⟨-, -, c, -⟩ := Arr.put_ok i x T.d 0 (m + 1) T.t H.ok H.dep (by have := H.wide; omega) (by omega) (by omega)
    have := H.small m (by omega)
    simp only [Table.put, cost_bind, cost_pure, H.lo_eq, H.hi_eq]; omega

/-! ### Entering all terms -/

theorem fill_append (f : Entry → Steps α) : ∀ (es es' : List Entry) (A : Table α), (fill f (es ++ es') A).val = (fill f es' (fill f es A).val).val ∧
    (fill f (es ++ es') A).cost + 1 = (fill f es A).cost + (fill f es' (fill f es A).val).cost
  | [], es', A => ⟨rfl, by simp only [fill, List.nil_append, val_bind, val_pure, cost_bind, cost_tick, cost_pure]; omega⟩
  | e :: es, es', A => by
    obtain ⟨a, b⟩ := fill_append f es es' (A.put e.id (f e).val).val
    simp only [List.cons_append, fill, val_bind, cost_bind, cost_tick]
    exact ⟨a, by omega⟩

/-- The whole tree is as good as the list of its entries. -/
theorem fillAll_eq (f : Entry → Steps α) : ∀ (p : Part) (A : Table α), (fillAll f p A).val = (fill f p.entries A).val ∧
    (fillAll f p A).cost + 3 ≤ (fill f p.entries A).cost + 4 * p.entries.length
  | .leaf e, A => by
    simp only [fillAll, Part.entries, val_bind, cost_bind, cost_tick, List.length_singleton]
    exact ⟨trivial, by omega⟩
  | .node c es L R, A => by
    obtain ⟨a1, a2⟩ := fillAll_eq f L (fill f es A).val
    obtain ⟨b1, b2⟩ := fillAll_eq f R (fill f L.entries (fill f es A).val).val
    obtain ⟨c1, c2⟩ := fill_append f L.entries R.entries (fill f es A).val
    obtain ⟨d1, d2⟩ := fill_append f es (L.entries ++ R.entries) A
    simp only [fillAll, Part.entries, val_bind, cost_bind, cost_tick, List.length_append, d1, c1, a1, b1]
    exact ⟨trivial, by omega⟩

theorem fill_spec {m : ℕ} (f : Entry → Steps α) : ∀ (es : List Entry) (A : Table α) (F : ℤ → Option α), Table.Is 0 (m : ℤ) A F → (∀ e ∈ es, e.id ≤ m) → (es.map Entry.id).Nodup →
    ∃ F', Table.Is 0 (m : ℤ) (fill f es A).val F' ∧ (∀ e ∈ es, F' e.id = some (f e).val) ∧ (∀ i, (∀ e ∈ es, (e.id : ℤ) ≠ i) → F' i = F i) ∧
      (fill f es A).cost ≤ (es.map fun e => (f e).cost).sum + (lg m + 3) * es.length + 1
  | [], A, F, H, _, _ => ⟨F, H, by simp, fun _ _ => rfl, by simp [fill]⟩
  | e :: es, A, F, H, hm, hd => by
    obtain ⟨a, b⟩ := ((tab_spec (α := α) (m := m)).2.2 A F H e.id (hm e (by simp))).2 (f e).val
    obtain ⟨F', c1, c2, c3, c4⟩ := fill_spec f es _ _ a (fun e he => hm e (by simp [he])) (List.nodup_cons.1 hd).2
    have out : ∀ e' ∈ es, (e'.id : ℤ) ≠ e.id := fun e' he h => (List.nodup_cons.1 hd).1 (by rw [← Int.natCast_inj.1 h]; exact List.mem_map_of_mem he)
    refine ⟨F', by simpa only [fill, val_bind] using c1, fun e' he => ?_, fun i hi => ?_, ?_⟩
    · rcases List.mem_cons.1 he with rfl | he
      · rw [c3 _ out, if_pos rfl]
      · exact c2 _ he
    · rw [c3 i fun e' he => hi e' (by simp [he]), if_neg (fun h => hi e (by simp) h.symm)]
    · simp only [fill, val_bind, cost_bind, cost_tick, List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]; omega

end RangeLIS.BelowHalf.Piece
