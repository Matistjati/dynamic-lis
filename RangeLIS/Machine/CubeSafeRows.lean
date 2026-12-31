import RangeLIS.Machine.CubeSafeNums

/-!
# The conditions of the row trees, for any entry function

`build`, `ask` and `repair` get an entry function `e`; `D v j` says where it may be asked. Shown here: `Safe` holds if `D v j` holds for the rows `v` of the tree and

* the column `j` of the question (`ask_safe`),
* the columns in the given arrays (`build_safe`, `repair_safe`), where twice the length of each array and the number of rows fit into a word (`Setting.Upto X`).

`build_mem`, `repair_rows`: the rows of the trees that are made are rows that were given.

What an entry returns is only compared, never added to anything. So no bound on it is asked for, and nothing about the values of `e` is used: not that they are sorted, nor that the tree answers right.

NOT said here: that the entries of the layers (`O3.firstE`, `O3.secondE`, `O4.entryE`) are right on `D`; that is a condition of the layers. An example on a machine: `CubeSafeTest.lean`.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.CubeSafe

open DynLIS.CubeOuter DynLIS.CubeOuter.O1 DynLIS.CubeBlock Steps
open C.DynLIS.CubeOuter C.DynLIS.CubeBlock

variable {σ : Setting} {X : ℕ} {e : ℤ → ℤ → Steps (Option ℤ)} {cs : List (Array ℤ)} {D : ℤ → ℤ → Prop}

/-- The search in `0 … n - 1`. -/
theorem first_index (h : σ.Upto X) {n : ℕ} (hn : 2 * n + 2 ≤ X) {p : ℤ → Steps Bool} {D : ℤ → Prop} (hD : ∀ i : ℤ, 0 ≤ i → i < n → D i) : K3.first.Safe σ 0 ((n : ℤ) - 1) p D := by
  have f : ∀ {z : ℤ}, -1 ≤ z → z ≤ 2 * n + 1 → σ.fits z = true := fun h1 h2 => h.int (by rw [abs_le]; constructor <;> omega)
  refine ⟨fun l r => 0 ≤ l ∧ r ≤ (n : ℤ) - 1 ∧ l ≤ r + 1, ⟨le_rfl, le_rfl, by omega⟩, ?_⟩
  rintro l r ⟨p1, p2, p3⟩
  refine ⟨fun _ => f ?_ ?_, fun _ => hD _ ?_ ?_, fun _ => ⟨p1, ?_, ?_⟩, fun _ => f ?_ ?_, fun _ => f ?_ ?_, fun _ _ _ _ => ⟨?_, p2, ?_⟩, fun _ _ _ _ => f ?_ ?_, fun _ _ _ _ => f ?_ ?_, fun _ => f ?_ ?_⟩ <;> omega

/-- **A question.** -/
theorem ask_safe {tie : Bool} {t : RowTree} {j : ℤ} (hD : ∀ v ∈ t.rows, D v j) : O1.ask.Safe σ e tie t j D := by
  refine ⟨fun _ t j => ∀ v ∈ t.rows, D v j, hD, fun tie t j hD => ⟨?_, fun _ _ _ _ _ _ => trivial, ?_, ?_⟩⟩
  · rintro v rfl; exact hD v (List.mem_singleton_self v)
  · rintro _ _ _ _ l r rfl _ v hv; exact hD v (List.mem_append_right _ hv)
  · rintro _ _ _ _ l r rfl _ v hv; exact hD v (List.mem_append_left _ hv)

theorem least_safe (h : σ.Upto X) {p : ℤ → Steps Bool} {D : ℤ → Prop} (hn : ∀ a ∈ cs, 2 * a.size + 2 ≤ X) (hD : ∀ j ∈ colsOf cs, D j) : O1.least.Safe σ p cs D := by
  refine ⟨fun cs => (∀ a ∈ cs, 2 * a.size + 2 ≤ X) ∧ ∀ j ∈ colsOf cs, D j, ⟨hn, hD⟩, ?_⟩
  rintro cs ⟨hn, hD⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro a cs rfl
    have := hn a List.mem_cons_self
    exact h.int (by rw [abs_le]; constructor <;> omega)
  · rintro a cs rfl
    refine first_index h (hn a List.mem_cons_self) fun i h0 h1 => hD _ (mem_colsOf List.mem_cons_self ?_)
    have hi : i.toNat < a.size := by omega
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some]
    exact Array.getElem_mem_toList hi
  · rintro a cs rfl
    exact ⟨fun b hb => hn b (List.mem_cons_of_mem _ hb), fun j ⟨b, hb, hj⟩ => hD j ⟨b, List.mem_cons_of_mem _ hb, hj⟩⟩

theorem join_safe (h : σ.Upto X) (hn : ∀ a ∈ cs, 2 * a.size + 2 ≤ X) {l r : RowTree} (hl : ∀ v ∈ l.rows, ∀ j ∈ colsOf cs, D v j) (hr : ∀ v ∈ r.rows, ∀ j ∈ colsOf cs, D v j) :
    O1.join.Safe σ e cs l r D :=
  ⟨least_safe h hn fun j hj => ⟨ask_safe fun v hv => hr v hv j hj, ask_safe fun v hv => hl v hv j hj⟩,
    least_safe h hn fun j hj => ⟨ask_safe fun v hv => hr v hv j hj, ask_safe fun v hv => hl v hv j hj⟩⟩

/-! ### `build` -/

theorem grow_mem (n : ℕ) (rs : List ℤ) : (∀ v ∈ (grow e cs n rs).val.1.rows, v ∈ rs) ∧ ∀ v ∈ (grow e cs n rs).val.2, v ∈ rs := by
  induction n using Nat.strong_induction_on generalizing rs with
  | _ n ih =>
    rcases Nat.lt_or_ge n 2 with h | h
    · obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
      · rw [grow_zero]; exact ⟨fun v hv => absurd hv List.not_mem_nil, fun v hv => hv⟩
      · cases rs with
        | nil => rw [grow.eq_def]; exact ⟨fun v hv => absurd hv List.not_mem_nil, fun v hv => hv⟩
        | cons a rs => rw [grow_one]; exact ⟨fun v hv => List.mem_singleton.1 hv ▸ List.mem_cons_self, fun v hv => List.mem_cons_of_mem _ hv⟩
    · rw [grow_two h]
      obtain ⟨a1, a2⟩ := ih (n / 2) (by omega) rs
      obtain ⟨b1, b2⟩ := ih (n - n / 2) (by omega) (grow e cs (n / 2) rs).val.2
      exact ⟨fun v hv => (List.mem_append.1 hv).elim (a1 v) fun hv => a2 v (b1 v hv), fun v hv => a2 v (b2 v hv)⟩

theorem grow_safe (h : σ.Upto X) (hn : ∀ a ∈ cs, 2 * a.size + 2 ≤ X) {n : ℕ} {rs : List ℤ} (hD : ∀ v ∈ rs, ∀ j ∈ colsOf cs, D v j) : O1.grow.Safe σ e cs n rs D := by
  refine ⟨fun cs' _ rs => cs' = cs ∧ ∀ v ∈ rs, ∀ j ∈ colsOf cs, D v j, ⟨rfl, hD⟩, ?_⟩
  rintro _ n rs ⟨rfl, hD⟩
  refine ⟨fun _ => ⟨rfl, hD⟩, ?_, ?_⟩
  · rintro _ _ rfl; exact ⟨rfl, fun v hv => hD v ((grow_mem _ _).2 v hv)⟩
  · rintro _ _ rfl _ rfl
    exact join_safe h hn (fun v hv => hD v ((grow_mem _ _).1 v hv)) fun v hv => hD v ((grow_mem _ _).2 v ((grow_mem _ _).1 v hv))

theorem build_mem {rs : List ℤ} : ∀ v ∈ (O1.build e cs rs).val.rows, v ∈ rs := (grow_mem _ rs).1

/-- **A new tree.** -/
theorem build_safe (h : σ.Upto X) (hn : ∀ a ∈ cs, 2 * a.size + 2 ≤ X) {rs : List ℤ} (hr : rs.length ≤ X) (hD : ∀ v ∈ rs, ∀ j ∈ colsOf cs, D v j) : O1.build.Safe σ e cs rs D :=
  ⟨lenL_safe σ (hr.trans h), fun _ _ => grow_safe h hn hD⟩

/-! ### `repair` -/

theorem repair_rows (ms : List ℤ) (t : RowTree) : (O1.repair e cs ms t).val.rows = t.rows := by
  induction t generalizing ms with
  | nil => rfl
  | leaf v => rfl
  | node a b s w l r hl hr =>
    rw [repair_node]
    split_ifs
    · rfl
    · show (O1.join e cs _ _).val.rows = _
      rw [join_rows, hl, hr]; rfl

/-- **A changed tree.** No condition on the marks. -/
theorem repair_safe (h : σ.Upto X) (hn : ∀ a ∈ cs, 2 * a.size + 2 ≤ X) {ms : List ℤ} {t : RowTree} (hD : ∀ v ∈ t.rows, ∀ j ∈ colsOf cs, D v j) : O1.repair.Safe σ e cs ms t D := by
  refine ⟨fun cs' _ t => cs' = cs ∧ ∀ v ∈ t.rows, ∀ j ∈ colsOf cs, D v j, ⟨rfl, hD⟩, ?_⟩
  rintro _ ms t ⟨rfl, hD⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intros; exact filterL_safe σ fun _ _ => trivial
  · rintro _ _ _ _ l r rfl _ _ _; exact ⟨rfl, fun v hv => hD v (List.mem_append_left _ hv)⟩
  · rintro _ _ _ _ l r rfl _ _ _; exact ⟨rfl, fun v hv => hD v (List.mem_append_right _ hv)⟩
  · rintro _ _ _ _ l r rfl _ _ _ _ rfl _ rfl
    exact join_safe h hn (fun v hv => hD v (List.mem_append_left _ (repair_rows _ _ ▸ hv))) fun v hv => hD v (List.mem_append_right _ (repair_rows _ _ ▸ hv))

end RangeLIS.Machine.CubeSafe
