module

public import RangeLIS.CubeOuter.CalmRow
public import RangeLIS.CubeOuter.CalmOrder

/-!
# The table of rooms is right: `tableGood : HitStmt → LoadStmt → ∃ P, … TableGood (tableOps M π τ) (tabInv M) P T M l r`

The invariant `tabInv`: one row for a scale, at most `lg M` rows, every row is `RowOk`, and the rooms of all rows together are those of the list.
That the windows of one scale form a `Roof` comes from the order of the windows (`win_order`) and from `HitStmt`; `LoadStmt` bounds the number of the
windows, so a search in a row costs a logarithm of `M`. The price does not depend on the types, `T`, `M`, `l`, `r`.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter

open WaveLIS DirectLIS RangeLIS RangeLIS.Steps CubeBlock

/-- The invariant of the table. -/
def tabInv {π τ : Type} (M : ℕ) (s : O5.Table π τ) (rs : List (Room π τ)) : Prop :=
  (s.map O5.Row.k).Nodup ∧ s.length ≤ lg M ∧ (∀ R ∈ s, O5.RowOk R) ∧ ∀ ρ, ρ ∈ rs ↔ ∃ R ∈ s, ρ ∈ O5.rooms R

namespace O5

variable {π τ : Type} {T M N k : ℕ} {Y : Grid} {l r j : ℤ} {s : Table π τ} {rs : List (Room π τ)}

/-! ### Rooms at a column -/

theorem near_val (h : ∀ R ∈ s, RowOk R ∧ Roof ((rooms R).map Room.win)) (j : ℤ) :
    (near s j).val = s.flatMap fun R => (rooms R).filter fun ρ => meets ρ.win j := by
  induction s with
  | nil => rfl
  | cons R s ih =>
    have hR := h R List.mem_cons_self
    simp only [near, val_bind, List.flatMap_cons]
    rw [pick_val hR.1 hR.2, ih fun R' h' => h R' (List.mem_cons_of_mem _ h')]

theorem near_cost (h : ∀ R ∈ s, RowOk R ∧ R.size ≤ N) (j : ℤ) : (near s j).cost ≤ s.length * (lg N * (lg N + 2) + 3 * lg N + 9) + 1 := by
  induction s with
  | nil => simp [near]
  | cons R s ih =>
    have hR := h R List.mem_cons_self
    have h1 := ih fun R' h' => h R' (List.mem_cons_of_mem _ h')
    have h2 := seek_cost hR.1 (p := fun ρ => return reaches ρ.win j) (c := 0) (fun _ => le_rfl) hR.2
    have h3 := pick_cost j R.tree (near s j).val 3 (seek (fun ρ => return reaches ρ.win j) R).val
    have h4 := hR.1.depth
    have h5 := K3.lg_mono hR.2
    simp only [near, cost_bind, cost_tick, List.length_cons, Nat.succ_mul, add_zero] at *
    omega

/-! ### Replacing a room -/

theorem put_spec (ρ' : Room π τ) (hk : (s.map Row.k).Nodup) (h : ∀ R ∈ s, RowOk R ∧ Roof ((rooms R).map Room.win))
    (hm : ∃ R ∈ s, ∃ ρ ∈ rooms R, ρ.win = ρ'.win) : ((put s ρ').val.map Row.k = s.map Row.k) ∧ (∀ R ∈ (put s ρ').val, RowOk R) ∧
      ∀ ρ, (∃ R ∈ (put s ρ').val, ρ ∈ rooms R) ↔ ∃ ρ₀, (∃ R ∈ s, ρ₀ ∈ rooms R) ∧ turn ρ' ρ₀ = ρ := by
  have still : ∀ {R : Row π τ} {ρ}, RowOk R → R.k ≠ ρ'.win.k → ρ ∈ rooms R → turn ρ' ρ = ρ := fun hR ne hρ =>
    ite_eq_right fun e => ne (by rw [← e, hR.scale _ hρ])
  induction s with
  | nil => simp at hm
  | cons R s ih =>
    have hR := h R List.mem_cons_self
    have hs := fun R' h' => h R' (List.mem_cons_of_mem _ h')
    rw [List.map_cons, List.nodup_cons] at hk
    simp only [put, val_bind, val_ite]
    split_ifs with e
    · have mem : ρ'.win ∈ (rooms R).map Room.win := by
        obtain ⟨R', h', ρ, hρ, ew⟩ := hm
        rcases List.mem_cons.1 h' with rfl | h'
        · exact ew ▸ List.mem_map_of_mem hρ
        · exact absurd (by rw [e, ← ew, (hs R' h').1.scale _ hρ]; exact List.mem_map_of_mem h') hk.1
      obtain ⟨a, b⟩ := turn_spec hR.1 hR.2 mem
      have other : ∀ R' ∈ s, R'.k ≠ ρ'.win.k := fun R' h' g => hk.1 (by rw [e, ← g]; exact List.mem_map_of_mem h')
      refine ⟨rfl, fun R' h' => ?_, fun ρ => ?_⟩
      · rcases List.mem_cons.1 h' with rfl | h'
        · exact a
        · exact (hs R' h').1
      · simp only [val_pure, List.exists_mem_cons_iff]
        change ρ ∈ (set R.tree _ ρ').val.toList ∨ _ ↔ _
        rw [b, List.mem_map]
        constructor
        · rintro (⟨ρ₀, h₀, rfl⟩ | ⟨R', h', hρ⟩)
          · exact ⟨ρ₀, Or.inl h₀, rfl⟩
          · exact ⟨ρ, Or.inr ⟨R', h', hρ⟩, still (hs R' h').1 (other R' h') hρ⟩
        · rintro ⟨ρ₀, h₀ | ⟨R', h', hρ⟩, rfl⟩
          · exact Or.inl ⟨ρ₀, h₀, rfl⟩
          · exact Or.inr ⟨R', h', by rwa [still (hs R' h').1 (other R' h') hρ]⟩
    · obtain ⟨a, b, c⟩ := ih hk.2 hs (by
        obtain ⟨R', h', ρ, hρ, ew⟩ := hm
        rcases List.mem_cons.1 h' with rfl | h'
        · exact absurd (by rw [← ew, hR.1.scale _ hρ]) e
        · exact ⟨R', h', ρ, hρ, ew⟩)
      refine ⟨by simp only [val_pure, List.map_cons, a], fun R' h' => ?_, fun ρ => ?_⟩
      · rcases List.mem_cons.1 h' with rfl | h'
        · exact hR.1
        · exact b R' h'
      · simp only [val_pure, List.exists_mem_cons_iff]
        rw [c]
        constructor
        · rintro (hρ | ⟨ρ₀, h₀, rfl⟩)
          · exact ⟨ρ, Or.inl hρ, still hR.1 e hρ⟩
          · exact ⟨ρ₀, Or.inr h₀, rfl⟩
        · rintro ⟨ρ₀, h₀ | h₀, rfl⟩
          · exact Or.inl (by rwa [still hR.1 e h₀])
          · exact Or.inr ⟨ρ₀, h₀, rfl⟩

theorem put_cost (ρ' : Room π τ) (h : ∀ R ∈ s, RowOk R ∧ R.size ≤ N) : (put s ρ').cost ≤ s.length + (lg N * (lg N + 2) + lg N + 3) := by
  induction s with
  | nil => simp [put]
  | cons R s ih =>
    have hR := h R List.mem_cons_self
    have h1 := ih fun R' h' => h R' (List.mem_cons_of_mem _ h')
    have h2 := seek_cost hR.1 (p := fun ρ => return startLe ρ'.win ρ.win) (c := 0) (fun _ => le_rfl) hR.2
    have h3 := set_cost R.tree (seek (fun ρ => return startLe ρ'.win ρ.win) R).val ρ'
    have h4 := hR.1.depth
    have h5 := K3.lg_mono hR.2
    simp only [put, cost_bind, cost_tick, cost_ite, cost_pure, List.length_cons, add_zero] at *
    split_ifs <;> omega

/-! ### Build -/

theorem rows_spec : ∀ (f m k : ℕ) (rs : List (Room π τ)), m ≤ f → (∀ ρ ∈ rs, k ≤ ρ.win.k ∧ ρ.win.k < k + m) → (rs.map Room.win).Nodup →
    (∀ R ∈ (rows f k rs).val, k ≤ R.k) ∧ ((rows f k rs).val.map Row.k).Nodup ∧ (rows f k rs).val.length ≤ m ∧ (∀ R ∈ (rows f k rs).val, RowOk R) ∧
      (∀ ρ, ρ ∈ rs ↔ ∃ R ∈ (rows f k rs).val, ρ ∈ rooms R) ∧
      ∀ n, rs.length ≤ n → (rows f k rs).cost ≤ m * (4 * n * lg n + 5 * n + 6) + 1 := by
  intro f
  induction f with
  | zero =>
    intro m k rs hm hk _
    obtain rfl : rs = [] := List.eq_nil_iff_forall_not_mem.2 fun ρ hρ => by have := hk ρ hρ; omega
    simp [rows]
  | succ f ih =>
    intro m k rs hm hk hn
    cases rs with
    | nil => simp [rows]
    | cons ρ₀ rs₀ =>
      have hm1 : 1 ≤ m := by have := hk ρ₀ List.mem_cons_self; omega
      simp only [rows, val_bind, val_filterL, val_pure, cost_bind, cost_tick, cost_filterL, cost_pure]
      generalize ρ₀ :: rs₀ = rs at *
      have s1 : (rs.filter fun ρ => decide (ρ.win.k = k)).Sublist rs := List.filter_sublist
      have s2 : (rs.filter fun ρ => decide (ρ.win.k ≠ k)).Sublist rs := List.filter_sublist
      obtain ⟨a, b, c⟩ := mkRow_spec (k := k) (rs := rs.filter fun ρ => decide (ρ.win.k = k)) (fun ρ hρ => by simpa using (List.mem_filter.1 hρ).2)
        (hn.sublist (s1.map _))
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih (m - 1) (k + 1) (rs.filter fun ρ => decide (ρ.win.k ≠ k)) (by omega) (fun ρ hρ => by
        have := List.mem_filter.1 hρ
        have g := hk ρ this.1
        have : ρ.win.k ≠ k := by simpa using this.2
        omega) (hn.sublist (s2.map _))
      refine ⟨fun R hR => ?_, ?_, ?_, fun R hR => ?_, fun ρ => ?_, fun n hn' => ?_⟩
      · rcases List.mem_cons.1 hR with rfl | hR
        · exact b.ge
        · have := h1 R hR; omega
      · rw [List.map_cons, List.nodup_cons, b]
        refine ⟨fun hmem => ?_, h2⟩
        obtain ⟨R, hR, e⟩ := List.mem_map.1 hmem
        have := h1 R hR; omega
      · rw [List.length_cons]; omega
      · rcases List.mem_cons.1 hR with rfl | hR
        · exact a
        · exact h4 R hR
      · rw [List.exists_mem_cons_iff, c.mem_iff, ← h5, List.mem_filter, List.mem_filter]
        by_cases g : ρ.win.k = k <;> simp [g]
      · have h7 := mkRow_cost k (rs.filter fun ρ => decide (ρ.win.k = k)) (s1.length_le.trans hn')
        have h8 := h6 n (s2.length_le.trans hn')
        have e : m * (4 * n * lg n + 5 * n + 6) = (m - 1) * (4 * n * lg n + 5 * n + 6) + (4 * n * lg n + 5 * n + 6) := by
          conv_lhs => rw [← Nat.sub_add_cancel hm1, Nat.succ_mul]
        rw [e]
        omega

/-! ### The windows of a block -/

/-- The windows of a row have the properties of `Roof`. -/
theorem roof_of (hit : HitStmt) (hY : Sorted Y) (ht : 0 < T) (hw : (rs.map Room.win).toFinset = winsOf T M Y l r) {R : Row π τ} (hR : RowOk R)
    (sub : ∀ ρ ∈ rooms R, ρ ∈ rs) : Roof ((rooms R).map Room.win) := by
  have mem : ∀ w ∈ (rooms R).map Room.win, w ∈ winsOf T M Y l r ∧ w.k = R.k := fun w h => by
    obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.1 h
    exact ⟨hw ▸ List.mem_toFinset.2 (List.mem_map_of_mem (sub ρ hρ)), hR.scale ρ hρ⟩
  refine ⟨fun w h w' h' g g' => ?_, fun w h w' h' g => ?_, fun j => ?_⟩
  · exact (win_order hY ht (mem w h).1 (mem w' h').1 ((mem w h).2.trans (mem w' h').2.symm) g).1 g'
  · exact (win_order hY ht (mem w h).1 (mem w' h').1 ((mem w h).2.trans (mem w' h').2.symm) g).2
  · rw [← List.toFinset_card_of_nodup (hR.nodup.filter _)]
    refine (Finset.card_le_card fun w h => ?_).trans (hit T M R.k Y l r j hY ht).2
    obtain ⟨h1, h2⟩ := List.mem_filter.1 (List.mem_toFinset.1 h)
    exact Finset.mem_filter.2 ⟨(mem w h1).1, (mem w h1).2, meets_iff.1 h2⟩

theorem lg_le (hM : 1 ≤ M) : lg M ≤ M + 1 := K3.lg_le_of_lt (by
  rcases hM.lt_or_eq with h | rfl
  · have : M < 2 ^ M := Nat.lt_two_pow_self
    rw [pow_succ]; omega
  · norm_num)

/-- The number of rooms. -/
theorem count_rooms (load : LoadStmt) (hY : Sorted Y) (ht : 0 < T) (hTM : T ≤ M) (lr : l ≤ r) (hM : (r - l).toNat ≤ M) (hn : (rs.map Room.win).Nodup)
    (hw : (rs.map Room.win).toFinset = winsOf T M Y l r) : rs.length ≤ 10 * M ^ 2 := by
  have h1 := count_wins load hY ht lr hM
  rw [← hw, List.toFinset_card_of_nodup hn, List.length_map] at h1
  have h2 := lg_le (M := M) (by omega)
  have h3 : M + 1 ≤ 2 * M := by omega
  calc rs.length ≤ lg M * (5 * M) := h1
    _ ≤ (2 * M) * (5 * M) := by gcongr; omega
    _ = _ := by ring

end O5

open O5

/-- **The table of rooms.** -/
def tableGood (hit : HitStmt) (load : LoadStmt) : {P : Price // ∀ (π τ : Type) (T M : ℕ) (l r : ℤ),
    TableGood (tableOps M π τ) (tabInv M) P T M l r} := by
  obtain ⟨P, hP⟩ : {P : Price // ∀ n m κ, m ≤ 10 * n ^ 2 + 0 →
      lg m * (lg m * (lg m + 2) + 3 * lg m + 9) + 1 + (lg m + (lg m * (lg m + 2) + lg m + 3)) +
      lg m * (4 * lg m + 11) + 1 ≤ P.unit n κ} :=
    K3.Cheap.poly (f := fun m _ => lg m * (lg m * (lg m + 2) + 3 * lg m + 9) + 1 + (lg m + (lg m * (lg m + 2) + lg m + 3)) +
      lg m * (4 * lg m + 11) + 1)
      (by cheap) 10 2 0
  refine ⟨P, fun π τ T M l r Y rs hY hT hTM lr hM hn hw => ?_⟩
  have hP := hP M (10 * M ^ 2) 0 le_rfl
  have hN : M ≤ 10 * M ^ 2 := by nlinarith
  have cnt := count_rooms load hY hT hTM lr hM hn hw
  have lgM : lg M ≤ lg (10 * M ^ 2) := K3.lg_mono hN
  generalize hN' : 10 * M ^ 2 = N at *
  constructor
  · have hk : ∀ ρ ∈ rs, 0 ≤ ρ.win.k ∧ ρ.win.k < 0 + lg M := fun ρ hρ => by
      have h1 := win_scale (hw ▸ List.mem_toFinset.2 (List.mem_map_of_mem hρ) : ρ.win ∈ winsOf T M Y l r) hT
      have h2 : 2 ^ ρ.win.k ≤ M + 2 := by nlinarith [Nat.one_le_two_pow (n := ρ.win.k)]
      have := Nat.le_log_of_pow_le (by decide : 1 < 2) h2
      unfold lg; omega
    obtain ⟨-, a, b, c, d, e⟩ := rows_spec (M + 1) (lg M) 0 rs (lg_le (by omega)) hk hn
    refine ⟨⟨a, b, c, d⟩, (e rs.length le_rfl).trans ?_⟩
    have h1 : lg rs.length ≤ lg N := K3.lg_mono cnt
    calc lg M * (4 * rs.length * lg rs.length + 5 * rs.length + 6) + 1
        ≤ lg N * (4 * rs.length * lg N + 5 * rs.length + 6) + 1 := by gcongr
      _ ≤ (lg N * (4 * lg N + 11) + 1) * (rs.length + 1) := by nlinarith [Nat.zero_le (lg N * lg N), Nat.zero_le (lg N * rs.length)]
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  · rintro s ⟨h1, h2, h3, h4⟩
    have sub : ∀ R ∈ s, ∀ ρ ∈ rooms R, ρ ∈ rs := fun R hR ρ hρ => (h4 ρ).2 ⟨R, hR, hρ⟩
    have roof : ∀ R ∈ s, RowOk R ∧ Roof ((rooms R).map Room.win) := fun R hR => ⟨h3 R hR, roof_of hit hY hT hw (h3 R hR) (sub R hR)⟩
    have size : ∀ R ∈ s, RowOk R ∧ R.size ≤ N := fun R hR => ⟨h3 R hR, by
      rw [← (h3 R hR).size, ← List.length_map (f := Room.win), ← List.toFinset_card_of_nodup (h3 R hR).nodup]
      refine le_trans (Finset.card_le_card fun w hw' => ?_) ((List.toFinset_card_le _).trans_eq
        (List.length_map (f := Room.win) (as := rs)) |>.trans cnt)
      obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hw')
      exact List.mem_toFinset.2 (List.mem_map_of_mem (sub R hR ρ hρ))⟩
    constructor
    · intro j
      change (near s j).val.Nodup ∧ (∀ ρ, ρ ∈ (near s j).val ↔ _) ∧ (near s j).val.length ≤ _ ∧ (near s j).cost ≤ _
      rw [near_val roof j]
      refine ⟨List.nodup_flatMap.2 ⟨fun R hR => ((h3 R hR).nodup.of_map _).filter _, ?_⟩, fun ρ => ?_, ?_, ?_⟩
      · rw [List.Nodup, List.pairwise_map] at h1
        refine h1.imp_of_mem fun hR hR' ne ρ hρ hρ' => ne ?_
        rw [← (h3 _ hR).scale ρ (List.mem_of_mem_filter hρ), ← (h3 _ hR').scale ρ (List.mem_of_mem_filter hρ')]
      · rw [List.mem_flatMap, h4]
        simp only [List.mem_filter, meets_iff]
        exact ⟨fun ⟨R, a, b, c⟩ => ⟨⟨R, a, b⟩, c⟩, fun ⟨⟨R, a, b⟩, c⟩ => ⟨R, a, b, c⟩⟩
      · rw [List.length_flatMap]
        refine (List.sum_le_length_nsmul _ 3 fun x hx => ?_).trans ?_
        · obtain ⟨R, hR, rfl⟩ := List.mem_map.1 hx
          have := (roof R hR).2.few j
          rw [List.filter_map, List.length_map] at this
          exact this
        · rw [List.length_map, smul_eq_mul]; omega
      · refine (near_cost size j).trans ?_
        have : s.length * (lg N * (lg N + 2) + 3 * lg N + 9) ≤ lg N * (lg N * (lg N + 2) + 3 * lg N + 9) := Nat.mul_le_mul_right _ (h2.trans lgM)
        omega
    · intro ρ' hρ'
      obtain ⟨ρ₀, h₀, e₀⟩ := List.mem_map.1 hρ'
      obtain ⟨R, hR, hR'⟩ := (h4 ρ₀).1 h₀
      obtain ⟨a, b, c⟩ := put_spec ρ' h1 roof ⟨R, hR, ρ₀, hR', e₀⟩
      refine ⟨⟨?_, ?_, b, fun ρ => ?_⟩, ?_⟩
      · change ((put s ρ').val.map Row.k).Nodup
        rw [a]; exact h1
      · have := congrArg List.length a
        rw [List.length_map, List.length_map] at this
        exact this.trans_le h2
      · refine Iff.trans ?_ (c ρ).symm
        rw [List.mem_map]
        simp only [← h4]
        rfl
      · refine (put_cost ρ' size).trans ?_
        have := h2.trans lgM
        omega

end DynLIS.CubeOuter
