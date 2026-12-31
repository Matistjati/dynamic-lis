import RangeLIS.Machine.CubeSpot

/-!
# The conditions of the outer layers: LENGTHS of the stored lists and arrays, 1: one part, one room, the table

Nothing about the machine. `LayerTidy`, `PartTidy`, `RoomTidy` (`CubeSpot.lean`) hold for a new part, and every operation of a part keeps them, for every reader, every point and every
index. Only a new value makes a list longer (`news`, `newA`); there the bound is that the list is increasing, and `Words.Nums` bounds its elements.

The table: every room of the result of `near`, `put`, `rows` is an old room or the new one (`rooms_near`, `rooms_put`, `rooms_rows`). This holds for every table, also for one that is not in order.

NOT said here: that a list is short because the program is fast, and the length of a list that is made during an operation and is not stored.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.CubeSafe

open DynLIS DynLIS.CubeBlock DynLIS.CubeOuter WaveLIS DirectLIS RangeLIS.Steps
open DynLIS.CubeOuter.O7 (bd Blocks)
open Words (BlockT)

/-! ### An increasing list -/

theorem insert_up {y : ℤ} : ∀ {l : List ℤ}, l.Pairwise (· < ·) → (O3.insertS y l).val.Pairwise (· < ·)
  | [], _ => List.pairwise_singleton _ _
  | x :: l, h => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    simp only [O3.insertS, val_bind, val_ite, val_pure]
    split_ifs with a b
    · exact List.pairwise_cons.2 ⟨fun v hv => (List.mem_cons.1 hv).elim (fun e => e ▸ a) fun hv => a.trans (h1 v hv), h⟩
    · exact h
    · exact List.pairwise_cons.2 ⟨fun v hv => (Words.insert_mem hv).elim (fun e => by omega) (h1 v), insert_up h2⟩

theorem insert_up' {y : ℤ} : ∀ {l : List ℤ}, l.Pairwise (· < ·) → (O4.insertS y l).val.Pairwise (· < ·)
  | [], _ => List.pairwise_singleton _ _
  | x :: l, h => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    simp only [O4.insertS, val_bind, val_ite, val_pure]
    split_ifs with a b
    · exact List.pairwise_cons.2 ⟨fun v hv => (List.mem_cons.1 hv).elim (fun e => e ▸ a) fun hv => a.trans (h1 v hv), h⟩
    · exact h
    · exact List.pairwise_cons.2 ⟨fun v hv => (Words.insert_mem' hv).elim (fun e => by omega) (h1 v), insert_up' h2⟩

theorem upto_length : ∀ (n : ℕ) (i : ℤ), (O3.upto n i).val.length = n
  | 0, _ => rfl
  | n + 1, i => by simp only [O3.upto, val_bind, val_pure, List.length_cons, upto_length n]

/-- So an increasing list of numbers of at most `B` is short. -/
theorem up_length {B : ℤ} {l : List ℤ} (h : l.Pairwise (· < ·)) (hB : ∀ v ∈ l, |v| ≤ B) (h0 : 0 ≤ B) : (l.length : ℤ) ≤ 2 * B + 1 := by
  have nd : l.Nodup := h.imp fun h => h.ne
  have sub : l.toFinset ⊆ Finset.Icc (-B) B := fun v hv => Finset.mem_Icc.2 (abs_le.1 (hB v (List.mem_toFinset.1 hv)))
  have := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup nd, Int.card_Icc] at this
  omega

/-! ### One layer -/

section Part

variable {n T : ℕ} {l r : ℤ} {d d' : ℤ → Run ℤ}

theorem LayerTidy.build (w : Win) (pts : List Point) {vals : List ℤ} {ps : List Point} (hv : vals.length ≤ n) (hp : ps.length ≤ n) : LayerTidy n ((longAt T n l r).build d w pts vals ps).val := by
  have up : (O3.upto ps.toArray.size 0).val.length ≤ n := by rw [upto_length, List.size_toArray]; exact hp
  exact ⟨by change ps.toArray.size ≤ n; rwa [List.size_toArray], up, by change (O3.upto ps.toArray.size 0).val.toArray.size ≤ n; rwa [List.size_toArray],
    by change vals.toArray.size ≤ n; rwa [List.size_toArray], List.Pairwise.nil, rfl⟩

theorem LayerTidy.shift {s : Layer LegT RowTree} (h : LayerTidy n s) (I : Jump) : LayerTidy n ((longAt T n l r).shift d d' I s).val := by
  change LayerTidy n (O3.shift _ _ d d' I s).val
  simp only [O3.shift, val_bind, val_ite]
  split_ifs <;> first
    | exact h
    | exact ⟨h.piv, h.nums, h.numA, h.base, h.news, h.newA⟩

theorem LayerTidy.admit {s : Layer LegT RowTree} (h : LayerTidy n s) (y : ℤ) : LayerTidy n ((longAt T n l r).admit d y s).val :=
  ⟨h.piv, h.nums, h.numA, h.base, insert_up h.news, rfl⟩

theorem LayerTidy.event {s : Layer LegT RowTree} (h : LayerTidy n s) (z : Point) (add : Bool) : let e := ((longAt T n l r).event d z add s).val
    LayerTidy n e.1 ∧ LayerTidy n e.2.1 :=
  ⟨⟨h.piv, h.nums, h.numA, h.base, h.news, h.newA⟩, h.piv, h.nums, h.numA, h.base, h.news, h.newA⟩

/-! ### One short part -/

theorem PartTidy.build (w : Win) (pts ps : List Point) {vals : List ℤ} (hv : vals.length ≤ n) : PartTidy n ((shortAt n l r).build d w pts vals ps).val :=
  ⟨hv, by change vals.toArray.size ≤ n; rwa [List.size_toArray], List.Pairwise.nil, rfl⟩

theorem PartTidy.shift {s : ShortPart ShortT RowTree} (h : PartTidy n s) (I : Jump) : PartTidy n ((shortAt n l r).shift d d' I s).val :=
  ⟨h.vals, h.base, h.news, h.newA⟩

theorem PartTidy.admit {s : ShortPart ShortT RowTree} (h : PartTidy n s) (y : ℤ) : PartTidy n ((shortAt n l r).admit d y s).val :=
  ⟨h.vals, h.base, insert_up' h.news, rfl⟩

theorem PartTidy.event {s : ShortPart ShortT RowTree} (h : PartTidy n s) (z : Point) (add : Bool) : let e := ((shortAt n l r).event d z add s).val
    PartTidy n e.1 ∧ PartTidy n e.2.1 := ⟨⟨h.vals, h.base, h.news, h.newA⟩, h.vals, h.base, h.news, h.newA⟩

end Part

/-! ### The table -/

section Table

variable {π τ : Type} {M : ℕ}

theorem get_sub {α : Type} : ∀ (t : O5.Tr α) (i : ℕ) (x : α), (O5.get t i).val = some x → x ∈ t.toList
  | .nil, _, _, h => nomatch h
  | .leaf x, i, y, h => by
    simp only [O5.get, val_bind, val_ite, val_pure] at h
    split_ifs at h
    exact List.mem_singleton.2 (Option.some.inj h).symm
  | .node s l r, i, x, h => by
    simp only [O5.get, val_bind, val_ite] at h
    split_ifs at h
    · exact List.mem_append_left _ (get_sub l _ x h)
    · exact List.mem_append_right _ (get_sub r _ x h)

theorem pick_sub (j : ℤ) (t : O5.Tr (DynLIS.CubeOuter.Room π τ)) : ∀ (f i : ℕ) (acc : List (DynLIS.CubeOuter.Room π τ)), ∀ ρ ∈ (O5.pick j t f i acc).val, ρ ∈ t.toList ∨ ρ ∈ acc
  | 0, _, _ => fun _ h => .inr h
  | f + 1, i, acc => fun ρ h => by
    simp only [O5.pick, val_bind] at h
    cases e : (O5.get t i).val with
    | none => rw [e] at h; exact pick_sub j t f (i + 1) acc ρ h
    | some ρ' =>
      simp only [e, val_ite, val_pure] at h
      split_ifs at h
      · rcases List.mem_cons.1 h with rfl | h
        · exact .inl (get_sub t i _ e)
        · exact pick_sub j t f (i + 1) acc ρ h
      · exact pick_sub j t f (i + 1) acc ρ h

theorem near_sub (j : ℤ) : ∀ s : O5.Table π τ, ∀ ρ ∈ (O5.near s j).val, ∃ S ∈ s, ρ ∈ O5.rooms S
  | [], _, h => absurd h List.not_mem_nil
  | R :: s, ρ, h => by
    simp only [O5.near, val_bind] at h
    rcases pick_sub j R.tree _ _ _ ρ h with h | h
    · exact ⟨R, List.mem_cons_self, h⟩
    · obtain ⟨S, h1, h2⟩ := near_sub j s ρ h
      exact ⟨S, List.mem_cons_of_mem _ h1, h2⟩

theorem set_sub {α : Type} (y : α) : ∀ (t : O5.Tr α) (i : ℕ), ∀ x ∈ (O5.set t i y).val.toList, x = y ∨ x ∈ t.toList
  | .nil, _, _, h => absurd h List.not_mem_nil
  | .leaf x₀, i, x, h => by
    simp only [O5.set, val_bind, val_ite, val_pure] at h
    split_ifs at h
    · exact .inl (List.mem_singleton.1 h)
    · exact .inr h
  | .node s l r, i, x, h => by
    simp only [O5.set, val_bind, val_ite, val_pure] at h
    split_ifs at h
    · rcases List.mem_append.1 h with h | h
      · exact (set_sub y l _ x h).imp_right (List.mem_append_left _)
      · exact .inr (List.mem_append_right _ h)
    · rcases List.mem_append.1 h with h | h
      · exact .inr (List.mem_append_left _ h)
      · exact (set_sub y r _ x h).imp_right (List.mem_append_right _)

theorem put_sub (ρ : DynLIS.CubeOuter.Room π τ) : ∀ s : O5.Table π τ, ∀ S ∈ (O5.put s ρ).val, ∀ ρ' ∈ O5.rooms S, ρ' = ρ ∨ ∃ S' ∈ s, ρ' ∈ O5.rooms S'
  | [], _, h, _, _ => absurd h List.not_mem_nil
  | R :: s, S, h, ρ', h' => by
    simp only [O5.put, val_bind, val_ite] at h
    split_ifs at h
    · rcases List.mem_cons.1 h with rfl | h
      · exact (set_sub ρ R.tree _ ρ' h').imp_right fun h => ⟨R, List.mem_cons_self, h⟩
      · exact .inr ⟨S, List.mem_cons_of_mem _ h, h'⟩
    · rcases List.mem_cons.1 h with rfl | h
      · exact .inr ⟨S, List.mem_cons_self, h'⟩
      · exact (put_sub ρ s S h ρ' h').imp_right fun ⟨S', h1, h2⟩ => ⟨S', List.mem_cons_of_mem _ h1, h2⟩

theorem rooms_rows : ∀ (f k : ℕ) (rs : List (DynLIS.CubeOuter.Room π τ)), ∀ S ∈ (O5.rows f k rs).val, ∀ ρ ∈ O5.rooms S, ρ ∈ rs
  | 0, _, _, _, h, _, _ => absurd h List.not_mem_nil
  | f + 1, k, [], _, h, _, _ => absurd h List.not_mem_nil
  | f + 1, k, ρ₀ :: rs, S, h, ρ, h' => by
    simp only [O5.rows, val_bind, val_pure, val_filterL] at h
    rcases List.mem_cons.1 h with rfl | h
    · simp only [O5.mkRow, val_bind, val_pure, val_lenL, val_ofPair, O5.rooms] at h'
      rw [(O5.grow_spec _ _ (msort_length _ _ _).ge).2.1] at h'
      exact (List.mem_filter.1 ((msort_perm _ _ _).mem_iff.1 (List.mem_of_mem_take h'))).1
    · exact (List.mem_filter.1 (rooms_rows f (k + 1) _ S h ρ h')).1

end Table

end RangeLIS.Machine.CubeSafe
