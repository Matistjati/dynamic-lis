module

public import RangeLIS.CubeOuter.CalmTree
public import RangeLIS.ProductIndex

/-!
# One row of the table of rooms

`RowOk` is the invariant of a row: its rooms are sorted by the lower ends of their windows, and no window occurs twice. `Roof` is what is used of
the windows of one scale: they are determined by their lower ends, the upper ends are in the same order, and at most three meet a column.

* `seek_iff`: the number that the binary search returns, for a test that stays true.
* `pick_val`: the rooms at the column `j`. The windows from the first one that reaches `j` to the last one that contains `j` all contain it.
* `mkRow_spec`: a list of rooms of one scale becomes a row.
* `turn_spec`: a room is replaced by one with the same window.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter.O5

open RangeLIS RangeLIS.Steps CubeBlock

variable {π τ : Type} {w w' w'' : Win} {j : ℤ}

/-! ### Tests -/

theorem startLe_refl (w : Win) : startLe w w = true := by
  unfold startLe; split <;> simp_all

theorem startLe_trans (h : startLe w w' = true) (h' : startLe w' w'' = true) : startLe w w'' = true := by
  unfold startLe at *
  split at h <;> split at h' <;> split <;> simp_all
  omega

theorem startLe_total (w w' : Win) : startLe w w' = true ∨ startLe w' w = true := by
  unfold startLe
  cases w.a <;> cases w'.a <;> simp
  omega

theorem reaches_iff : reaches w j = true ↔ ∀ b ∈ w.b, j ≤ b := by
  unfold reaches; split <;> simp_all

theorem meets_iff : meets w j = true ↔ w.Covers j j := by
  unfold meets Win.Covers
  rw [← reaches_iff]
  split <;> simp_all

theorem meets_reaches (h : meets w j = true) : reaches w j = true := reaches_iff.2 (meets_iff.1 h).2

theorem meets_of (h : startLe w w' = true) (h' : meets w' j = true) (h'' : reaches w j = true) : meets w j = true := by
  rw [meets_iff] at h' ⊢
  refine ⟨fun a ha => ?_, reaches_iff.1 h''⟩
  unfold startLe at h
  rw [Option.mem_def] at ha
  rw [ha] at h
  cases e : w'.a with
  | none => rw [e] at h; simp at h
  | some a' =>
    rw [e] at h
    have := h'.1 a' e
    simp at h
    omega

/-! ### A row -/

def rooms (R : Row π τ) : List (Room π τ) := R.tree.toList

structure RowOk (R : Row π τ) : Prop where
  ok : R.tree.Ok
  size : (rooms R).length = R.size
  depth : R.tree.depth ≤ lg R.size + 1
  scale : ∀ ρ ∈ rooms R, ρ.win.k = R.k
  sorted : ((rooms R).map Room.win).Pairwise fun w w' => startLe w w' = true ∧ w ≠ w'

/-- What is used of the windows of one scale. -/
structure Roof (L : List Win) : Prop where
  anti : ∀ w ∈ L, ∀ w' ∈ L, startLe w w' = true → startLe w' w = true → w = w'
  ends : ∀ w ∈ L, ∀ w' ∈ L, startLe w w' = true → ∀ j, reaches w j = true → reaches w' j = true
  few : ∀ j, (L.filter fun w => meets w j).length ≤ 3

variable {R : Row π τ}

theorem RowOk.nodup (h : RowOk R) : ((rooms R).map Room.win).Nodup := h.sorted.imp And.right

theorem RowOk.lt (h : RowOk R) {x y : ℕ} {ρ ρ' : Room π τ} (xy : x < y) (hx : (rooms R)[x]? = some ρ) (hy : (rooms R)[y]? = some ρ') :
    startLe ρ.win ρ'.win = true ∧ ρ.win ≠ ρ'.win := by
  obtain ⟨hx1, rfl⟩ := List.getElem?_eq_some_iff.1 hx
  obtain ⟨hy1, rfl⟩ := List.getElem?_eq_some_iff.1 hy
  have := List.pairwise_iff_getElem.1 h.sorted x y (by simpa using hx1) (by simpa using hy1) xy
  simpa using this

theorem RowOk.le (h : RowOk R) {x y : ℕ} {ρ ρ' : Room π τ} (xy : x ≤ y) (hx : (rooms R)[x]? = some ρ) (hy : (rooms R)[y]? = some ρ') :
    startLe ρ.win ρ'.win = true := by
  rcases xy.lt_or_eq with g | rfl
  · exact (h.lt g hx hy).1
  · rw [hx] at hy; obtain rfl := Option.some.inj hy; exact startLe_refl _

theorem mem_win {x : ℕ} {ρ : Room π τ} (hx : (rooms R)[x]? = some ρ) : ρ.win ∈ (rooms R).map Room.win :=
  List.mem_map_of_mem (List.mem_of_getElem? hx)

/-- The room with number `x` passes the test iff `x` is at or after the result. -/
theorem seek_iff (h : RowOk R) {p : Room π τ → Steps Bool} (hp : ∀ (x y : ℕ) ρ ρ', x ≤ y → (rooms R)[x]? = some ρ → (rooms R)[y]? = some ρ' →
    (p ρ).val = true → (p ρ').val = true) {x : ℕ} {ρ : Room π τ} (hx : (rooms R)[x]? = some ρ) : (p ρ).val = true ↔ (seek p R).val ≤ x := by
  have ev : ∀ i : ℤ, (testAt p R i).val = match (rooms R)[i.toNat]? with | none => true | some ρ => (p ρ).val := by
    intro i
    rw [testAt, val_bind, get_val _ _ h.ok]
    change _ = match R.tree.toList[i.toNat]? with | none => true | some ρ => (p ρ).val
    cases R.tree.toList[i.toNat]? <;> rfl
  have hx1 := (List.getElem?_eq_some_iff.1 hx).1
  rw [h.size] at hx1
  have key := K3.first_iff (p := testAt p R) (lo := 0) (hi := (R.size : ℤ) - 1) (i := x) (fun i i' h0 h1 h2 h3 => by
      rw [ev] at h3 ⊢
      cases e : (rooms R)[i'.toNat]? with
      | none => rfl
      | some ρ' =>
        have : i.toNat < (rooms R).length := by have := h.size; omega
        rw [List.getElem?_eq_getElem this] at h3
        exact hp i.toNat i'.toNat _ ρ' (by omega) (List.getElem?_eq_getElem this) e h3) (by omega) (by omega)
  rw [ev, Int.toNat_natCast, hx] at key
  rw [key]
  simp only [seek, val_bind, val_pure]
  omega

theorem seek_cost (h : RowOk R) {p : Room π τ → Steps Bool} {c N : ℕ} (hp : ∀ ρ, (p ρ).cost ≤ c) (hN : R.size ≤ N) :
    (seek p R).cost ≤ lg N * (lg N + c + 2) + 1 := by
  simp only [seek, cost_bind, cost_pure, add_zero]
  refine (K3.first_cost_le (N := N) (κ := lg N + c + 1) (by omega) fun i _ _ => ?_).trans (le_of_eq (by ring))
  have h1 := get_cost R.tree i.toNat
  have h2 := h.depth
  have h3 := K3.lg_mono hN
  rw [testAt, cost_bind]
  cases (get R.tree i.toNat).val with
  | none => simp only [cost_pure]; omega
  | some ρ => have := hp ρ; dsimp only; omega

/-! ### The rooms at a column -/

theorem pick_raw (j : ℤ) (t : Tr (Room π τ)) (ht : t.Ok) (acc : List (Room π τ)) : ∀ f i,
    (pick j t f i acc).val = ((t.toList.drop i).take f).filter (fun ρ => meets ρ.win j) ++ acc := by
  intro f
  induction f with
  | zero => intro i; simp [pick]
  | succ f ih =>
    intro i
    simp only [pick, val_bind, get_val t i ht, ih]
    rcases lt_or_ge i t.toList.length with h | h
    · rw [List.getElem?_eq_getElem h, List.drop_eq_getElem_cons h, List.take_succ_cons, List.filter_cons]
      simp only [val_ite, val_pure]
      split_ifs <;> rfl
    · rw [List.getElem?_eq_none h, List.drop_eq_nil_of_le h, List.drop_eq_nil_of_le (h.trans (Nat.le_succ _))]
      simp

theorem pick_cost (j : ℤ) (t : Tr (Room π τ)) (acc : List (Room π τ)) : ∀ f i, (pick j t f i acc).cost ≤ f * (t.depth + 1) + 1 := by
  intro f
  induction f with
  | zero => intro i; simp [pick]
  | succ f ih =>
    intro i
    have h1 := get_cost t i
    have h2 := ih (i + 1)
    have h3 : (f + 1) * (t.depth + 1) = f * (t.depth + 1) + (t.depth + 1) := by ring
    simp only [pick, cost_bind, cost_tick]
    cases (get t i).val with
    | none => simp only [cost_pure]; omega
    | some ρ => simp only [cost_ite, cost_pure, ite_self]; omega

/-- **The rooms at a column**: three numbers are enough. -/
theorem pick_val (h : RowOk R) (hr : Roof ((rooms R).map Room.win)) (j : ℤ) (acc : List (Room π τ)) :
    (pick j R.tree 3 (seek (fun ρ => return reaches ρ.win j) R).val acc).val = (rooms R).filter (fun ρ => meets ρ.win j) ++ acc := by
  rw [pick_raw j _ h.ok]
  change ((rooms R).drop _ |>.take 3).filter _ ++ acc = _
  congr 1
  have hs : ∀ {x ρ}, (rooms R)[x]? = some ρ → (reaches ρ.win j = true ↔ (seek (fun ρ => return reaches ρ.win j) R).val ≤ x) := fun hx =>
    seek_iff h (p := fun ρ => return reaches ρ.win j) (fun x y ρ ρ' xy hx hy => hr.ends _ (mem_win hx) _ (mem_win hy) (h.le xy hx hy) j) hx
  generalize (seek (fun ρ => return reaches ρ.win j) R).val = i at hs
  have cut : rooms R = (rooms R).take i ++ (((rooms R).drop i).take 3 ++ (rooms R).drop (i + 3)) := by
    rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]
  conv_rhs => rw [cut, List.filter_append, List.filter_append]
  have low : ((rooms R).take i).filter (fun ρ => meets ρ.win j) = [] := by
    rw [List.filter_eq_nil_iff]
    intro ρ hρ hm
    obtain ⟨x, hx⟩ := List.getElem?_of_mem hρ
    rw [List.getElem?_take] at hx
    split_ifs at hx with hi
    exact absurd ((hs hx).1 (meets_reaches hm)) (by omega)
  have high : ((rooms R).drop (i + 3)).filter (fun ρ => meets ρ.win j) = [] := by
    rw [List.filter_eq_nil_iff]
    intro ρ hρ hm
    obtain ⟨x, hx⟩ := List.getElem?_of_mem hρ
    rw [List.getElem?_drop] at hx
    have len := (List.getElem?_eq_some_iff.1 hx).1
    have all : (((rooms R).drop i).take 4).filter (fun ρ => meets ρ.win j) = ((rooms R).drop i).take 4 := by
      rw [List.filter_eq_self]
      intro ρ' h'
      obtain ⟨y, hy⟩ := List.getElem?_of_mem h'
      rw [List.getElem?_take] at hy
      split_ifs at hy with hi
      rw [List.getElem?_drop] at hy
      exact meets_of (h.le (by omega) hy hx) hm ((hs hy).2 (by omega))
    have sub : ((((rooms R).drop i).take 4).filter fun ρ => meets ρ.win j).Sublist ((rooms R).filter fun ρ => meets ρ.win j) :=
      ((List.take_sublist _ _).trans (List.drop_sublist _ _)).filter _
    have few := hr.few j
    rw [List.filter_map, List.length_map] at few
    have := sub.length_le
    rw [all, List.length_take, List.length_drop] at this
    have few' : ((rooms R).filter fun ρ => meets ρ.win j).length ≤ 3 := few
    omega
  rw [low, high, List.nil_append, List.append_nil]

/-! ### Making a row -/

theorem mkRow_spec {k : ℕ} {rs : List (Room π τ)} (hk : ∀ ρ ∈ rs, ρ.win.k = k) (hn : (rs.map Room.win).Nodup) :
    RowOk (mkRow k rs).val ∧ (mkRow k rs).val.k = k ∧ (rooms (mkRow k rs).val).Perm rs := by
  have perm := msort_perm (roomLe (π := π) (τ := τ)) rs.length rs
  have srt := KP.msort_pairwise (roomLe (π := π) (τ := τ)) (fun _ _ _ => startLe_trans)
    (fun a b => by simpa [roomLe] using startLe_total a.win b.win) rs.length rs le_rfl
  have len := perm.length_eq
  obtain ⟨-, h2, h3, h4, -, -⟩ := grow_spec rs.length (msort roomLe rs.length rs).1 len.ge
  rw [List.take_of_length_le len.le] at h2
  have e : rooms (mkRow k rs).val = (msort roomLe rs.length rs).1 := h2
  have ek : (mkRow k rs).val.k = k := rfl
  refine ⟨⟨h3, ?_, ?_, ?_, ?_⟩, ek, e ▸ perm⟩
  · rw [e, len]; rfl
  · change _ ≤ lg rs.length + 1
    exact h4 _ (by have := K3.lt_two_pow_lg rs.length; omega)
  · intro ρ hρ
    rw [e] at hρ
    exact hk ρ (perm.mem_iff.1 hρ)
  · rw [e, List.pairwise_map]
    have nd := (perm.map Room.win).nodup_iff.2 hn
    rw [List.Nodup, List.pairwise_map] at nd
    exact srt.and nd

theorem mkRow_cost (k : ℕ) (rs : List (Room π τ)) {N : ℕ} (hN : rs.length ≤ N) : (mkRow k rs).cost ≤ 4 * N * lg N + 3 * N + 3 := by
  have h1 := msort_cost (roomLe (π := π) (τ := τ)) rs.length (lg N) rs (by have := K3.lt_two_pow_lg N; omega)
  have h2 := (grow_spec rs.length (msort roomLe rs.length rs).1 (msort_perm _ _ _).length_eq.ge).2.2.2.2.2
  have h3 : 4 * rs.length * lg N ≤ 4 * N * lg N := by gcongr
  simp only [mkRow, cost_bind, cost_lenL, val_lenL, cost_ofPair, val_ofPair, cost_pure]
  omega

/-! ### Replacing a room -/

/-- What `put` does to a list. -/
def turn (ρ' ρ : Room π τ) : Room π τ := if ρ.win = ρ'.win then ρ' else ρ

theorem turn_win (ρ' ρ : Room π τ) : (turn ρ' ρ).win = ρ.win := by unfold turn; split_ifs with h <;> [exact h.symm; rfl]

theorem turn_spec (h : RowOk R) (hr : Roof ((rooms R).map Room.win)) {ρ' : Room π τ} (hm : ρ'.win ∈ (rooms R).map Room.win) :
    let t := (set R.tree (seek (fun ρ => return startLe ρ'.win ρ.win) R).val ρ').val
    RowOk ⟨R.k, R.size, t⟩ ∧ t.toList = (rooms R).map (turn ρ') := by
  obtain ⟨ρ₀, m₀, e₀⟩ := List.mem_map.1 hm
  obtain ⟨x, hx⟩ := List.getElem?_of_mem m₀
  have hs := fun {y ρ} (hy : (rooms R)[y]? = some ρ) =>
    seek_iff h (p := fun ρ => return startLe ρ'.win ρ.win) (fun x y ρ₁ ρ₂ xy hx hy (g : startLe _ _ = true) => startLe_trans g (h.le xy hx hy)) hy
  have hi : (seek (fun ρ => return startLe ρ'.win ρ.win) R).val = x := by
    have le := (hs hx).1 (by rw [← e₀]; exact startLe_refl _)
    rcases le.lt_or_eq with lt | e
    · exfalso
      have len : (seek (fun ρ => return startLe ρ'.win ρ.win) R).val < (rooms R).length := lt.trans (List.getElem?_eq_some_iff.1 hx).1
      obtain ⟨ρ₁, hy⟩ : ∃ ρ₁, (rooms R)[(seek (fun ρ => return startLe ρ'.win ρ.win) R).val]? = some ρ₁ := ⟨_, List.getElem?_eq_getElem len⟩
      have a : startLe ρ'.win ρ₁.win = true := (hs hy).2 le_rfl
      have b := h.lt lt hy hx
      rw [← e₀] at a
      exact b.2 (hr.anti _ (mem_win hy) _ (mem_win hx) b.1 a)
    · exact e
  rw [hi]
  obtain ⟨a1, a2, a3⟩ := set_list R.tree x ρ' h.ok
  have e : (rooms R).set x ρ' = (rooms R).map (turn ρ') := by
    apply List.ext_getElem?
    intro y
    rw [List.getElem?_set, List.getElem?_map]
    have hx1 := (List.getElem?_eq_some_iff.1 hx).1
    split_ifs with g
    · subst g
      rw [hx, Option.map_some, turn, ite_eq_left e₀]
    · cases hy : (rooms R)[y]? with
      | none => rfl
      | some ρ =>
        have ne : ρ.win ≠ ρ'.win := by
          rw [← e₀]
          rcases lt_or_gt_of_ne g with g | g
          · exact (h.lt g hx hy).2.symm
          · exact (h.lt g hy hx).2
        rw [Option.map_some, turn, ite_eq_right ne]
  have el : (set R.tree x ρ').val.toList = (rooms R).map (turn ρ') := a1.trans e
  have ew : ((rooms R).map (turn ρ')).map Room.win = (rooms R).map Room.win := by
    rw [List.map_map]; exact List.map_congr_left fun ρ _ => turn_win ρ' ρ
  refine ⟨⟨a2, ?_, a3 ▸ h.depth, ?_, ?_⟩, el⟩
  · change (set R.tree x ρ').val.toList.length = _
    rw [el, List.length_map]; exact h.size
  · intro ρ hρ
    change ρ ∈ (set R.tree x ρ').val.toList at hρ
    rw [el] at hρ
    obtain ⟨ρ₁, h₁, rfl⟩ := List.mem_map.1 hρ
    rw [turn_win]; exact h.scale ρ₁ h₁
  · change ((set R.tree x ρ').val.toList.map Room.win).Pairwise _
    rw [el, ew]; exact h.sorted

end DynLIS.CubeOuter.O5
