module

public import RangeLIS.CubeOuter.SizeRoom

/-!
# The numbers in a block (`Calm*.lean` and `Event*.lean`): build, a change of the profile that enters, a change of a point

`Fine X k s`: the block `s` is a table of rooms for the windows of the points `Y` at its build, and every room is `RoomFine X k`: its outer numbers are
at most `B`, and each index is `Made` with at most `k` changes. This holds after every operation (`build_fine`, `external_fine`, `event_fine`), for
**every** reader of the profile, every search in the keys and every tape. Only a change of a point raises `k`, by one: **this is the clock of the
indices**. The table itself has the numbers of scales, the numbers of rooms of a scale and of the left half of a tree: `Fine.block`.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter.Words

open WaveLIS DirectLIS CubeBlock RangeLIS RangeLIS.Steps

/-! ### The table: the numbers of the scales -/

section Table

variable {π τ : Type} {M : ℕ}

/-- `tabInv`, and no scale has a number above `M`. -/
def tabOk (M : ℕ) (s : O5.Table π τ) (rs : List (Room π τ)) : Prop := tabInv M s rs ∧ ∀ R ∈ s, R.k ≤ M

theorem put_keys (ρ : Room π τ) : ∀ s : O5.Table π τ, (O5.put s ρ).val.map O5.Row.k = s.map O5.Row.k
  | [] => rfl
  | R :: s => by
    simp only [O5.put, val_bind, val_ite]
    split_ifs
    · rfl
    · simp only [val_pure, List.map_cons, put_keys ρ s]

theorem rows_keys : ∀ (f k : ℕ) (rs : List (Room π τ)), ∀ R ∈ (O5.rows f k rs).val, R.k < k + f
  | 0, _, _ => fun _ h => absurd h List.not_mem_nil
  | f + 1, k, [] => fun _ h => absurd h List.not_mem_nil
  | f + 1, k, ρ :: rs => fun R h => by
    simp only [O5.rows, val_bind, val_pure] at h
    rcases List.mem_cons.1 h with rfl | h
    · change k < _; omega
    · have := rows_keys f (k + 1) _ R h; omega

/-- The table with this invariant. -/
def tableOk : {P : Price // ∀ (π τ : Type) (T M : ℕ) (l r : ℤ), TableGood (tableOps M π τ) (tabOk M) P T M l r} := by
  obtain ⟨P, h⟩ := tableGood hitStmt loadStmt
  refine ⟨P, fun π τ T M l r Y rs hY hT hTM lr hM hn hw => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := h π τ T M l r Y rs hY hT hTM lr hM hn hw
  refine ⟨⟨⟨h1, fun R hR => ?_⟩, h2⟩, fun s hs => ⟨(h3 s hs.1).1, fun ρ' m => ?_⟩⟩
  · have := rows_keys (M + 1) 0 rs R hR; omega
  · obtain ⟨p1, p2⟩ := (h3 s hs.1).2 ρ' m
    refine ⟨⟨p1, fun R hR => ?_⟩, p2⟩
    have : R.k ∈ (O5.put s ρ').val.map O5.Row.k := List.mem_map_of_mem hR
    rw [put_keys] at this
    obtain ⟨R', h', e⟩ := List.mem_map.1 this
    exact e ▸ hs.2 R' h'

/-- A tree that is searched by number: the numbers are at most the number of its leaves. -/
theorem tr_of {α : Type} {g : α → Prop} {B : ℤ} : ∀ {t : O5.Tr α}, t.Ok → (∀ x ∈ t.toList, g x) → (t.toList.length : ℤ) ≤ B → tr B g t
  | .nil, _, _, _ => trivial
  | .leaf x, _, h, _ => h x (List.mem_singleton.2 rfl)
  | .node s l r, ⟨e, hl, hr⟩, h, hB => by
    have len : (O5.Tr.node s l r).toList.length = l.toList.length + r.toList.length := List.length_append
    refine ⟨by omega, tr_of hl (fun x hx => h x (List.mem_append_left _ hx)) (by omega), tr_of hr (fun x hx => h x (List.mem_append_right _ hx)) (by omega)⟩

end Table

/-! ### The block -/

variable {σ τ : Type} {OL : LegOps σ} {OS : ShortOps τ} {T M R n b c : ℕ} {l r B : ℤ} {X Y : Grid} {k : ℕ}

/-- A table of rooms for the windows of `Y`, with the condition `Q` for each. -/
def Tiled (T M : ℕ) (l r : ℤ) (Y : Grid) {π τ : Type} (Q : Room π τ → Prop) (s : O5.Table π τ) : Prop :=
  ∃ rs, tabOk M s rs ∧ (rs.map Room.win).Nodup ∧ (rs.map Room.win).toFinset = winsOf T M Y l r ∧ ∀ ρ ∈ rs, Q ρ

section
variable (OL : LegOps σ) (OS : ShortOps τ) (T M n b : ℕ) (l r B : ℤ)

/-- **A block**, at most `k` changes of a point after its build. -/
def Fine (X : Grid) (k : ℕ) (s : O5.Table (Layer σ RowTree) (ShortPart τ RowTree)) : Prop :=
  ∃ Y, Sorted Y ∧ Tiled T M l r Y (RoomFine OL OS T M n b l r B X k) s

end

section Tiles
variable {π τ : Type} {Q : Room π τ → Prop} {s : O5.Table π τ}

theorem Tiled.near (S : Site T M n b l r B) (hY : Sorted Y) (h : Tiled T M l r Y Q s) (j : ℤ) :
    ∀ ρ ∈ ((tableOps M π τ).near s j).val, Q ρ ∧ ρ.win ∈ winsOf T M Y l r := fun ρ hρ => by
  obtain ⟨rs, t, nd, ws, q⟩ := h
  have := ((((tableOk.2 π τ T M l r Y rs hY S.one S.le S.lr S.width nd ws).2 s t).1 j).2.1 ρ).1 hρ
  exact ⟨q ρ this.1, ws ▸ List.mem_toFinset.2 (List.mem_map_of_mem this.1)⟩

theorem Tiled.put (S : Site T M n b l r B) (hY : Sorted Y) (h : Tiled T M l r Y Q s) {ρ : Room π τ} (hq : Q ρ) (hw : ρ.win ∈ winsOf T M Y l r) :
    Tiled T M l r Y Q ((tableOps M π τ).put s ρ).val := by
  obtain ⟨rs, t, nd, ws, q⟩ := h
  have wins : (rs.map fun x => if x.win = ρ.win then ρ else x).map Room.win = rs.map Room.win := by
    rw [List.map_map]
    refine List.map_congr_left fun x _ => ?_
    simp only [Function.comp]
    split_ifs with h
    · exact h.symm
    · rfl
  refine ⟨_, (((tableOk.2 π τ T M l r Y rs hY S.one S.le S.lr S.width nd ws).2 s t).2 ρ (List.mem_toFinset.1 (ws ▸ hw))).1, wins ▸ nd, wins ▸ ws,
    fun x hx => ?_⟩
  obtain ⟨x₀, h₀, rfl⟩ := List.mem_map.1 hx
  split_ifs
  · exact hq
  · exact q x₀ h₀

end Tiles

variable {s : O5.Table (Layer σ RowTree) (ShortPart τ RowTree)}

/-- The number of the rooms of one scale. -/
theorem scale_count (S : Site T M n b l r B) (hY : Sorted Y) (k : ℕ) : ((winsOf T M Y l r).filter fun w => w.k = k).card ≤ 5 * M := by
  refine le_trans ?_ (O5.mass_scale loadStmt hY S.one S.lr S.width k)
  rw [Finset.card_eq_sum_ones]
  refine Finset.sum_le_sum fun w _ => ?_
  have : 0 < T * 2 ^ w.k := Nat.mul_pos S.one (by positivity)
  omega

/-- **The numbers of a block.** `fl`, `fs` are conditions for the insides of its indices. -/
theorem Fine.scale (S : Site T M n b l r B) {fl : σ → Prop} {fs : τ → Prop} (h : Fine OL OS T M n b l r B X k s)
    (hl : ∀ w ps Z j i, j ≤ k → MadeLegs OL T n l r w ps Z j i → fl i) (hs : ∀ w Z j i, j ≤ k → MadeShort OS T n l r w Z j i → fs i) :
    ∀ R ∈ s, scale B fl fs R := by
  obtain ⟨Y, hY, rs, ⟨⟨_, _, t3, t4⟩, keys⟩, nd, ws, q⟩ := h
  intro R hR
  have ok := t3 R hR
  have sub : ∀ ρ ∈ O5.rooms R, ρ ∈ rs := fun ρ hρ => (t4 ρ).2 ⟨R, hR, hρ⟩
  have size : R.size ≤ 5 * M := by
    refine le_trans ?_ (scale_count S hY R.k)
    rw [← ok.size, ← List.length_map (f := Room.win), ← List.toFinset_card_of_nodup ok.nodup]
    refine Finset.card_le_card fun w hw => ?_
    obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hw)
    exact Finset.mem_filter.2 ⟨ws ▸ List.mem_toFinset.2 (List.mem_map_of_mem (sub ρ hρ)), ok.scale ρ hρ⟩
  have := S.many
  have := keys R hR
  refine ⟨by omega, by omega, tr_of ok.ok (fun ρ hρ => ?_) (by rw [show R.tree.toList.length = R.size from ok.size]; omega)⟩
  have g := q ρ (sub ρ hρ)
  refine ⟨(win_mono S g.win).2, fun i hi => ?_, fun i hi => ?_⟩
  · obtain ⟨a, j, j1, j2⟩ := g.short i hi
    exact shortPart_iff.2 ⟨hs _ _ _ _ j1 j2, a⟩
  · obtain ⟨a, ps, _, j, j1, j2⟩ := g.layers i hi
    exact layer_iff.2 ⟨hl _ _ _ _ _ j1 j2, a⟩

theorem Fine.mono (h : Fine OL OS T M n b l r B X k s) {k' : ℕ} (hk : k ≤ k') : Fine OL OS T M n b l r B X k' s :=
  let ⟨Y, hY, rs, a, b', c', d⟩ := h; ⟨Y, hY, rs, a, b', c', fun ρ hρ => (d ρ hρ).mono hk⟩

/-! ### Build, and a change of the profile that enters -/

section Calm

variable {K : Kit (O5.Table (Layer σ RowTree) (ShortPart τ RowTree)) (Layer σ RowTree) (ShortPart τ RowTree) M R} (hC : K.cut = cutter)
  (hL : K.long = layerOps OL treeOps) (hS : K.short = shortPartOps OS treeOps) (hT : K.table = tableOps M _ _) (S : Site T M n b l r B)

include hC hL hS hT S in
/-- **A block is built**: no change yet. -/
theorem build_fine (ω : Tape (Shared.Scale M) R) (d : ℤ → Steps ℤ) (hY : Sorted Y) (hv : Vals b l r Y) :
    Fine OL OS T M n b l r B Y 0 (O5.build K T c ω d (Y.filter fun z => decide (l < z.1 ∧ z.1 ≤ r))).val := by
  obtain ⟨c1, c2, _⟩ := cut_strip (c := c) S ω hY
  have room := fun x hx => mkRoom_fine (c := c) S hL hS ω hY hv d (x := x) hx
  simp only [O5.build, val_bind, val_traverseL, hC, hT]
  generalize hxs : (cutter T c ω (Y.filter fun z => decide (l < z.1 ∧ z.1 ≤ r))).val = xs at *
  have ew : (xs.map fun x => (O5.mkRoom K d x).val).map Room.win = xs.map WinData.win := by
    rw [List.map_map]; exact List.map_congr_left fun x hx => (room x hx).1
  refine ⟨Y, hY, _, ((tableOk.2 _ _ T M l r Y _ hY S.one S.le S.lr S.width (ew ▸ c1) (ew ▸ c2)).1).1, ew ▸ c1, ew ▸ c2, fun ρ hρ => ?_⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hρ
  exact (room x hx).2

include hL hS hT S in
theorem shiftRooms_fine (hY : Sorted Y) (d d' : ℤ → Steps ℤ) (I : Jump) (skip : Option ℤ) :
    ∀ (xs : List (Room (Layer σ RowTree) (ShortPart τ RowTree))) (s : _), (∀ ρ ∈ xs, RoomFine OL OS T M n b l r B X k ρ ∧ ρ.win ∈ winsOf T M Y l r) →
      Tiled T M l r Y (RoomFine OL OS T M n b l r B X k) s → Tiled T M l r Y (RoomFine OL OS T M n b l r B X k) (O5.shiftRooms K d d' I skip xs s).val
  | [], s, _, h => h
  | ρ :: xs, s, hx, h => by
    have rest := fun ρ' h' => hx ρ' (List.mem_cons_of_mem _ h')
    obtain ⟨g1, g2⟩ := hx ρ List.mem_cons_self
    obtain ⟨a1, a2⟩ := shiftRoom_fine (d := d) (d' := d') S hL hS I g1
    simp only [O5.shiftRooms, val_bind, val_ite]
    split_ifs
    · exact shiftRooms_fine hY d d' I skip xs s rest h
    · exact shiftRooms_fine hY d d' I skip xs _ rest (hT ▸ h.put S hY a2 (a1 ▸ g2))

include hL hS hT S in
theorem shift_fine (d d' : ℤ → Steps ℤ) (I : Jump) (h : Fine OL OS T M n b l r B X k s) : Fine OL OS T M n b l r B X k (O5.shift K s d d' I).val := by
  obtain ⟨Y, hY, h⟩ := h
  have near : ∀ {s}, Tiled T M l r Y (RoomFine OL OS T M n b l r B X k) s → ∀ j, ∀ ρ ∈ (K.table.near s j).val,
      RoomFine OL OS T M n b l r B X k ρ ∧ ρ.win ∈ winsOf T M Y l r := fun h j => by rw [hT]; exact h.near S hY j
  have h1 := shiftRooms_fine hL hS hT S hY d d' I none _ s (near h I.first) h
  refine ⟨Y, hY, ?_⟩
  simp only [O5.shift, val_bind]
  split
  · exact h1
  · exact shiftRooms_fine hL hS hT S hY d d' I _ _ _ (near h _) h1

include hL hS hT S in
/-- **A change of the profile that enters**, whatever the interval, the readers and the search are: no index is changed. -/
theorem external_fine (find : Finder) (d d' : ℤ → Steps ℤ) (I : Jump) (h : Fine OL OS T M n b l r B X k s) :
    Fine OL OS T M n b l r B X k (O5.external K s find d d' I).val.1 := by
  have := shift_fine hL hS hT S d d' I h
  simp only [O5.external, val_bind, val_ite]
  split_ifs
  · exact this
  · exact this
  · exact h

end Calm

end DynLIS.CubeOuter.Words
