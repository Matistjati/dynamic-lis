import RangeLIS.Machine.CubeSafeTidy

/-!
# The conditions of the outer layers: LENGTHS of the stored lists and arrays, 2: rooms, blocks, the chain

`held_clocked`: every block of the chain is `Held`, for every tape and after any assignments, with the clock of the changed points.
`Held` = `Words.Fine` (the size theorems) and `RoomTidy` for every room; the lengths need no order of the table: every room of the result is an old room or one that the operation made.
`held_new`: a new block is `Held`, for every set of points with small values; so the hypothesis `Held` of the theorems about the operations can be fulfilled, for all parameters with `Words.Site`.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.CubeSafe

open DynLIS DynLIS.CubeBlock DynLIS.CubeOuter WaveLIS DirectLIS RangeLIS.Steps
open DynLIS.CubeOuter.O7 (bd Blocks)
open Words (BlockT)

variable {T M R n b k N : ℕ} {l r B : ℤ} {X X' Y : Grid} {d d' : ℤ → Run ℤ} {s : BlockT}

abbrev RoomT := DynLIS.CubeOuter.Room (Layer LegT RowTree) (ShortPart ShortT RowTree)

/-- The parts of a block, as `quietAt` has them. -/
abbrev calmKit (M R T n : ℕ) (l r : ℤ) : DynLIS.CubeOuter.Kit BlockT (Layer LegT RowTree) (ShortPart ShortT RowTree) M R := ⟨cutter, longAt T n l r, O3.pivot, shortAt n l r, tableOps M _ _⟩

/-! ### One room -/

/-- What the cutter gives for a window is short, and so is the room that is made from it. -/
theorem room_new (S : Words.Site T M n b l r B) (ω : Tape (Shared.Scale M) R) (hY : Sorted Y) (d : ℤ → Run ℤ) : ∀ x ∈ (cutter T 1 ω (Y.filter fun z => decide (l < z.1 ∧ z.1 ≤ r))).val,
    x.pts.length ≤ n ∧ x.vals.length ≤ n ∧ x.layers.length = R ∧ (∀ ps ∈ x.layers, ps.length ≤ n) ∧
      RoomTidy R n (O5.mkRoom (⟨cutter, longAt T n l r, O3.pivot, shortAt n l r, tableOps M _ _⟩ : DynLIS.CubeOuter.Kit BlockT _ _ M R) d x).val := fun x hx => by
  obtain ⟨_, _, c, _⟩ := cutterGood_price M R T 1 ω (Y.filter fun z => decide (l < z.1 ∧ z.1 ≤ r)) l r S.one S.le (hY.filter _)
    (fun z hz => by simpa using (List.mem_filter.1 hz).2) (O5.strip_length hY S.width)
  obtain ⟨x1, x2, x3, x4, x5⟩ := c x hx
  have len : x.pts.length ≤ n := by
    rw [x1, O5.strip_pts]; exact (Words.pts_length S hY _).trans S.wide
  have vals : x.vals.length ≤ n := by
    have lm : (x.pts.map Prod.snd).length ≤ n := by rw [List.length_map]; exact len
    refine le_trans ?_ lm
    have nd : x.vals.Nodup := x2.imp fun h => h.ne
    exact (nd.subperm fun v hv => (x3 v).1 hv).length_le
  have piv : ∀ ps ∈ x.layers, ps.length ≤ n := fun ps hp => by
    obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.1 hp
    obtain ⟨y1, y2, _⟩ := x5 ⟨i, x4 ▸ hi⟩ ps (by rw [List.getElem?_eq_getElem hi, e])
    exact ((y1.subperm fun p h => by rw [x1]; exact O5.pivot_pts ((y2 p).1 h)).length_le).trans len
  have layers : ∀ s ∈ x.layers.map fun ps => ((longAt T n l r).build d x.win x.pts x.vals ps).val, LayerTidy n s := fun s hs => by
    obtain ⟨ps, hp, rfl⟩ := List.mem_map.1 hs
    exact .build _ _ vals (piv ps hp)
  refine ⟨len, vals, x4, piv, ?_⟩
  simp only [O5.mkRoom, val_bind, val_traverseL, val_ite]
  split_ifs
  · exact ⟨by simp only [val_pure, List.length_map, x4, le_refl], layers, fun s hs => by obtain rfl := Option.some.inj hs; exact .build _ _ _ vals⟩
  · exact ⟨by simp only [val_pure, List.length_map, x4, le_refl], layers, fun s hs => absurd hs (by simp)⟩

theorem rooms_near (s : BlockT) (j : ℤ) : ∀ ρ ∈ ((tableOps M (Layer LegT RowTree) (ShortPart ShortT RowTree)).near s j).val, ∃ S ∈ s, ρ ∈ O5.rooms S := near_sub j s

theorem rooms_put (s : BlockT) (ρ : RoomT) : ∀ S ∈ ((tableOps M (Layer LegT RowTree) (ShortPart ShortT RowTree)).put s ρ).val, ∀ ρ' ∈ O5.rooms S, ρ' = ρ ∨ ∃ S' ∈ s, ρ' ∈ O5.rooms S' := put_sub ρ s

theorem room_shift {β : Type} {K : DynLIS.CubeOuter.Kit β (Layer LegT RowTree) (ShortPart ShortT RowTree) M R} (hL : K.long = longAt T n l r) (hS : K.short = shortAt n l r) (I : Jump) {ρ : RoomT} (h : RoomTidy R n ρ) :
    RoomTidy R n (O5.shiftRoom K d d' I ρ).val := by
  have layers : ∀ s ∈ ρ.layers.map fun s => ((longAt T n l r).shift d d' I s).val, LayerTidy n s := fun s hs => by
    obtain ⟨s₀, h₀, rfl⟩ := List.mem_map.1 hs
    exact (h.layers s₀ h₀).shift I
  have count : (ρ.layers.map fun s => ((longAt T n l r).shift d d' I s).val).length ≤ R := by rw [List.length_map]; exact h.count
  simp only [O5.shiftRoom, val_bind, val_traverseL, val_ite, hL, hS]
  split_ifs
  · cases e : ρ.short with
    | none => exact ⟨count, layers, fun s hs => absurd hs (by simp)⟩
    | some s₀ => exact ⟨count, layers, fun s hs => by obtain rfl := Option.some.inj hs; exact (h.short s₀ e).shift I⟩
  · exact ⟨count, layers, h.short⟩

/-- The value of a point gets a row. -/
theorem room_admit (y : ℤ) {ρ : RoomT} (h : RoomTidy R n ρ) : RoomTidy R n (O6.admitS (kitAt M R T 1 n l r) d y ρ).val := by
  have layers : ∀ s ∈ ρ.layers.map fun s => ((longAt T n l r).admit d y s).val, LayerTidy n s := fun s hs => by
    obtain ⟨s₀, h₀, rfl⟩ := List.mem_map.1 hs
    exact (h.layers s₀ h₀).admit y
  have count : (ρ.layers.map fun s => ((longAt T n l r).admit d y s).val).length ≤ R := by rw [List.length_map]; exact h.count
  simp only [O6.admitS, val_bind, val_traverseL]
  cases e : ρ.short with
  | none => exact ⟨count, layers, fun s hs => absurd hs (by simp)⟩
  | some s₀ =>
    simp only [val_ite]
    split_ifs
    · exact ⟨count, layers, fun s hs => by obtain rfl := Option.some.inj hs; exact (h.short s₀ e).admit y⟩
    · exact ⟨count, layers, fun s hs => absurd hs (by simp)⟩

/-- The parts of a room change: before and after. -/
theorem room_change (z : Point) (add : Bool) {ρ : RoomT} (h : RoomTidy R n ρ) : let e := (O6.changeS (kitAt M R T 1 n l r) d z add ρ).val
    RoomTidy R n e.1 ∧ RoomTidy R n e.2.1 := by
  have old : ∀ s ∈ ρ.layers.map fun s => ((longAt T n l r).event d z add s).val.1, LayerTidy n s := fun s hs => by
    obtain ⟨s₀, h₀, rfl⟩ := List.mem_map.1 hs
    exact ((h.layers s₀ h₀).event z add).1
  have new : ∀ s ∈ ρ.layers.map fun s => ((longAt T n l r).event d z add s).val.2.1, LayerTidy n s := fun s hs => by
    obtain ⟨s₀, h₀, rfl⟩ := List.mem_map.1 hs
    exact ((h.layers s₀ h₀).event z add).2
  have c₀ : (ρ.layers.map fun s => ((longAt T n l r).event d z add s).val.1).length ≤ R := by rw [List.length_map]; exact h.count
  have c₁ : (ρ.layers.map fun s => ((longAt T n l r).event d z add s).val.2.1).length ≤ R := by rw [List.length_map]; exact h.count
  intro e
  by_cases h0 : ρ.win.k = 0
  · cases es : ρ.short with
    | some s₀ =>
      rw [show e = _ from (O6.change_short (K := kitAt M R T 1 n l r) (d := d) (z := z) (add := add) es h0).1]
      exact ⟨⟨c₀, old, fun s hs => by obtain rfl := Option.some.inj hs; exact ((h.short s₀ es).event z add).1⟩,
        c₁, new, fun s hs => by obtain rfl := Option.some.inj hs; exact ((h.short s₀ es).event z add).2⟩
    | none =>
      have ev : e = (⟨ρ.win, none, ρ.layers.map fun s => ((longAt T n l r).event d z add s).val.1⟩,
          ⟨ρ.win, none, ρ.layers.map fun s => ((longAt T n l r).event d z add s).val.2.1⟩,
          ⟨ρ.win, [], ρ.layers.map fun s => ((longAt T n l r).event d z add s).val.2.2⟩) := by
        simp only [e, O6.changeS, val_bind, es, val_pure, val_traverseL, val_mapL, List.map_map]; rfl
      rw [ev]
      exact ⟨⟨c₀, old, fun s hs => absurd hs (by simp)⟩, c₁, new, fun s hs => absurd hs (by simp)⟩
  · rw [show e = _ from (O6.change_long (K := kitAt M R T 1 n l r) (d := d) (z := z) (add := add) h0).1]
    exact ⟨⟨c₀, old, fun s hs => absurd hs (by simp)⟩, c₁, new, fun s hs => absurd hs (by simp)⟩

/-! ### A block -/

/-- Every room of the block is tidy. -/
def Tidy (R n : ℕ) (s : BlockT) : Prop := ∀ S ∈ s, ∀ ρ ∈ O5.rooms S, RoomTidy R n ρ

theorem Tidy.near (h : Tidy R n s) (j : ℤ) : ∀ ρ ∈ ((tableOps M (Layer LegT RowTree) (ShortPart ShortT RowTree)).near s j).val, RoomTidy R n ρ := fun ρ hρ => by
  obtain ⟨S, h1, h2⟩ := rooms_near s j ρ hρ
  exact h S h1 ρ h2

theorem Tidy.put (h : Tidy R n s) {ρ : RoomT} (hρ : RoomTidy R n ρ) : Tidy R n ((tableOps M (Layer LegT RowTree) (ShortPart ShortT RowTree)).put s ρ).val := fun S hS ρ' h' => by
  rcases rooms_put s ρ S hS ρ' h' with rfl | ⟨S', h1, h2⟩
  · exact hρ
  · exact h S' h1 ρ' h2

theorem Tidy.shiftRooms (I : Jump) (skip : Option ℤ) : ∀ (xs : List RoomT) (s : BlockT), (∀ ρ ∈ xs, RoomTidy R n ρ) → Tidy R n s → Tidy R n (O5.shiftRooms (calmKit M R T n l r) d d' I skip xs s).val
  | [], _, _, h => h
  | ρ :: xs, s, hx, h => by
    have rest := fun ρ' h' => hx ρ' (List.mem_cons_of_mem _ h')
    simp only [O5.shiftRooms, val_bind, val_ite]
    split_ifs
    · exact Tidy.shiftRooms I skip xs s rest h
    · exact Tidy.shiftRooms I skip xs _ rest (h.put (room_shift rfl rfl I (hx ρ List.mem_cons_self)))

theorem Tidy.puts : ∀ (xs : List RoomT) (s : BlockT), (∀ ρ ∈ xs, RoomTidy R n ρ) → Tidy R n s → Tidy R n (O6.putsS (kitAt M R T 1 n l r) s xs).val
  | [], _, _, h => h
  | ρ :: xs, s, hx, h => by
    simp only [O6.putsS, val_bind]
    exact Tidy.puts xs _ (fun ρ' h' => hx ρ' (List.mem_cons_of_mem _ h')) (h.put (hx ρ List.mem_cons_self))

theorem Tidy.shift (I : Jump) (h : Tidy R n s) : Tidy R n (O5.shift (calmKit M R T n l r) s d d' I).val := by
  have h1 := Tidy.shiftRooms (M := M) (T := T) (l := l) (r := r) (d := d) (d' := d') I none _ s (h.near (M := M) I.first) h
  simp only [O5.shift, val_bind]
  split
  · exact h1
  · exact Tidy.shiftRooms I _ _ _ (h.near _) h1

theorem Held.shift (S : Words.Site T M n b l r B) (I : Jump) (h : Held T M R n b l r B X k s) :
    Held T M R n b l r B X k (O5.shift (⟨cutter, longAt T n l r, O3.pivot, shortAt n l r, tableOps M _ _⟩ : DynLIS.CubeOuter.Kit BlockT _ _ M R) s d d' I).val :=
  ⟨Words.shift_fine rfl rfl rfl S d d' I h.fine, Tidy.shift I h.tidy⟩

theorem Held.both (S : Words.Site T M n b l r B) (hk : k < T) {z : Point} (hz : |z.2| ≤ b) {add : Bool} (st : Edit add X X' z l r) (h : Held T M R n b l r B X k s) :
    let e := (O6.bothS (kitAt M R T 1 n l r) s d z add).val
    Held T M R n b l r B X k e.1 ∧ Held T M R n b l r B X' (k + 1) e.2.1 := by
  obtain ⟨f₀, f₁⟩ := Words.both_fine (K := kitAt M R T 1 n l r) (d := d) rfl rfl rfl S hk hz st h.fine
  have made := fun ρ (hρ : ρ ∈ ((tableOps M (Layer LegT RowTree) (ShortPart ShortT RowTree)).near s z.2).val) =>
    room_change (M := M) (T := T) (l := l) (r := r) (d := d) z add (room_admit (M := M) (T := T) (l := l) (r := r) (d := d) z.2 (Tidy.near h.tidy z.2 ρ hρ))
  refine ⟨⟨f₀, ?_⟩, f₁, ?_⟩
  all_goals
    simp only [O6.bothS, val_bind, val_filterL, val_traverseL, val_mapL, val_pure, List.map_map]
    refine Tidy.puts _ _ (fun ρ' h' => ?_) h.tidy
    obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.1 h'
  · exact (made ρ (List.mem_filter.1 hρ).1).1
  · exact (made ρ (List.mem_filter.1 hρ).1).2

/-- **A new block.** -/
theorem held_new (S : Words.Site T M n b l r B) (ω : Tape (Shared.Scale M) R) (d : ℤ → Run ℤ) (hY : Sorted Y) (hv : Words.Vals b l r Y) :
    Held T M R n b l r B Y 0 (O5.build (calmKit M R T n l r) T 1 ω d (Y.filter fun z => decide (l < z.1 ∧ z.1 ≤ r))).val := by
  refine ⟨Words.build_fine rfl rfl rfl rfl S ω d hY hv, fun S' hS ρ hρ => ?_⟩
  simp only [O5.build, val_bind, val_traverseL] at hS
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (rooms_rows _ _ _ S' hS ρ hρ)
  exact (room_new S ω hY d x hx).2.2.2.2

theorem Held.external (S : Words.Site T M n b l r B) (find : Finder) (I : Jump) (h : Held T M R n b l r B X k s) :
    Held T M R n b l r B X k (O5.external (calmKit M R T n l r) s find d d' I).val.1 := by
  have := Held.shift (d := d) (d' := d') S I h
  simp only [O5.external, val_bind, val_ite]
  split_ifs
  · exact this
  · exact this
  · exact h

theorem held_clocked (hT : 1 ≤ T) (tm : T ≤ M) (W : Words.Wide N M b B) : Words.Clocked (Blocks.of (blockAt M R T 1)) T N b
    (fun k X j s => Held T M R (Words.whole N M b) b (bd N M k) (bd N M (k + 1)) B X j s) where
  build k a ω d _ hv := by
    have hs : Sorted (O7.strip a (bd N M k) (bd N M (k + 1))) := (point_sorted a 0).filter _
    have := held_new (R := R) (Words.site hT tm W k) ω d hs fun z hz _ _ => hv _ (O7.value_mem (List.mem_filter.1 hz).1)
    rwa [show (O7.strip a (bd N M k) (bd N M (k + 1))).filter (fun z => decide (bd N M k < z.1 ∧ z.1 ≤ bd N M (k + 1))) = O7.strip a (bd N M k) (bd N M (k + 1))
      by unfold O7.strip; rw [List.filter_filter]; simp] at this
  external {k _ _ _} d d' I h := ⟨Held.external (Words.site hT tm W k) (O7.findS b) I h, ((Words.cube_clocked (R := R) hT tm W).external d d' I h.fine).2⟩
  event {k _ _ _ _} d z add h hj hz st := ⟨(Held.both (d := d) (Words.site hT tm W k) hj hz st h).2, ((Words.cube_clocked (R := R) hT tm W).event d z add h.fine hj hz st).2⟩
  mono h hj := ⟨h.fine.mono hj, h.tidy⟩

end RangeLIS.Machine.CubeSafe
