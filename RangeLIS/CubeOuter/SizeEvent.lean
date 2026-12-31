module

public import RangeLIS.CubeOuter.SizeBlock

/-!
# The numbers in a block after a change of a point

`event_fine`: a point `z` of the strip appears or disappears. The block without and the block with the change are both `Fine` (`both_fine`), and the
clock of the indices goes up by one in the second. For every reader of the profile, every search and every tape.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter.Words

open WaveLIS DirectLIS CubeBlock RangeLIS RangeLIS.Steps

variable {σ τ : Type} {OL : LegOps σ} {OS : ShortOps τ} {T M R n b : ℕ} {l r B : ℤ} {X X' : Grid} {k : ℕ} {z : Point} {add : Bool} {d : ℤ → Steps ℤ}
  {ρ : Room (Layer σ RowTree) (ShortPart τ RowTree)} {s : O5.Table (Layer σ RowTree) (ShortPart τ RowTree)}
  {K : O6.Kit (O5.Table (Layer σ RowTree) (ShortPart τ RowTree)) (Layer σ RowTree) (ShortPart τ RowTree) M R}
  (hL : K.long = layerOps OL treeOps) (hS : K.short = shortPartOps OS treeOps) (hT : K.table = tableOps M _ _) (S : Site T M n b l r B)

include hL hS S in
/-- The value of the point gets a row. No index is touched. -/
theorem admit_fine {y : ℤ} (hy : |y| ≤ b) (h : RoomFine OL OS T M n b l r B X k ρ) :
    (O6.admitS K d y ρ).val.win = ρ.win ∧ RoomFine OL OS T M n b l r B X k (O6.admitS K d y ρ).val := by
  have hy' := hy.trans S.vals
  have layers : ∀ s ∈ (traverseL (K.long.admit d y) ρ.layers).val, Nums B s ∧ ∃ ps, s.front.ps = ps.toArray ∧
      ∃ j ≤ k, MadeLegs OL T n l r ρ.win ps (ρ.win.pts X l r) j s.front.legs := fun s hs => by
    rw [val_traverseL] at hs
    obtain ⟨s₀, h₀, rfl⟩ := List.mem_map.1 hs
    obtain ⟨a, ps, e, j, j1, j2⟩ := h.layers s₀ h₀
    rw [hL]
    obtain ⟨a1, a2, a3⟩ := layer_admit (O := OL) (d := d) S.pos hy' a
    exact ⟨a3, ps, a2.trans e, j, j1, a1 ▸ j2⟩
  simp only [O6.admitS, val_bind]
  cases e : ρ.short with
  | none => exact ⟨rfl, h.win, fun s hs => absurd hs (by simp), layers⟩
  | some s₀ =>
    simp only [val_ite]
    split_ifs with h0
    · refine ⟨rfl, h.win, fun s hs => ?_, layers⟩
      obtain rfl := Option.some.inj hs
      obtain ⟨a, j, j1, j2⟩ := h.short s₀ e
      rw [hS]
      obtain ⟨a1, a2⟩ := short_admit (O := OS) (d := d) S.pos hy' a
      exact ⟨a2, j, j1, a1 ▸ j2⟩
    · exact ⟨rfl, h.win, fun s hs => absurd hs (by simp), layers⟩

include hL hS S in
/-- The parts of a window that holds the value are changed: before and after. -/
theorem change_fine (hk : k < T) (hz : |z.2| ≤ b) (st : Edit add X X' z l r) (h : RoomFine OL OS T M n b l r B X k ρ) (hold : ρ.win.Holds z.2) :
    let e := (O6.changeS K d z add ρ).val
    (e.1.win = ρ.win ∧ RoomFine OL OS T M n b l r B X k e.1) ∧ e.2.1.win = ρ.win ∧ RoomFine OL OS T M n b l r B X' (k + 1) e.2.1 := by
  have fit : Fit n z.2 := by have := abs_le.1 hz; have := S.fit; unfold Fit; omega
  have ed := edit_pts st hold
  have old : ∀ s ∈ ρ.layers.map fun x => (K.long.event d z add x).val.1, Nums B s ∧ ∃ ps, s.front.ps = ps.toArray ∧
      ∃ j ≤ k, MadeLegs OL T n l r ρ.win ps (ρ.win.pts X l r) j s.front.legs := fun s hs => by
    obtain ⟨s₀, h₀, rfl⟩ := List.mem_map.1 hs
    obtain ⟨a, ps, e, j, j1, j2⟩ := h.layers s₀ h₀
    rw [hL]
    obtain ⟨⟨a1, a2, a3⟩, _⟩ := layer_event (O := OL) (d := d) S.pos z add a
    exact ⟨a3, ps, a2.trans e, j, j1, a1 ▸ j2.before (by omega) hold fit ed⟩
  have new : ∀ s ∈ ρ.layers.map fun x => (K.long.event d z add x).val.2.1, Nums B s ∧ ∃ ps, s.front.ps = ps.toArray ∧
      ∃ j ≤ k + 1, MadeLegs OL T n l r ρ.win ps (ρ.win.pts X' l r) j s.front.legs := fun s hs => by
    obtain ⟨s₀, h₀, rfl⟩ := List.mem_map.1 hs
    obtain ⟨a, ps, e, j, j1, j2⟩ := h.layers s₀ h₀
    rw [hL]
    obtain ⟨_, a1, a2, a3⟩ := layer_event (O := OL) (d := d) S.pos z add a
    exact ⟨a3, ps, a2.trans e, j + 1, by omega, a1 ▸ j2.after (by omega) hold fit ed⟩
  intro e
  by_cases h0 : ρ.win.k = 0
  · cases es : ρ.short with
    | some s₀ =>
      rw [show e = _ from (O6.change_short (K := K) (d := d) (z := z) (add := add) es h0).1]
      obtain ⟨a, j, j1, j2⟩ := h.short s₀ es
      obtain ⟨⟨a1, a2⟩, a3, a4⟩ := short_event (O := OS) (d := d) S.pos z add a
      refine ⟨⟨rfl, h.win, fun s hs => ?_, old⟩, rfl, h.win, fun s hs => ?_, new⟩
      · obtain rfl := Option.some.inj hs
        rw [hS]
        exact ⟨a2, j, j1, a1 ▸ j2.before (by omega) hold fit ed⟩
      · obtain rfl := Option.some.inj hs
        rw [hS]
        exact ⟨a4, j + 1, by omega, a3 ▸ j2.after (by omega) hold fit ed⟩
    | none =>
      have ev : e = (⟨ρ.win, none, ρ.layers.map fun x => (K.long.event d z add x).val.1⟩,
          ⟨ρ.win, none, ρ.layers.map fun x => (K.long.event d z add x).val.2.1⟩,
          ⟨ρ.win, [], ρ.layers.map fun x => (K.long.event d z add x).val.2.2⟩) := by
        simp only [e, O6.changeS, val_bind, es, val_pure, val_traverseL, val_mapL, List.map_map]; rfl
      rw [ev]
      exact ⟨⟨rfl, h.win, fun s hs => absurd hs (by simp), old⟩, rfl, h.win, fun s hs => absurd hs (by simp), new⟩
  · rw [show e = _ from (O6.change_long (K := K) (d := d) (z := z) (add := add) h0).1]
    exact ⟨⟨rfl, h.win, fun s hs => absurd hs (by simp), old⟩, rfl, h.win, fun s hs => absurd hs (by simp), new⟩

include hL hS hT S in
/-- **Both blocks**, without and with the change. -/
theorem both_fine (hk : k < T) (hz : |z.2| ≤ b) (st : Edit add X X' z l r) (h : Fine OL OS T M n b l r B X k s) :
    let e := (O6.bothS K s d z add).val
    Fine OL OS T M n b l r B X k e.1 ∧ Fine OL OS T M n b l r B X' (k + 1) e.2.1 := by
  obtain ⟨Y, hY, rs, t, nd, ws, q⟩ := h
  have tb := tableOk.2 (Layer σ RowTree) (ShortPart τ RowTree) T M l r
  rw [← hT] at tb
  obtain ⟨_, hmem, _⟩ := O6.hold_spec tb hY S.one S.le S.lr S.width t nd ws z.2
  let a := fun ρ : Room (Layer σ RowTree) (ShortPart τ RowTree) => (O6.admitS K d z.2 ρ).val
  let e := fun ρ : Room (Layer σ RowTree) (ShortPart τ RowTree) => (O6.changeS K d z add (a ρ)).val
  have adm := fun ρ (h : ρ ∈ rs) => admit_fine (d := d) hL hS S hz (q ρ h)
  have chg := fun ρ (h : ρ ∈ rs) (hy : ρ.win.Holds z.2) => change_fine (d := d) hL hS S hk hz st (adm ρ h).2 (by rw [(adm ρ h).1]; exact hy)
  set hs := (K.table.near s z.2).val.filter fun ρ : Room _ _ => O6.holds ρ.win z.2 with hsd
  have p₀ := O6.puts_spec (K := K) tb hY S.one S.le S.lr S.width (Q := RoomFine OL OS T M n b l r B X k) (hs.map fun ρ => (e ρ).1) s rs t nd ws
    (fun ρ' h' => by
      obtain ⟨ρ, h, rfl⟩ := List.mem_map.1 h'
      obtain ⟨h, hy⟩ := (hmem ρ).1 h
      exact ⟨(chg ρ h hy).1.2, by rw [show (e ρ).1.win = _ from (chg ρ h hy).1.1, (adm ρ h).1]; exact List.mem_map_of_mem h⟩)
    fun ρ h => .inl (q ρ h)
  have p₁ := O6.puts_spec (K := K) tb hY S.one S.le S.lr S.width (Q := RoomFine OL OS T M n b l r B X' (k + 1)) (hs.map fun ρ => (e ρ).2.1) s rs t nd ws
    (fun ρ' h' => by
      obtain ⟨ρ, h, rfl⟩ := List.mem_map.1 h'
      obtain ⟨h, hy⟩ := (hmem ρ).1 h
      exact ⟨(chg ρ h hy).2.2, by rw [show (e ρ).2.1.win = _ from (chg ρ h hy).2.1, (adm ρ h).1]; exact List.mem_map_of_mem h⟩)
    fun ρ h => (em (ρ.win.Holds z.2)).elim (fun hy => .inr ⟨_, List.mem_map_of_mem ((hmem ρ).2 ⟨h, hy⟩), by
      rw [show (e ρ).2.1.win = _ from (chg ρ h hy).2.1, (adm ρ h).1]⟩) fun hy => .inl (((q ρ h).congr (edit_far st hy)).mono (by omega))
  obtain ⟨_, rs₀, t₀, w₀, g₀⟩ := p₀
  obtain ⟨_, rs₁, t₁, w₁, g₁⟩ := p₁
  have val : (O6.bothS K s d z add).val = ((O6.putsS K s (hs.map fun ρ => (e ρ).1)).val, (O6.putsS K s (hs.map fun ρ => (e ρ).2.1)).val,
      hs.map fun ρ => (e ρ).2.2) := by
    simp only [O6.bothS, val_bind, val_filterL, val_traverseL, val_mapL, val_pure, List.map_map]; rfl
  intro b'
  rw [show b' = _ from val]
  exact ⟨⟨Y, hY, rs₀, t₀, w₀ ▸ nd, w₀ ▸ ws, g₀⟩, Y, hY, rs₁, t₁, w₁ ▸ nd, w₁ ▸ ws, g₁⟩

include hL hS hT S in
/-- **A point of the strip appears or disappears**: one change more. -/
theorem event_fine (find : Finder) (hk : k < T) (hz : |z.2| ≤ b) (st : Edit add X X' z l r) (h : Fine OL OS T M n b l r B X k s) :
    Fine OL OS T M n b l r B X' (k + 1) (O6.eventS K s find d z add).val.1 := (both_fine hL hS hT S hk hz st h).2

end DynLIS.CubeOuter.Words
