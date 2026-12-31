import RangeLIS.Machine.CubeSafeCalmGen
import RangeLIS.Machine.CubeSafeCalmTab
import RangeLIS.Machine.CubeSafeCut
import RangeLIS.Machine.CubeSafePartReal
import RangeLIS.Machine.CubeSafeTidyBlock

/-!
# The conditions of the outer layers: the calm operations of a block

For `blockAt M R T 1 n l r` on a machine with room for its numbers (`Spot`), for every tape and every reader of the profile that never returns more than `B` (`Reads`):

* `block_build`: build is safe, for any sorted points with values up to `b`;
* `block_probe`: a probe is safe at every column of at most half a word, in every block that was changed at most `T` times (`Held`);
* `block_external`: a change of the profile is safe, for any interval up to `B` and any search. Nothing is needed about what the search returns: O5 only compares it.

The conditions of the parts come from `CubeSafeLayerReal.lean` (`layer_build`, `layer_probe`, `layer_shift`) and `CubeSafePartReal.lean` (`part_build`, `part_probe`, `part_shift`), the lengths from
`CubeSafeTidy.lean` (`room_new`, `rooms_near`) and `CubeSafeTidyBlock.lean` (`Held.shift`).

NOT said: that the answers are right, and what a probe returns (`CubeSafeCalmFound.lean`). An example on a machine: `CubeSafeCalmTest.lean`.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.CubeSafe

open DynLIS DynLIS.CubeBlock DynLIS.CubeOuter WaveLIS DirectLIS RangeLIS.Steps
open BlocksSafe (Room Far far_top far_pos fit_far half_in)
open Words (BlockT)

variable {σ : Setting} {T M R n b k : ℕ} {l r B : ℤ} {X Y : Grid} {d d' : ℤ → Run ℤ} {s : BlockT}

/-! ### The parts of a room that is read -/

theorem Spot.half (H : Spot σ T M R n b l r B) {z : ℤ} (h : |z| ≤ B) : σ.Half z := half_in (h.trans (by have := H.lin; omega))

theorem RoomFine.layer (H : Spot σ T M R n b l r B) (hk : k ≤ T) {ρ : RoomT} (h : Words.RoomFine (legsAt T n l r) (shortsAt n l r) T M n b l r B X k ρ) (t : RoomTidy R n ρ) : ∀ s ∈ ρ.layers, LayerOk n T B s := fun s hs => by
  obtain ⟨a, ps, -, j, j1, j2⟩ := h.layers s hs
  exact ⟨a, (Words.legs_held H.strip j2).mono (j1.trans hk), t.layers s hs⟩

theorem RoomFine.part (H : Spot σ T M R n b l r B) (hk : k ≤ T) {ρ : RoomT} (h : Words.RoomFine (legsAt T n l r) (shortsAt n l r) T M n b l r B X k ρ) (t : RoomTidy R n ρ) : ∀ s, ρ.short = some s → PartOk n T B s := fun s hs => by
  obtain ⟨a, j, j1, j2⟩ := h.short s hs
  exact ⟨a, (Words.short_held H.strip j2).mono (j1.trans hk), t.short s hs⟩

/-- What is known about a room that `near` returns. -/
theorem Held.near (H : Spot σ T M R n b l r B) (h : Held T M R n b l r B X k s) (hk : k ≤ T) (j : ℤ) : ∀ ρ ∈ ((tableOps M (Layer LegT RowTree) (ShortPart ShortT RowTree)).near s j).val,
    ρ.layers.length ≤ R ∧ (∀ s ∈ ρ.layers, LayerOk n T B s) ∧ ∀ s, ρ.short = some s → PartOk n T B s := fun ρ hρ => by
  obtain ⟨Y, hY, t⟩ := h.fine
  obtain ⟨S, hS, hr⟩ := rooms_near s j ρ hρ
  have f := (t.near H.site hY j ρ hρ).1
  have u := h.tidy S hS ρ hr
  exact ⟨u.count, RoomFine.layer H hk f u, RoomFine.part H hk f u⟩

/-! ### Probe -/

/-- **Probe**, at every column of at most half a word. -/
theorem block_probe (H : Spot σ T M R n b l r B) (hd : Reads B d) (h : Held T M R n b l r B X k s) (hk : k ≤ T) {j : ℤ} (hj : σ.Half j) : Own.blockProbe σ M R T 1 n l r s d j := by
  intro _ _
  refine Calm.probe_safe (fun _ h => h) (fun _ h => h) hj (tab_near H (h.sizes H) j) fun ρ hρ => ?_
  obtain ⟨h1, h2, h3⟩ := h.near H hk j ρ hρ
  have := H.lin
  refine ⟨fun q hq => fit_far (by rw [abs_le]; omega), fun s hs => ⟨layer_probe H hd (h2 s hs) hj, fun f t W _ => ?_⟩, fun s hs => part_probe H hd (h3 s hs) hj⟩
  trivial

/-! ### A change of the profile that enters -/

/-- The table keeps its sizes. -/
theorem put_keeps (H : Spot σ T M R n b l r B) (s : BlockT) (ρ : RoomT) (g : ∀ S ∈ s, (S.size : ℤ) ≤ Far σ) :
    Own.tabPut σ M R T 1 n l r s ρ ∧ ∀ S ∈ ((tableOps M (Layer LegT RowTree) (ShortPart ShortT RowTree)).put s ρ).val, (S.size : ℤ) ≤ Far σ := ⟨tab_put H g ρ, put_low g ρ⟩

/-- **A change of the profile that enters.** The search may return any number. -/
theorem block_external (H : Spot σ T M R n b l r B) (hd : Reads B d) (hd' : Reads B d') {find : Finder} (_hf : Words.Near b find) {I : Jump} (hI : Words.jump B I) (h : Held T M R n b l r B X k s) (hk : k ≤ T) :
    Own.blockExternal σ M R T 1 n l r s find d d' I := by
  intro _ _ _ _
  have h1 : σ.Half I.first := H.half hI.1
  have shift : ∀ j, Own.tabNear σ M R T 1 n l r s j ∧ ∀ ρ ∈ ((tableOps M (Layer LegT RowTree) (ShortPart ShortT RowTree)).near s j).val,
      Calm.Shiftable d d' (fun d d' I s => Own.layerShift σ T n l r d d' I s) (fun d d' I s => Own.partShift σ n l r d d' I s) I ρ := fun j => ⟨tab_near H (h.sizes H) j, fun ρ hρ => by
    obtain ⟨-, h2, h3⟩ := h.near H hk j ρ hρ
    exact ⟨fun s hs => layer_shift H hd hd' hI (h2 s hs), fun s hs => part_shift H hd hd' hI (h3 s hs)⟩⟩
  refine ⟨fun _ => h1, fun _ => h1, ?_, ?_, ?_, ?_⟩
  · intro _ _ _ _ _ _
    exact Calm.shift_safe (G := fun s => ∀ S ∈ s, (S.size : ℤ) ≤ Far σ) (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h) (put_keeps H) (h.sizes H) (shift _) fun b _ => shift b
  · rintro _ _ _ _ _ _ _ rfl
    exact Calm.search_safe (fun _ => trivial) fun j hj => block_probe H hd (h.shift H.site I) hk hj trivial trivial
  · intro _ _ _ _ _ _
    exact Calm.search_safe (fun _ => trivial) fun j hj => block_probe H hd h hk hj trivial trivial
  · intro _ _ _ _ _ _
    exact Calm.shift_safe (G := fun s => ∀ S ∈ s, (S.size : ℤ) ≤ Far σ) (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h) (put_keeps H) (h.sizes H) (shift _) fun b _ => shift b

/-! ### Build -/

/-- A block has at most `5 M (M + 1)` rooms. -/
theorem wins_count (S : Words.Site T M n b l r B) (hY : Sorted Y) : (winsOf T M Y l r).card ≤ (M + 1) * (5 * M) := by
  have low : ∀ w ∈ winsOf T M Y l r, w.k ∈ Finset.range (M + 1) := fun w hw => by
    have h1 := O5.win_scale hw S.one
    have h2 : w.k < 2 ^ w.k := Nat.lt_two_pow_self
    have h3 : 2 ^ w.k ≤ T * 2 ^ w.k := Nat.le_mul_of_pos_left _ S.one
    exact Finset.mem_range.2 (by omega)
  rw [Finset.card_eq_sum_card_fiberwise low]
  refine (Finset.sum_le_card_nsmul _ _ (5 * M) fun q _ => Words.scale_count S hY q).trans ?_
  rw [Finset.card_range, smul_eq_mul]

/-- **Build**, for every tape. -/
theorem block_build (H : Spot σ T M R n b l r B) (hd : Reads B d) (ω : Tape (Shared.Scale M) R) (hY : Sorted Y) (hv : Words.Vals b l r Y) :
    Own.blockBuild σ M R T 1 n l r ω d (Y.filter fun z => decide (l < z.1 ∧ z.1 ≤ r)) := by
  have L := H.lin
  have S := H.site
  have wide := S.wide
  have fit : (b : ℤ) ≤ n := by exact_mod_cast S.fit
  have len := O5.strip_length hY S.width
  obtain ⟨c1, c2, c3⟩ := Words.cut_strip (c := 1) S ω hY
  -- the points of a window, and the pivots among them
  have pt : ∀ (w : Win), ∀ z ∈ w.pts Y l r, Nums.pt ((n : ℤ) + 1) z ∧ |z.2| ≤ B := fun w z hz => by
    obtain ⟨z1, ⟨z2, z3⟩, -⟩ := mem_win_pts.1 hz
    have v := hv z z1 z2 z3
    have := H.strip.left; have := H.strip.right
    exact ⟨⟨by rw [abs_le]; omega, v.trans (by omega)⟩, v.trans S.vals⟩
  have cut : C.DynLIS.CubeOuter.cutter.Safe σ M R T 1 ω (Y.filter fun z => decide (l < z.1 ∧ z.1 ≤ r)) fun _ _ => True := by
    obtain ⟨F, hF⟩ := far_nat σ
    have g : (n : ℤ) + 1 ≤ ((n : ℤ) + 1) ^ 2 := le_self_pow₀ (by omega) (by norm_num)
    have q : ((M * M : ℕ) : ℤ) ≤ ((n : ℤ) + 1) ^ 2 := by push_cast; nlinarith [show (M : ℤ) ≤ n by exact_mod_cast wide]
    have q' := Nat.mul_le_mul_right M len
    have := S.le
    refine cutter_safe (X := F) (upto_far (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun p hp => ?_) fun _ _ => trivial
    obtain ⟨p1, p2⟩ := List.mem_filter.1 hp
    have p3 := of_decide_eq_true p2
    have := abs_le.1 (hv p p1 p3.1 p3.2)
    exact fit_far (by rw [abs_le]; omega)
  intro _ _
  refine ⟨fun _ _ _ => trivial, ?_, ?_, ?_⟩
  · exact fun _ _ _ _ _ _ _ _ _ _ _ _ => cut
  · rintro _ rfl
    refine traverseL_safe σ fun x hx => ?_
    obtain ⟨x1, x2, x3⟩ := c3 x hx
    obtain ⟨y1, y2, -, y4, -⟩ := room_new S ω hY d x hx
    have hw : x.win ∈ winsOf T M Y l r := c2 ▸ List.mem_toFinset.2 (List.mem_map_of_mem hx)
    have pts : ∀ z ∈ x.pts, Nums.pt ((n : ℤ) + 1) z := fun z hz => (pt x.win z (x1 ▸ hz)).1
    have vals : ∀ v ∈ x.vals, |v| ≤ B := fun v h => by obtain ⟨z, hz, rfl⟩ := x2 v h; exact (pt x.win z hz).2
    refine ⟨traverseL_safe σ fun ps hp => ⟨fun _ h => h, ?_⟩, fun _ _ h => h, fun _ => ?_⟩
    · obtain ⟨q, l1, l2, l3⟩ := x3 ps hp
      exact layer_build H hd pts (fun p h => (pt x.win p (O5.pivot_pts ((l2 p).1 h))).1) y1 (y4 ps hp) vals y2
    · exact part_build H hd pts (fun a ha => (Words.opt_iff.1 (Words.win_fine S hY hv hw).1 a ha).trans (by omega)) y1 vals y2
  · rintro _ rfl _ rfl
    refine tab_build H ?_
    rw [val_traverseL, List.length_map]
    have e : (cutter T 1 ω (Y.filter fun z => decide (l < z.1 ∧ z.1 ≤ r))).val.length = (winsOf T M Y l r).card := by rw [← c2, List.toFinset_card_of_nodup c1, List.length_map]
    have c := wins_count S hY
    rw [← e] at c
    have q : (((M + 1) * (5 * M) : ℕ) : ℤ) ≤ 5 * ((n : ℤ) + 1) ^ 2 := by push_cast; nlinarith [show (M : ℤ) ≤ n by exact_mod_cast wide]
    refine le_trans (by exact_mod_cast c) (q.trans (by omega))

end RangeLIS.Machine.CubeSafe
