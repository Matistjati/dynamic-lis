import RangeLIS.Machine.CubeSafeEventGen
import RangeLIS.Machine.CubeSafeCalmFound

/-!
# The conditions of the outer layers: the local event, O6

`block_make` (the operations of a block can be made) and `block_event` (a point of the strip appears or disappears; then the search for the keys whose value grew), for every tape and
every search that returns only numbers up to `b`.

* The rooms that hold the value of the point are changed one after the other. A room is `LayerOk`, `PartOk` before the change (`room_ok`), and also after the value got its row (`Words.admit_fine`, `room_admit`).
* `Held.both`: both blocks are `Held`. So the search can probe both at every column of at most half a word (`block_probe`).
* The one sum of the search is `W + half`, for a tip that a probe returned: `block_found`, `half_near`.

`block_make` has the hypothesis `M ≤ σ.lim`: `O6.fuelOf` computes a logarithm with counted steps, and `Spot` does not bound them. Without it the statement is false (`make_never` in `CubeSafeMakeNever.lean`).

NOT said here: how many steps an event costs, and that its answer is right. That the hypotheses can hold together on a machine: `event_real` in `CubeSafeSpot.lean`.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.CubeSafe

open DynLIS DynLIS.CubeBlock DynLIS.CubeOuter WaveLIS DirectLIS RangeLIS.Steps
open BlocksSafe (Room Far far_top far_pos fit_far half_in)
open Words (BlockT)

variable {σ : Setting} {T M R n b k : ℕ} {l r B : ℤ} {X X' : Grid} {d : ℤ → Run ℤ} {s : BlockT}

/-! ### The operations of a block can be made -/

/-- The length of the walk is computed here. -/
theorem block_make (H : Spot σ T M R n b l r B) (hM : M ≤ σ.lim) : C.DynLIS.CubeOuter.blockAt.Safe σ M R T 1 n l r (fun _ _ => True) σ.Half σ.Half := by
  have L := H.lin
  have w := H.walk
  have p := far_pos (σ := σ)
  have h1 := H.strip.le; have h2 := H.strip.wide
  have frame : σ.fits (r - l) = true ∧ σ.fits ((n : ℤ) + 1) = true := by
    have : (n : ℤ) + 1 ≤ ((n : ℤ) + 1) ^ 2 := le_self_pow₀ (by omega) (by norm_num)
    exact ⟨fit_far (by rw [abs_le]; omega), fit_far (by rw [abs_le]; omega)⟩
  have nat : ∀ {a : ℕ}, (a : ℤ) ≤ Far σ → σ.fits (a : ℤ) = true := fun h => fit_far (by rw [abs_le]; omega)
  -- all products are at most the one in `walk`
  generalize hlog : Nat.log 2 M = g at w
  have a1 : (2 * M * (g + 1) : ℕ) ≤ (R + 1) * (2 * M * (g + 1) + 1) := by nlinarith [Nat.zero_le (R * (2 * M * (g + 1)))]
  have a2 : R * (1 * (2 * M * (g + 1)) / T) ≤ R * (2 * M * (g + 1)) := Nat.mul_le_mul_left _ ((Nat.div_le_self _ _).trans (by rw [one_mul]))
  have a3 : R * (2 * M * (g + 1)) + 2 * M * (g + 1) + R + 1 = (R + 1) * (2 * M * (g + 1) + 1) := by ring
  have a4 : g + 1 ≤ 2 * M * (g + 1) := Nat.le_mul_of_pos_left _ (by have := H.site.one; have := H.site.le; omega)
  have w' : 2 ^ 20 * (((R + 1) * (2 * M * (g + 1) + 1) : ℕ) : ℤ) ≤ Far σ := by push_cast; exact w
  refine ⟨frame, ⟨?_, hM, ?_, ?_, ?_, ?_, ?_⟩, ⟨frame, frame⟩, frame⟩
  all_goals (try rw [hlog]); refine nat ?_
  all_goals zify at a1 a2 a3 a4 w' ⊢
  all_goals omega

/-! ### The rooms that change -/

/-- What is known about the parts of a room, with the number of changes. -/
theorem room_ok (H : Spot σ T M R n b l r B) {ρ : RoomT} (h : Words.RoomFine (legsAt T n l r) (shortsAt n l r) T M n b l r B X k ρ) (t : RoomTidy R n ρ) :
    (∀ s ∈ ρ.layers, LayerOk n k B s) ∧ ∀ s, ρ.short = some s → PartOk n k B s := by
  refine ⟨fun s hs => ?_, fun s hs => ?_⟩
  · obtain ⟨a, ps, -, j, j1, j2⟩ := h.layers s hs
    exact ⟨a, (Words.legs_held H.strip j2).mono j1, t.layers s hs⟩
  · obtain ⟨a, j, j1, j2⟩ := h.short s hs
    exact ⟨a, (Words.short_held H.strip j2).mono j1, t.short s hs⟩

theorem LayerOk.mono {k' : ℕ} {s : Layer LegT RowTree} (h : LayerOk n k B s) (hk : k ≤ k') : LayerOk n k' B s := ⟨h.nums, h.legs.mono hk, h.tidy⟩

theorem PartOk.mono {k' : ℕ} {s : ShortPart ShortT RowTree} (h : PartOk n k B s) (hk : k ≤ k') : PartOk n k' B s := ⟨h.nums, h.index.mono hk, h.tidy⟩

/-- The point of an event is a point of the strip. -/
theorem edit_pt (H : Spot σ T M R n b l r B) {z : Point} (hz : |z.2| ≤ b) {add : Bool} (st : Edit add X X' z l r) : Nums.pt ((n : ℤ) + 1) z := by
  have h : l < z.1 ∧ z.1 ≤ r := by
    cases add
    · exact ⟨Grew.left st, Grew.right st⟩
    · exact ⟨Grew.left st, Grew.right st⟩
  have h1 := H.strip.left; have h2 := H.strip.right; have h3 := H.site.fit
  exact ⟨abs_le.2 ⟨by omega, by omega⟩, hz.trans (by omega)⟩

/-! ### The second half of a tip -/

theorem roomS_mem {π τ : Type} (w : Win) : ∀ (l : List (DynLIS.CubeOuter.Room π τ)) (ρ : DynLIS.CubeOuter.Room π τ), (O6.roomS w l).val = some ρ → ρ ∈ l
  | [], _, h => absurd h (by simp [O6.roomS])
  | x :: l, ρ, h => by
    simp only [O6.roomS, val_bind, val_ite] at h
    split_ifs at h
    · obtain rfl := Option.some.inj h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (roomS_mem w l ρ h)

theorem nthS_mem {α : Type} (l : List α) (q : ℕ) (x : α) (h : (O6.nthS l q).val = some x) : x ∈ l := List.mem_of_getElem? ((O6.nth_spec l q).1 ▸ h)

/-- What the second half of a pivot is, in a block that is `Held`. -/
theorem half_near (H : Spot σ T M R n b l r B) (h : Held T M R n b l r B X k s) (hk : k ≤ T) (u : Tip) (j : ℤ) : |(O6.halfS (kitAt M R T 1 n l r) s u j).val| ≤ Far σ := by
  have zero : |(0 : ℤ)| ≤ Far σ := by rw [abs_zero]; exact zero_le_one.trans far_pos
  simp only [O6.halfS, val_bind]
  split
  · exact zero
  · next ρ e =>
    simp only [val_bind]
    split
    · exact zero
    · next x e' => exact layer_half_near H ((h.near H hk j ρ (roomS_mem _ _ _ e)).2.1 x (nthS_mem _ _ _ e')) _ _

/-! ### The event -/

/-- **What the search sees** of two blocks that are `Held`. The three domains are those that the condition of the event has. -/
theorem seen_of (H : Spot σ T M R n b l r B) (hd : Reads B d) {find : Finder} (hf : Words.Near b find) {X₀ : Grid} {k₀ : ℕ} {lo up : BlockT} (h₀ : Held T M R n b l r B X₀ k₀ lo) (hk₀ : k₀ ≤ T)
    (reps : List O6.Report) (shorts : List (Win × List Band)) {F0 : ℤ → Prop} (hF : ∀ j, F0 j ↔ σ.Half j) {L2 L3 : ℤ → Prop} {L4 : Tip → ℤ → Prop} (h2 : ∀ j, σ.Half j → L2 j) (h3 : ∀ j, σ.Half j → L3 j)
    (h4 : ∀ u j, (u.t : ℤ) ≤ Far σ → L4 u j) : Event.Seen σ F0 (fun _ => True) L2 L3 L4 (fun _ => True) (fun v => |v| ≤ b) (O6.lookOf (kitAt M R T 1 n l r) find d lo up reps shorts) where
  find _ := trivial
  near f v h := hf f v h
  low v hv := (hF v).2 (H.half (hv.trans H.site.vals))
  lo v hv := h2 v ((hF v).1 hv)
  up v hv := h3 v ((hF v).1 hv)
  half q u v hq _ e := by
    obtain ⟨w, t⟩ := (block_found H hd h₀ hk₀ ((hF q).1 hq)).2 u e
    have y := half_near H h₀ hk₀ u v
    have p := far_pos (σ := σ)
    refine ⟨h4 u v t, fit_far ?_⟩
    have := abs_add_le u.W ((O6.lookOf (kitAt M R T 1 n l r) find d lo up reps shorts).half u v).val
    have y' : |((O6.lookOf (kitAt M R T 1 n l r) find d lo up reps shorts).half u v).val| ≤ Far σ := y
    omega
  gain _ := trivial

/-- **The local event.** -/
theorem block_event (H : Spot σ T M R n b l r B) (hd : Reads B d) {find : Finder} (hf : Words.Near b find) (hk : k < T) {z : Point} (hz : |z.2| ≤ b) {add : Bool} (st : Edit add X X' z l r)
    (h : Held T M R n b l r B X k s) : Own.blockEvent σ M R T 1 n l r s find d z add := by
  have S := H.site
  have hz' : |z.2| ≤ B := hz.trans S.vals
  have pt := edit_pt H hz st
  have two := Held.both (R := R) (d := d) S hk hz st h
  -- the block without the point and the block with it
  have held : (∃ X₀ k₀, k₀ ≤ T ∧ Held T M R n b l r B X₀ k₀ (if add = true then (O6.bothS (kitAt M R T 1 n l r) s d z add).val.1 else (O6.bothS (kitAt M R T 1 n l r) s d z add).val.2.1)) ∧
      ∃ X₁ k₁, k₁ ≤ T ∧ Held T M R n b l r B X₁ k₁ (if add = true then (O6.bothS (kitAt M R T 1 n l r) s d z add).val.2.1 else (O6.bothS (kitAt M R T 1 n l r) s d z add).val.1) := by
    split_ifs
    · exact ⟨⟨_, _, hk.le, two.1⟩, _, _, hk, two.2⟩
    · exact ⟨⟨_, _, hk, two.2⟩, _, _, hk.le, two.1⟩
  obtain ⟨⟨X₀, k₀, hk₀, h₀⟩, X₁, k₁, hk₁, h₁⟩ := held
  intro _ _ _ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine Event.both_safe (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h) (G := fun s : BlockT => ∀ S ∈ s, (S.size : ℤ) ≤ Far σ) (fun s ρ g => put_keeps H s ρ g) (h.sizes H) (tab_near H (h.sizes H) _) fun ρ hρ hy => ?_
    obtain ⟨Y, hY, t⟩ := h.fine
    obtain ⟨S', hS, hr⟩ := rooms_near s z.2 ρ hρ
    have f := (t.near S hY z.2 ρ hρ).1
    have u := h.tidy S' hS ρ hr
    have a := (Words.admit_fine (K := kitAt M R T 1 n l r) (d := d) rfl rfl S hz f).2
    obtain ⟨o1, o2⟩ := room_ok H f u
    obtain ⟨o3, o4⟩ := room_ok H a (room_admit (M := M) (T := T) (l := l) (r := r) (d := d) z.2 u)
    refine ⟨⟨fun x hx => ?_, fun x hx => ?_⟩, fun x hx => ?_, fun x hx => ?_⟩
    · intros; exact layer_admit H hd hz' ((o1 x hx).mono hk.le) trivial trivial
    · intros; exact part_admit H hd hz' ((o2 x hx).mono hk.le) trivial trivial
    · intros; exact layer_event H hd hk pt add (o3 x hx) trivial trivial trivial
    · intros; exact part_event H hd hk pt add (o4 x hx) trivial trivial trivial
  · intros; exact filterL_safe σ fun _ _ => trivial
  · intros; exact mapL_safe σ fun _ _ => trivial
  · intros; exact ⟨fun _ h => h, fun _ h => h⟩
  · rintro _ rfl _ _ _ _ _ rfl
    refine Event.search_safe (P := fun v => |v| ≤ b) (seen_of H hd hf h₀ hk₀ _ _ (fun _ => Iff.rfl) ?_ ?_ ?_) _ hz
    · exact fun j hj => block_probe H hd h₀ hk₀ hj
    · exact fun j hj => block_probe H hd h₁ hk₁ hj
    · intro u j ht _
      refine ⟨tab_near H (h₀.sizes H) j, ?_⟩
      rintro _ rfl _ rfl ρ e _ rfl x e'
      exact layer_half H ((h₀.near H hk₀ j ρ (roomS_mem _ _ _ e)).2.1 x (nthS_mem _ _ _ e')) ht j
  · rintro _ rfl _ _ _ _ _ rfl _ _
    refine Event.finish_safe (P := fun v => |v| ≤ b) (seen_of H hd hf h₀ hk₀ _ _ (fun _ => Iff.rfl) ?_ ?_ ?_) _
    · exact fun j hj => block_probe H hd h₀ hk₀ hj
    · exact fun j hj => block_probe H hd h₁ hk₁ hj
    · intro u j ht _
      refine ⟨tab_near H (h₀.sizes H) j, ?_⟩
      rintro _ rfl _ rfl ρ e _ rfl x e'
      exact layer_half H ((h₀.near H hk₀ j ρ (roomS_mem _ _ _ e)).2.1 x (nthS_mem _ _ _ e')) ht j

end RangeLIS.Machine.CubeSafe
