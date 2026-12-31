import RangeLIS.PaperText.FSmallBirth

/-!
# The size of the numbers in a high rectangle of `textS`

**`HighS env m k s`**: the state `s` of `highW` after at most `k ≤ m` events.  **`high_new`**: the birth, for any random numbers.  **`high_push`**: one event, at any point of the grid.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below
open RangeLIS.Steps RangeLIS.BelowHalf RangeLIS.BelowHalf.Frame
open RangeLIS.BelowHalf.Route (InBox turn_box turnS turnS_spec back_spec)
open RangeLIS.BelowHalf.Odds (gridN)

variable {env : Env} {m k : ℕ}

/-- A route of the program after at most `k` events. -/
abbrev RouteK (env : Env) (m k : ℕ) : TRoute Twin VerT NmT → Prop := RouteS (ProfS env.n) (NameS env.n m) (VerS env m) (gridN env.n) (gridN env.n) k

theorem starts_small (n : ℕ) : StartS (ProfS n) (gridN n) (gridN n) (staticT (gridN n)) := fun _ _ _ h1 h2 h3 _ _ _ hi hp hx => profs_new h1 h2 h3 hi hp hx

/-- **A high rectangle after at most `k` events.** -/
def HighS (env : Env) (m k : ℕ) (s : highW.State) : Prop := ((0 ≤ s.1.1 ∧ s.1.1 ≤ 2 * env.n) ∧ 0 ≤ s.1.2 ∧ s.1.2 ≤ 2 * env.n) ∧ ∀ p ∈ s.2, RouteK env m k p.fwd ∧ RouteK env m k p.bwd

/-- The points of an outer rectangle. -/
theorem box_of (hW : env.Wide) {e : Entry} (he : Within env e) : InBox (gridN env.n) 0 env.X e.pts ∧ e.pts.length ≤ gridN env.n ∧ (∀ z ∈ e.pts, |(2 * env.n : ℕ) + 1 - z.2| ≤ (gridN env.n : ℤ)) ∧
    (|e.term.l| ≤ (gridN env.n : ℤ) ∧ |(2 * env.n : ℕ) - e.term.l| ≤ (gridN env.n : ℤ)) ∧ |e.term.w| ≤ (gridN env.n : ℤ) ∧ |(2 * env.n : ℕ) - e.term.w| ≤ (gridN env.n : ℤ) := by
  have g := grid_two env.n
  have x := hW.X
  obtain ⟨s1, s2, s3⟩ := he.span
  have box : InBox (gridN env.n) 0 env.X e.pts := ⟨he.sorted, fun z hz => by
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := he.cols z hz; exact ⟨a1.le, a2, by rw [abs_le]; omega⟩⟩
  refine ⟨box, by have := box.length; omega, fun z hz => ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · obtain ⟨-, a3, a4⟩ := he.cols z hz; rw [abs_le]; push_cast; omega
  all_goals rw [abs_le]; push_cast; omega

/-- **Both routes of a layer**, for any kit: `highW` has `kitW`, and other kernels unfold it if it stands in this proof. -/
theorem two_small {ρ γ τ ν σ : Type} {K : Route.Kit ρ γ τ ν} {W : Route.Start σ ρ} {P : ℕ → ρ → Prop} {N : ℕ → ν → Prop} {G : ℕ → γ → Prop} {T : ℕ → τ → Prop} {H : ℤ} {r₀ m : ℕ} (M : Route.Meter K P N G T H r₀ m) (hW : StartS P H r₀ W)
    {R S : ℕ} (hS : 1 ≤ S) {Y l w X : ℤ} (hX : 0 ≤ X ∧ X + 1 ≤ H) (hl : |l| ≤ H ∧ |Y - l| ≤ H) (hw : |w| ≤ H ∧ |Y - w| ≤ H) {vs : List Pt} (anti : vs.Pairwise fun p q => q.1 < p.1)
    (hv : vs.length ≤ r₀ ∧ ∀ v ∈ vs, (0 ≤ v.1 ∧ v.1 ≤ X) ∧ |v.2| ≤ H ∧ |Y - v.2| ≤ H) {Z : List Pt} (hZ : InBox H 0 X Z) (few : Z.length ≤ r₀) (turned : ∀ z ∈ Z, |Y + 1 - z.2| ≤ H) :
    RouteS P N G H r₀ 0 (twoT K W R S Y l w X vs Z).val.fwd ∧ RouteS P N G H r₀ 0 (twoT K W R S Y l w X vs Z).val.bwd := by
  have hX' : 0 ≤ X ∧ X ≤ H := ⟨hX.1, by omega⟩
  simp only [twoT, val_bind, val_mapL, val_pure]
  refine ⟨side_small M hW hS hX' hl.1 hw.1 anti ⟨hv.1, fun p hp => ⟨(hv.2 p hp).1, (hv.2 p hp).2.1⟩⟩ hZ hX'.2 few, ?_⟩
  refine side_small M hW hS hX' hw.2 hl.2 ?_ ⟨?_, fun p hp => ?_⟩ (turn_box (X := X) (Y := Y) hZ turned) hX.2 ?_
  · rw [(back_spec _ _).1, List.append_nil, List.pairwise_reverse, List.pairwise_map]
    exact anti.imp fun h => by simp only [turnV]; omega
  · rw [(back_spec _ _).1, List.append_nil, List.length_reverse, List.length_map]; exact hv.1
  · rw [(back_spec _ _).1, List.append_nil, List.mem_reverse] at hp
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hp
    obtain ⟨⟨a1, a2⟩, -, a4⟩ := hv.2 u hu
    simp only [turnV]; exact ⟨by omega, a4⟩
  · rw [(turnS_spec _ _ _).1]; simpa [BelowHalf.turn] using few

/-- **The birth of a high rectangle**, for any random numbers. -/
theorem high_new (hW : env.Wide) {e : Entry} (he : Within env e) (m : ℕ) : HighS env m 0 (highW.build env e).val := by
  have x := hW.X
  obtain ⟨box, few, turned, ⟨l1, l2⟩, w1, w2⟩ := box_of hW he
  have g := grid_two env.n
  simp only [highW, val_bind, val_pure, val_traverseL]
  obtain ⟨s1, s2, s3⟩ := he.span
  refine ⟨⟨⟨s1, s2.trans s3⟩, s1.trans s2, s3⟩, fun p hp => ?_⟩
  obtain ⟨vs, hvs, rfl⟩ := List.mem_map.1 hp
  rw [(layersS_spec he.sorted _).2] at hvs
  obtain ⟨w, -, rfl⟩ := List.mem_map.1 hvs
  refine two_small (text_meter env m) (starts_small env.n) (four_pos hW.R : 1 ≤ Route.four env.R) ⟨by positivity, by omega⟩ ⟨l1, l2⟩ ⟨w1, w2⟩ ((BelowHalf.layer_anti he.sorted _).imp fun h => h.1) ⟨?_, fun p hp => ?_⟩ box few turned
  · unfold BelowHalf.layer
    split_ifs
    · rw [List.length_reverse]; exact (List.length_filter_le _ _).trans few
    · exact Nat.zero_le _
  · obtain ⟨⟨a1, a2⟩, a3, a4⟩ := he.cols p (BelowHalf.mem_layer.1 hp).2.1
    exact ⟨⟨a1.le, a2⟩, by rw [abs_le]; omega, by rw [abs_le]; push_cast; omega⟩

/-- **One event at a high rectangle**, at any point with a height in the grid. -/
theorem high_push {s : highW.State} (h : HighS env m k s) (hk : k + 1 ≤ m) {z : Pt} (hz : 0 < z.2 ∧ z.2 ≤ 2 * env.n) (up : Bool) : HighS env m (k + 1) (highW.edit env s z up).val := by
  have g := grid_two env.n
  have M := text_meter env m
  obtain ⟨⟨⟨l1, l2⟩, w1, w2⟩, rows⟩ := h
  simp only [highW, val_bind, val_pure, val_traverseL]
  refine ⟨⟨⟨l1, l2⟩, w1, w2⟩, fun p hp => ?_⟩
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  obtain ⟨a, b⟩ := rows q hq
  simp only [twoEv, val_bind, val_pure]
  exact ⟨event_small M hk (by rw [abs_le]; omega) (by rw [abs_le]; omega) _ a (by rw [abs_le]; omega) up,
    event_small M hk (by rw [abs_le]; push_cast; omega) (by rw [abs_le]; push_cast; omega) _ b (by simp only [turnPt]; rw [abs_le]; push_cast; omega) up⟩

end RangeLIS.PaperText.Below
