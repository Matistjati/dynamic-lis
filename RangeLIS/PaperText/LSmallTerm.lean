import RangeLIS.PaperText.LOps
import RangeLIS.PaperText.FSmallLow

/-!
# The size of the numbers in the high and low rectangles of the whole program, for any small piece

As `FSmallHigh.lean` and `FSmallLow.lean`, for `highA O`, `lowA O`: slots in steps of one, and any small piece `O` whose operations keep the sizes (`Counts`, the form of `text_meter`, `text_waves`).
`HighN`, `LowN`: a rectangle after at most `k` events.  `high_newN`, `low_newN`: the start, for points with even doubled slots.  `high_pushN`, `low_pushN`: one event at any place.  Nothing is asked of the random numbers.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below.All
open RangeLIS.Steps RangeLIS.BelowHalf RangeLIS.BelowHalf.Frame
open RangeLIS.BelowHalf.Piece (PieceOps)
open RangeLIS.BelowHalf.Route (InBox)
open RangeLIS.BelowHalf.Odds (gridN)

variable {ι γ τ ν : Type} {O : PieceOps ι γ τ ν} {env : Env} {m k : ℕ} {N : ℕ → NmO ν → Prop} {G : ℕ → VerO ι γ → Prop} {T : ℕ → TktO ι γ τ → Prop}

/-- **What is asked of a small piece**: with the conditions `N`, `G`, `T` for the version of an input, a version of the piece and a ticket after at most `k ≤ m` changes, its operations keep them, and the intervals that they return have small ends. -/
structure Counts (O : PieceOps ι γ τ ν) (env : Env) (m : ℕ) (N : ℕ → NmO ν → Prop) (G : ℕ → VerO ι γ → Prop) (T : ℕ → TktO ι γ τ → Prop) : Prop where
  meter : Route.Meter (kitE O env) (ProfS env.n) N G T (gridN env.n) (gridN env.n) m
  waves : ∀ k ≤ m, Route.Waves (kitE O env) N G T (backN env.n m) k

/-- The parameters with the last slot of the text. -/
def halfE (env : Env) : Env := { env with X := env.X / 2 }

theorem lastS_nat (env : Env) : lastS env = ((halfE env).X : ℕ) := rfl

/-- The points of an outer rectangle in the slots of the text. -/
theorem box_half (hW : env.Wide) {e : Entry} (he : Within env e) (even : ∀ z ∈ e.pts, 2 ∣ z.1) : InBox (gridN env.n) 0 (halfE env).X (e.pts.map half) ∧ (e.pts.map half).length ≤ gridN env.n ∧
    ∀ z ∈ e.pts.map half, |(2 * env.n : ℕ) + 1 - z.2| ≤ (gridN env.n : ℤ) := by
  obtain ⟨⟨a, b⟩, few, turned, -⟩ := box_of hW he
  refine ⟨⟨?_, fun z hz => ?_⟩, by rw [List.length_map]; exact few, fun z hz => ?_⟩
  · rw [List.pairwise_map]
    refine a.imp_of_mem fun {p q} hp hq h => ?_
    have a1 := even p hp; have a2 := even q hq
    change p.1 / 2 < q.1 / 2; omega
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hz
    obtain ⟨b1, b2, b3⟩ := b q hq
    refine ⟨?_, ?_, b3⟩
    · change 0 ≤ q.1 / 2; omega
    · change q.1 / 2 ≤ ((env.X / 2 : ℕ) : ℤ); push_cast; omega
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hz
    exact turned q hq

/-! ### High rectangles -/

/-- **A high rectangle after at most `k` events.** -/
def HighN (O : PieceOps ι γ τ ν) (env : Env) (N : ℕ → NmO ν → Prop) (G : ℕ → VerO ι γ → Prop) (k : ℕ) (s : (highA O).State) : Prop :=
  ((0 ≤ s.1.1 ∧ s.1.1 ≤ 2 * env.n) ∧ 0 ≤ s.1.2 ∧ s.1.2 ≤ 2 * env.n) ∧
    ∀ p ∈ s.2, RouteS (ProfS env.n) N G (gridN env.n) (gridN env.n) k p.fwd ∧ RouteS (ProfS env.n) N G (gridN env.n) (gridN env.n) k p.bwd

theorem high_newN (M : Counts O env m N G T) (hW : env.Wide) {e : Entry} (he : Within env e) (even : ∀ z ∈ e.pts, 2 ∣ z.1) : HighN O env N G 0 ((highA O).build env e).val := by
  have x := hW.X
  obtain ⟨-, -, -, ⟨l1, l2⟩, w1, w2⟩ := box_of hW he
  obtain ⟨box, few, turned⟩ := box_half hW he even
  have g := grid_two env.n
  simp only [highA, val_bind, val_pure, val_traverseL, val_mapL]
  obtain ⟨s1, s2, s3⟩ := he.span
  refine ⟨⟨⟨s1, s2.trans s3⟩, s1.trans s2, s3⟩, fun p hp => ?_⟩
  obtain ⟨vs, hvs, rfl⟩ := List.mem_map.1 hp
  rw [(layersS_spec he.sorted _).2] at hvs
  obtain ⟨w, -, rfl⟩ := List.mem_map.1 hvs
  have sub : ∀ p ∈ BelowHalf.layer env.B (DynLIS.lis (e.pts.map Prod.snd)) e.pts (1 + w % DynLIS.lis (e.pts.map Prod.snd)), p ∈ e.pts := fun p hp => (BelowHalf.mem_layer.1 hp).2.1
  rw [layerA, val_bind, val_mapL]
  refine two_small M.meter (starts_small env.n) (four_pos hW.R : 1 ≤ Route.four env.R) ⟨by unfold lastS; positivity, ?_⟩ ⟨l1, l2⟩ ⟨w1, w2⟩ ?_ ⟨?_, fun p hp => ?_⟩ box few turned
  · unfold lastS; push_cast; omega
  · rw [List.pairwise_map]
    refine (BelowHalf.layer_anti he.sorted _).imp_of_mem fun {p q} hp hq h => ?_
    have a1 := even p (sub p hp); have a2 := even q (sub q hq); have h := h.1
    change q.1 / 2 < p.1 / 2; omega
  · rw [List.length_map]
    unfold BelowHalf.layer
    split_ifs
    · rw [List.length_reverse]; exact (List.length_filter_le _ _).trans (by simpa using few)
    · exact Nat.zero_le _
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := he.cols q (sub q hq)
    exact ⟨⟨by change 0 ≤ q.1 / 2; omega, by change q.1 / 2 ≤ lastS env; unfold lastS; push_cast; omega⟩, by change |q.2| ≤ _; rw [abs_le]; omega, by change |_ - q.2| ≤ _; rw [abs_le]; push_cast; omega⟩

theorem high_pushN (M : Counts O env m N G T) {s : (highA O).State} (h : HighN O env N G k s) (hk : k + 1 ≤ m) {z : Pt} (hz : 0 < z.2 ∧ z.2 ≤ 2 * env.n) (up : Bool) : HighN O env N G (k + 1) ((highA O).edit env s z up).val := by
  have g := grid_two env.n
  obtain ⟨⟨⟨l1, l2⟩, w1, w2⟩, rows⟩ := h
  simp only [highA, val_bind, val_pure, val_traverseL]
  refine ⟨⟨⟨l1, l2⟩, w1, w2⟩, fun p hp => ?_⟩
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  obtain ⟨a, b⟩ := rows q hq
  simp only [twoEv, val_bind, val_pure]
  exact ⟨event_small M.meter hk (by rw [abs_le]; omega) (by rw [abs_le]; omega) _ a (by change |z.2| ≤ _; rw [abs_le]; omega) up,
    event_small M.meter hk (by rw [abs_le]; push_cast; omega) (by rw [abs_le]; push_cast; omega) _ b (by simp only [turnPt, half]; rw [abs_le]; push_cast; omega) up⟩

theorem HighN.more (M : Counts O env m N G T) {k' : ℕ} (h : k ≤ k') {s : (highA O).State} (hs : HighN O env N G k s) : HighN O env N G k' s :=
  ⟨hs.1, fun p hp => ⟨(hs.2 p hp).1.more M.meter h, (hs.2 p hp).2.more M.meter h⟩⟩

/-! ### Low rectangles -/

/-- **A low rectangle after at most `k` events**: both routes, the saved states and the log. -/
def LowN (O : PieceOps ι γ τ ν) (env : Env) (m : ℕ) (N : ℕ → NmO ν → Prop) (G : ℕ → VerO ι γ → Prop) (T : ℕ → TktO ι γ τ → Prop) (k : ℕ) (s : (lowA O).State) : Prop :=
  DataS (halfE env) s.1 ∧ RunsG (halfE env) (ProfS env.n) N G T m k s.2

theorem topN {r : Twin} (hk : k ≤ m) (h : ProfS env.n k r) (t : ℤ) : ((kitE O env).rd r t).val.toNat ≤ twinN env.n + m := by
  have := (abs_le.1 (profs_rd h t)).2
  change (r.rd t).val.toNat ≤ _
  omega

theorem low_pushN (M : Counts O env m N G T) {s : (lowA O).State} (h : LowN O env m N G T k s) (hk : k + 1 ≤ m) {z : Pt} (hx : |z.1| ≤ gridN env.n) (hz : 0 < z.2 ∧ z.2 ≤ 2 * env.n) (up : Bool) :
    LowN O env m N G T (k + 1) ((lowA O).edit env s z up).val := by
  have half1 : |(half z).1| ≤ (gridN env.n : ℤ) := by rw [abs_le] at *; change _ ≤ z.1 / 2 ∧ z.1 / 2 ≤ _; omega
  have := event_low (env := halfE env) M.meter (fun hk h t => topN hk h t) h.1 h.2 (M.waves k (by omega)) hk half1 (z := half z) hz up
  simp only [lowA, val_bind, val_pure]
  exact ⟨h.1, this⟩

theorem low_newN (M : Counts O env m N G T) (hW : env.Wide) {e : Entry} (he : Within env e) (even : ∀ z ∈ e.pts, 2 ∣ z.1) (hv : 0 ≤ e.term.v ∧ e.term.v ≤ 2 * env.n) : LowN O env m N G T 0 ((lowA O).build env e).val := by
  have x := hW.X
  have hW' : (halfE env).Wide := ⟨by change env.X / 2 + 1 ≤ gridN env.n; omega, hW.R⟩
  obtain ⟨box, few, turned⟩ := box_half hW he even
  obtain ⟨s1, s2, s3⟩ := he.span
  have hD := data_first hW' ⟨s1, s2.trans s3⟩ hv ⟨s1.trans s2, s3⟩ env.R
  have := start_small (env := halfE env) M.meter (fun hk h t => topN hk h t) (starts_small env.n) (by exact_mod_cast hW'.X) hD box few turned
  have e1 : ((lowA O).build env e).val = (lowT (kitE O env) (staticT (gridN env.n)) env.R (Route.four env.R) (env.R * env.R * env.R) (lastS env) ((2 * env.n : ℕ) : ℤ) e.term.l e.term.v e.term.w (e.pts.map half)).val := by
    simp only [lowA, val_bind, val_mapL]
  rw [e1, lowT_val]
  exact ⟨hD, this⟩

theorem LowN.more (M : Counts O env m N G T) {k' : ℕ} (h : k ≤ k') {s : (lowA O).State} (hs : LowN O env m N G T k s) : LowN O env m N G T k' s :=
  ⟨hs.1, RunsG.more (env := halfE env) M.meter h hs.2⟩

end RangeLIS.PaperText.Below.All
