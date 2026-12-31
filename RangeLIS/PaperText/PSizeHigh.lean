import RangeLIS.PaperText.PSizeWords
import RangeLIS.PaperText.PSize
import RangeLIS.PaperText.VHighText

/-!
# The sizes of all stored numbers of a high rectangle with a free `S`

`highText = highV smallT pickT` (`VHighText.lean`): the box with the period, and for each layer its two routes and its selector.

* `sideV_small`, `pairV_small`: a new route with the division of `VDivide.lean`, and both routes of a layer (as `side_small`, `two_small`, with `pairV`).
* `LegsU n k`: the array of the pivots with their two profiles.  `legs_small`: it comes from two routes.
* **`HighU O env N G k s`**: a high rectangle after at most `k` events.  `high_newU`, `high_pushU`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.PaperText.Below.Trade
open RangeLIS.Steps RangeLIS.BelowHalf RangeLIS.BelowHalf.Frame RangeLIS.PaperText.Below.All
open RangeLIS.BelowHalf.Piece (PieceOps)
open RangeLIS.BelowHalf.Route (Kit Start InBox Meter turn_box turnS turnS_spec back back_spec)
open RangeLIS.BelowHalf.Odds (gridN)

/-! ### The division -/

section slab
variable {P X : ℤ} {L : ℤ × ℤ}

theorem tree_slab : ∀ {f : ℕ} {a b s : ℤ}, 0 ≤ a → a ≤ b → b ≤ X → L ∈ treeV f a b s → SlabIn X L
  | 0, a, b, s, h0, h1, h2, h => by rw [List.mem_singleton.1 h]; exact ⟨h0, h1, h2⟩
  | f + 1, a, b, s, h0, h1, h2, h => by
    unfold treeV at h
    split_ifs at h
    · rw [List.mem_singleton.1 h]; exact ⟨h0, h1, h2⟩
    · exact tree_slab (by omega) (by omega) h2 h
    · rcases List.mem_append.1 h with h | h
      · exact tree_slab h0 (by omega) (by omega) h
      · rw [List.mem_singleton.1 h]; exact ⟨by dsimp only; omega, by dsimp only; omega, h2⟩

theorem mains_slab (hP : 0 < P) : ∀ {k : ℕ} {a : ℤ}, 0 ≤ a → L ∈ mainsV P X k a → SlabIn X L
  | 0, _, _, h => absurd h List.not_mem_nil
  | k + 1, a, h0, h => by
    unfold mainsV at h
    split_ifs at h with c
    · rcases List.mem_cons.1 h with rfl | h
      · exact ⟨h0, by dsimp only; omega, by dsimp only; omega⟩
      · exact mains_slab hP (by omega) h
    · exact absurd h List.not_mem_nil

/-- The pieces of a path are between `0` and `X`. -/
theorem path_slab (hP : 0 < P) {f k : ℕ} {s : ℤ} (h0 : 0 ≤ s) (h : L ∈ pathV f k P X s) : SlabIn X L := by
  have l1 := leftV_spec (s := s) hP
  have l0 : 0 ≤ leftV P s := mul_nonneg hP.le (Int.ediv_nonneg h0 hP.le)
  unfold pathV at h
  split_ifs at h with c
  · rcases List.mem_append.1 h with h | h
    · exact tree_slab l0 (by omega) (by omega) h
    · exact mains_slab hP (by omega) h
  · exact absurd h List.not_mem_nil

end slab

/-! ### A new route -/

section routes
variable {ρ γ τ ν σ : Type} {K : Kit ρ γ τ ν} {P : ℕ → ρ → Prop} {N : ℕ → ν → Prop} {G : ℕ → γ → Prop} {T : ℕ → τ → Prop} {H : ℤ} {r₀ m : ℕ} {W : Start σ ρ}

/-- **The birth of a route from its sources**, for any sources between `0` and `X` and any points. -/
theorem sideV_small (M : Meter K P N G T H r₀ m) (hW : StartS P H r₀ W) {f k S : ℕ} (hS : 1 ≤ S) {X lo hi b : ℤ} (hX : 0 ≤ X ∧ X ≤ H) (hk : X ≤ k * ((S * S : ℕ) : ℤ)) (hlo : |lo| ≤ H) (hhi : |hi| ≤ H) {vs : List Pt}
    (hv : vs.length ≤ r₀ ∧ ∀ v ∈ vs, (0 ≤ v.1 ∧ v.1 ≤ X) ∧ |v.2| ≤ H) {Z : List Pt} (hZ : InBox H 0 b Z) (hb : b ≤ H) (hl : Z.length ≤ r₀) : RouteS P N G H r₀ 0 (sideV K W f k S lo hi X vs Z).val := by
  have hP : (0 : ℤ) < ((S * S : ℕ) : ℤ) := by have := Nat.mul_pos hS hS; exact_mod_cast this
  have hA : ∀ s ∈ vs.map Prod.fst, 0 ≤ s ∧ s ≤ X := fun s hs => by obtain ⟨v, h, rfl⟩ := List.mem_map.1 hs; exact (hv.2 v h).1
  obtain ⟨d, -⟩ := divideV_spec (f := f) hP hk hA hX.1
  obtain ⟨n1, -⟩ := numT_spec 0 vs
  simp only [sideV, val_bind, val_mapL, val_toArrayL, n1]
  refine build_small M hW _ hX hlo hhi (fun L h => ?_) ⟨by simpa using hv.1, fun v h => ?_⟩ hZ hb hl
  · obtain ⟨s, h1, h2⟩ := (d.mem L).1 h
    exact path_slab hP (hA s h1).1 h2
  · obtain ⟨⟨u, i⟩, hu, rfl⟩ := List.mem_map.1 h
    have i1 := List.snd_lt_of_mem_zipIdx hu
    obtain ⟨a, b⟩ := hv.2 u (List.fst_mem_of_mem_zipIdx hu)
    exact ⟨by dsimp only [Prod.swap]; have := hv.1; omega, by dsimp only [Prod.swap]; rw [abs_le]; omega, b⟩

/-- **Both routes of a layer.** -/
theorem pairV_small (M : Meter K P N G T H r₀ m) (hW : StartS P H r₀ W) {f k S : ℕ} (hS : 1 ≤ S) {Y l w X : ℤ} (hX : 0 ≤ X ∧ X + 1 ≤ H) (hk : X ≤ k * ((S * S : ℕ) : ℤ)) (hl : |l| ≤ H ∧ |Y - l| ≤ H) (hw : |w| ≤ H ∧ |Y - w| ≤ H) {vs : List Pt}
    (hv : vs.length ≤ r₀ ∧ ∀ v ∈ vs, (0 ≤ v.1 ∧ v.1 ≤ X) ∧ |v.2| ≤ H ∧ |Y - v.2| ≤ H) {Z : List Pt} (hZ : InBox H 0 X Z) (few : Z.length ≤ r₀) (turned : ∀ z ∈ Z, |Y + 1 - z.2| ≤ H) :
    RouteS P N G H r₀ 0 (All.pairV K W f k S Y l w X vs Z).val.fwd ∧ RouteS P N G H r₀ 0 (All.pairV K W f k S Y l w X vs Z).val.bwd := by
  have hX' : 0 ≤ X ∧ X ≤ H := ⟨hX.1, by omega⟩
  simp only [All.pairV, val_bind, val_mapL, val_pure]
  refine ⟨sideV_small M hW hS hX' hk hl.1 hw.1 ⟨hv.1, fun p hp => ⟨(hv.2 p hp).1, (hv.2 p hp).2.1⟩⟩ hZ hX'.2 few, ?_⟩
  refine sideV_small M hW hS hX' hk hw.2 hl.2 ⟨?_, fun p hp => ?_⟩ (turn_box (X := X) (Y := Y) hZ turned) hX.2 ?_
  · rw [(back_spec _ _).1, List.append_nil, List.length_reverse, List.length_map]; exact hv.1
  · rw [(back_spec _ _).1, List.append_nil, List.mem_reverse] at hp
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hp
    obtain ⟨⟨a1, a2⟩, -, a4⟩ := hv.2 u hu
    simp only [turnV]; exact ⟨by omega, a4⟩
  · rw [(turnS_spec _ _ _).1]; simpa [BelowHalf.turn] using few

/-- The pivots with their two profiles, from the ends of the lines. -/
theorem zip_small {k : ℕ} : ∀ ls bs : List (TLine ρ γ ν), (∀ l ∈ ls, LineS P N G H r₀ k l) → (∀ l ∈ bs, LineS P N G H r₀ k l) → ∀ t ∈ (zipT ls bs).val, |t.height| ≤ H ∧ P k t.first ∧ P k t.second
  | [], _, _, _, t, h => by simp [zipT] at h
  | _ :: _, [], _, _, t, h => by simp [zipT] at h
  | l :: ls, b :: bs, h1, h2, t, h => by
    simp only [zipT, val_bind, val_pure, List.mem_cons] at h
    rcases h with rfl | h
    · have a := h1 l List.mem_cons_self; have c := h2 b List.mem_cons_self
      exact ⟨a.2.1.2, c.2.2.2, a.2.2.2⟩
    · exact zip_small ls bs (fun l h => h1 l (List.mem_cons_of_mem _ h)) (fun l h => h2 l (List.mem_cons_of_mem _ h)) t h

theorem legs_small {k : ℕ} {p : TPair ρ γ ν} (h1 : RouteS P N G H r₀ k p.fwd) (h2 : RouteS P N G H r₀ k p.bwd) : ∀ t ∈ (legsT p).val, |t.height| ≤ H ∧ P k t.first ∧ P k t.second := by
  intro t ht
  simp only [legsT, val_bind, val_toArrayL, List.mem_toArray, (back_spec p.bwd.lines []).1, List.append_nil] at ht
  exact zip_small _ _ h1.lines (fun l h => h2.lines l (List.mem_reverse.1 h)) t ht

end routes

/-! ### High rectangles -/

/-- The legs of a layer: the pivots with their two profiles, after at most `k` changes. -/
def LegsU (n k : ℕ) (a : Array (TPivot Twin)) : Prop := ∀ t ∈ a, |t.height| ≤ (gridN n : ℤ) ∧ ProfS n k t.first ∧ ProfS n k t.second

theorem LegsU.more {n k k' : ℕ} (h : k ≤ k') {a : Array (TPivot Twin)} (ha : LegsU n k a) : LegsU n k' a := fun t ht => ⟨(ha t ht).1, (ha t ht).2.1.more h, (ha t ht).2.2.more h⟩

variable {ι γ τ ν : Type} {O : PieceOps ι γ τ ν} {env : Env} {m k : ℕ} {N : ℕ → NmO ν → Prop} {G : ℕ → VerO ι γ → Prop} {T : ℕ → TktO ι γ τ → Prop}

/-- What is used of the parameters. -/
structure Scale (env : Env) : Prop where
  wide : env.Wide
  scale : env.R ≤ env.n
  cover : lastS env ≤ (12 * sizeR env.n env.R : ℕ) * ((env.R * env.R : ℕ) : ℤ)

/-- **A high rectangle after at most `k` events**: the box, and for each layer both routes and the selector. -/
structure HighU (O : PieceOps ι γ τ ν) (env : Env) (N : ℕ → NmO ν → Prop) (G : ℕ → VerO ι γ → Prop) (k : ℕ) (s : (highV O (pickT (σ := Array (TPivot Twin)))).State) : Prop where
  box : Pick.BoxIn (coordN env.n) s.1
  ends : (0 ≤ s.1.x1 ∧ s.1.x1 ≤ 2 * env.n) ∧ 0 ≤ s.1.z2 ∧ s.1.z2 ≤ 2 * env.n
  rows : ∀ p ∈ s.2, (RouteS (ProfS env.n) N G (gridN env.n) (gridN env.n) k p.1.fwd ∧ RouteS (ProfS env.n) N G (gridN env.n) (gridN env.n) k p.1.bwd) ∧ Pick.Kept (coordN env.n) s.1 (LegsU env.n k) p.2

/-- **The birth**, for any random numbers. -/
theorem high_newU (M : CountsU O env m N G T) (hE : Scale env) {e : Entry} (he : Seated env e) (even : ∀ z ∈ e.pts, 2 ∣ z.1) : HighU O env N G 0 ((highV O (pickT (σ := Array (TPivot Twin)))).build env e).val := by
  have hW := hE.wide
  have x := hW.X; have r1 := hW.R; have r2 := hE.scale
  obtain ⟨-, -, -, ⟨l1, l2⟩, w1, w2⟩ := box_of hW he.within
  obtain ⟨box, few, turned⟩ := box_half hW he.within even
  have g := grid_two env.n
  have co := Words.coord_ge env.n
  obtain ⟨s1, s2, s3⟩ := he.within.span
  obtain ⟨⟨h1, h2⟩, v1, v2⟩ := he.mid
  have hf := he.few
  have g' : gridN env.n = 64 * (env.n + 2) := rfl
  simp only [highV, val_bind, val_pure, val_traverseL, val_mapL]
  rw [(layersS_spec he.within.sorted _).1]
  set Λ := DynLIS.lis (e.pts.map Prod.snd) with hΛ
  have L1 : Λ ≤ e.pts.length := by rw [hΛ]; exact (DynLIS.lis_le_length _).trans (by rw [List.length_map])
  have D1 : perV env.R Λ ≤ Λ + (env.R - 1) := Nat.div_le_self _ _
  set f := (SqrtIndel.digitsS (gridN env.n + 2)).val
  have hq : Pick.BoxIn (coordN env.n) ⟨e.term.l, e.term.h, e.term.v, e.term.w, perV env.R Λ, gridN env.n⟩ :=
    ⟨by rw [abs_le]; dsimp only; omega, by rw [abs_le]; dsimp only; omega, by rw [abs_le]; dsimp only; omega, by rw [abs_le]; dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
  refine ⟨hq, ⟨⟨s1, s2.trans s3⟩, s1.trans s2, s3⟩, fun p hp => ?_⟩
  obtain ⟨vs, hvs, rfl⟩ := List.mem_map.1 hp
  rw [(layersS_spec he.within.sorted _).2] at hvs
  obtain ⟨w, -, rfl⟩ := List.mem_map.1 hvs
  have sub : ∀ p ∈ BelowHalf.layer env.B Λ e.pts (1 + w % Λ), p ∈ e.pts := fun p hp => (BelowHalf.mem_layer.1 hp).2.1
  have len : (BelowHalf.layer env.B Λ e.pts (1 + w % Λ)).length ≤ e.pts.length := by
    unfold BelowHalf.layer
    split_ifs
    · rw [List.length_reverse]; exact List.length_filter_le _ _
    · exact Nat.zero_le _
  generalize BelowHalf.layer env.B Λ e.pts (1 + w % Λ) = vs at sub len ⊢
  have hv : (vs.map All.half).length ≤ gridN env.n ∧ ∀ v ∈ vs.map All.half, (0 ≤ v.1 ∧ v.1 ≤ lastS env) ∧ |v.2| ≤ (gridN env.n : ℤ) ∧ |((2 * env.n : ℕ) : ℤ) - v.2| ≤ (gridN env.n : ℤ) := by
    refine ⟨by rw [List.length_map]; omega, fun p hp => ?_⟩
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := he.within.cols q (sub q hq)
    exact ⟨⟨by change 0 ≤ q.1 / 2; omega, by change q.1 / 2 ≤ lastS env; unfold lastS; push_cast; omega⟩, by change |q.2| ≤ _; rw [abs_le]; omega, by change |_ - q.2| ≤ _; rw [abs_le]; push_cast; omega⟩
  have two := pairV_small (f := f) M.meter (starts_small env.n) r1 (Y := ((2 * env.n : ℕ) : ℤ)) ⟨by unfold lastS; positivity, by unfold lastS; push_cast; omega⟩ hE.cover ⟨l1, l2⟩ ⟨w1, w2⟩ hv box few turned
  simp only [layerV, val_bind, val_mapL, val_pure]
  refine ⟨two, Pick.kept_build hq _ ?_ (fun p hp => ((hv.2 p hp).2.1).trans (by omega)) (legs_small two.1 two.2)⟩
  have := hv.1; omega

/-- **One event**, at any point with a height in the grid. -/
theorem high_pushU (M : CountsU O env m N G T) {s : (highV O (pickT (σ := Array (TPivot Twin)))).State} (h : HighU O env N G k s) (hk : k + 1 ≤ m) {z : Pt} (hz : 0 < z.2 ∧ z.2 ≤ 2 * env.n) (up : Bool) :
    HighU O env N G (k + 1) ((highV O (pickT (σ := Array (TPivot Twin)))).edit env s z up).val := by
  have g := grid_two env.n
  obtain ⟨hq, ⟨⟨l1, l2⟩, w1, w2⟩, rows⟩ := h
  simp only [highV, val_bind, val_pure, val_traverseL]
  refine ⟨hq, ⟨⟨l1, l2⟩, w1, w2⟩, fun p hp => ?_⟩
  obtain ⟨q, hq', rfl⟩ := List.mem_map.1 hp
  obtain ⟨⟨a, b⟩, c⟩ := rows q hq'
  have a' := event_small M.meter hk (lo := s.1.x1) (hi := s.1.z2) (by rw [abs_le]; omega) (by rw [abs_le]; omega) env.R a (z := All.half z) (by change |z.2| ≤ _; rw [abs_le]; omega) up
  have b' := event_small M.meter hk (lo := ((2 * env.n : ℕ) : ℤ) - s.1.z2) (hi := ((2 * env.n : ℕ) : ℤ) - s.1.x1) (by rw [abs_le]; push_cast; omega) (by rw [abs_le]; push_cast; omega) env.R b
    (z := turnPt (lastS env) ((2 * env.n : ℕ) : ℤ) (All.half z)) (by simp only [turnPt, All.half]; rw [abs_le]; push_cast; omega) up
  simp only [eventV, twoEvV, val_bind, val_pure]
  exact ⟨⟨a', b'⟩, Pick.kept_event hq _ (c.mono fun _ h => h.more (Nat.le_succ k)) (legs_small a' b') _⟩

end RangeLIS.PaperText.Below.Trade
