import RangeLIS.Curve.PNest
import RangeLIS.Curve.CLife

/-!
# D3, D4: sums over all groups of one flank

**Paper:** `lem:division`, `lem:high-step`.

| text | here |
|---|---|
| (27), "Each initial point and event is counted a bounded number of times"; D6, "disjoint slot ranges at each starting-tree depth in each layer" | `Nest.Ok.slabs`: for every superadditive function of slabs the sum over the roles is at most the depth times the value of the whole slab |
| points at the birth, events until a date | `pops_add`, `locs_add` |
| "Use both orientations" | `loc_turn`, `pop_turn`: the turned place has as many points and events |
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Pass

open RangeLIS.Curve.Net (Role)

/-- A function of slabs `(x, y]` that is at least the sum over two consecutive parts. -/
def Slabs (μ : ℤ → ℤ → ℕ) : Prop := ∀ x y z, x ≤ y → y ≤ z → μ x y + μ y z ≤ μ x z

theorem Slabs.mono {μ : ℤ → ℤ → ℕ} (h : Slabs μ) {x x' y' y : ℤ} (h1 : x ≤ x') (h2 : x' ≤ y') (h3 : y' ≤ y) : μ x' y' ≤ μ x y := by
  have a := h x x' y h1 (h2.trans h3)
  have b := h x' y' y h2 h3
  omega

/-- Consecutive slabs. -/
theorem Slabs.row {μ : ℤ → ℤ → ℕ} (h : Slabs μ) {cut : ℕ → ℤ} : ∀ g : ℕ, (∀ k < g, cut k ≤ cut (k + 1)) → ∑ k ∈ Finset.range g, μ (cut k) (cut (k + 1)) ≤ μ (cut 0) (cut g)
  | 0, _ => by simp
  | g + 1, hc => by
    rw [Finset.sum_range_succ]
    have h1 := h.row g fun k hk => hc k (by omega)
    have h2 := h _ _ _ (up_all (c := cut) hc (Nat.zero_le g) (by omega)) (hc g (Nat.lt_succ_self g))
    omega

/-- The slabs of the starting children. -/
theorem Slabs.kids {μ : ℤ → ℤ → ℕ} (h : Slabs μ) {w : ℤ} {cut : ℕ → ℤ} : ∀ g : ℕ, w ≤ cut 0 → (∀ k < g, cut k ≤ cut (k + 1)) → ∑ k ∈ Finset.range (g + 1), μ (west w cut k) (cut k) ≤ μ w (cut g)
  | 0, _, _ => by rw [Finset.sum_range_one]; exact le_rfl
  | g + 1, h0, hc => by
    rw [Finset.sum_range_succ]
    have h1 := h.kids g h0 fun k hk => hc k (by omega)
    have h2 := h _ _ _ (h0.trans (up_all (c := cut) hc (Nat.zero_le g) (by omega))) (hc g (Nat.lt_succ_self g))
    exact (Nat.add_le_add_right h1 _).trans h2

/-- **"Each initial point and event is counted a bounded number of times"**: once for each row on a branch. -/
theorem Nest.Ok.slabs {W : Field} {μ : ℤ → ℤ → ℕ} (hμ : Slabs μ) : ∀ {h : ℕ} {N : Nest h} {w y lo hi : ℤ}, N.Ok W w y lo hi → (N.roles.map fun r => μ r.x r.y).sum ≤ h * μ w y
  | _, zero, _, _, _, _, _ => Nat.zero_le _
  | h + 1, row w' g cut a n₁ id kid, w, y, lo, hi, hN => by
    have C := Nest.Ok.cuts hN
    obtain ⟨⟨-, rfl, -⟩, -, h2⟩ := hN
    have e := Nest.allow_row (PG := fun r => μ r.x r.y) (w' := w') (g := g) (cut := cut) (a := a) (n₁ := n₁) (id := id) (kid := kid)
    unfold Nest.allow at e
    rw [e]
    have a1 : ∑ k ∈ Finset.range g, μ (cut k) (cut (k + 1)) ≤ μ w (cut g) := (hμ.row g C.cuts).trans (hμ.mono C.first (up_all (c := cut) C.cuts (Nat.zero_le g) le_rfl) le_rfl)
    have a2 : ∑ k ∈ Finset.range (g + 1), ((kid k).roles.map fun r => μ r.x r.y).sum ≤ h * μ w (cut g) := by
      calc _ ≤ ∑ k ∈ Finset.range (g + 1), h * μ (west w cut k) (cut k) := Finset.sum_le_sum fun k hk => Nest.Ok.slabs hμ (h2 k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)))
        _ = h * ∑ k ∈ Finset.range (g + 1), μ (west w cut k) (cut k) := (Finset.mul_sum _ _ _).symm
        _ ≤ _ := Nat.mul_le_mul_left _ (hμ.kids g C.first C.cuts)
    calc _ ≤ μ w (cut g) + h * μ w (cut g) := Nat.add_le_add a1 a2
      _ = _ := by ring

end RangeLIS.Curve.Pass

namespace RangeLIS.Curve.Ind

open RangeLIS.PaperText.Below
open RangeLIS.Curve.Pass (Slabs)

variable (W : Truth) (g : Bool) (d e : ℤ) (D₀ D : ℕ)

/-- The points of slabs. -/
theorem pops_add : Slabs fun x y => ((⟨g, x, y, d, e, D₀⟩ : Place).pop W D).card := by
  intro x y z h1 h2
  show ((⟨g, x, y, d, e, D₀⟩ : Place).pop W D).card + ((⟨g, y, z, d, e, D₀⟩ : Place).pop W D).card ≤ ((⟨g, x, z, d, e, D₀⟩ : Place).pop W D).card
  rw [← Finset.card_union_of_disjoint]
  · refine Finset.card_le_card fun c hc => ?_
    rcases Finset.mem_union.1 hc with hc | hc
    · obtain ⟨a, ⟨b1, b2⟩, b3⟩ := Finset.mem_filter.1 hc
      exact Finset.mem_filter.2 ⟨a, ⟨b1, b2.trans h2⟩, b3⟩
    · obtain ⟨a, ⟨b1, b2⟩, b3⟩ := Finset.mem_filter.1 hc
      exact Finset.mem_filter.2 ⟨a, ⟨lt_of_le_of_lt h1 b1, b2⟩, b3⟩
  · refine Finset.disjoint_left.2 fun c hc hc' => ?_
    have a := (Finset.mem_filter.1 hc).2.1.2
    have b := (Finset.mem_filter.1 hc').2.1.1
    exact absurd b (not_lt.2 a)

/-- The events of slabs. -/
theorem locs_add : Slabs fun x y => (⟨g, x, y, d, e, D₀⟩ : Place).loc W D := by
  intro x y z h1 h2
  show (⟨g, x, y, d, e, D₀⟩ : Place).loc W D + (⟨g, y, z, d, e, D₀⟩ : Place).loc W D ≤ (⟨g, x, z, d, e, D₀⟩ : Place).loc W D
  unfold Place.loc Place.own
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  refine Pass.countP_two _ _ _ (fun v q => ?_) (fun v q => ?_) (fun v q q' => ?_) _
  · rw [decide_eq_true_eq] at q ⊢; exact ⟨q.1, q.2.1.trans h2, q.2.2⟩
  · rw [decide_eq_true_eq] at q ⊢; exact ⟨lt_of_le_of_lt h1 q.1, q.2⟩
  · rw [decide_eq_true_eq] at q q'; exact absurd q'.1 (not_lt.2 q.2.1)

variable {W} {I : Place} {D}

theorem turn_turnEv (v : Ev) : (v.turn W.X W.n).turn W.X W.n = v := by
  unfold Ev.turn; rw [turnPt_turnPt]

/-- The events of the turned grid. -/
theorem evs_turn (b : Bool) (u t : ℕ) : evsAt W.X W.n W.es (!b) u t = (evsAt W.X W.n W.es b u t).map (Ev.turn W.X W.n) := by
  unfold evsAt
  cases b
  · simp
  · have : Ev.turn (W.X : ℤ) W.n ∘ Ev.turn (W.X : ℤ) W.n = id := funext fun v => turn_turnEv v
    simp [this]

theorem file_turn (b : Bool) (t : ℕ) : ptsAt W.X W.n W.P W.es (!b) t = RangeLIS.PaperText.Below.turn W.X W.n (ptsAt W.X W.n W.P W.es b t) := by
  unfold ptsAt
  cases b
  · simp
  · simp [turn_turn]

/-- **The turned place has the same clock.** -/
theorem loc_turn : (I.turn W).loc W D = I.loc W D := by
  unfold Place.loc Place.own
  show ((evsAt W.X W.n W.es (!I.g) I.D₀ D).filter _).length = _
  rw [evs_turn, List.filter_map, List.length_map, ← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  refine List.countP_congr fun v _ => ?_
  show decide (Ev.InBox _ _ _ _ (v.turn W.X W.n)) = true ↔ _
  rw [decide_eq_true_eq, decide_eq_true_eq]
  unfold Ev.InBox Ev.turn turnPt Place.turn
  simp only; omega

/-- **The turned place has as many points.** -/
theorem pop_turn : ((I.turn W).pop W D).card = (I.pop W D).card := by
  refine (Finset.card_bij (fun c _ => turnPt W.X W.n c) (fun c hc => ?_) (fun a _ b _ h => turnPt_inj h) fun c hc => ?_).symm
  · obtain ⟨a, b⟩ := Finset.mem_filter.1 hc
    refine Finset.mem_filter.2 ⟨?_, ?_⟩
    · show _ ∈ ptsAt W.X W.n W.P W.es (!I.g) D
      rw [file_turn]; exact mem_turn.2 a
    · unfold turnPt Place.turn; simp only; omega
  · obtain ⟨a, b⟩ := Finset.mem_filter.1 hc
    refine ⟨turnPt W.X W.n c, Finset.mem_filter.2 ⟨?_, ?_⟩, turnPt_turnPt c⟩
    · change c ∈ ptsAt W.X W.n W.P W.es (!I.g) D at a
      rw [file_turn, ← turnPt_turnPt (X := W.X) (n := W.n) c, mem_turn] at a; exact a
    · unfold Place.turn at b; unfold turnPt; simp only at b ⊢; omega

end RangeLIS.Curve.Ind
