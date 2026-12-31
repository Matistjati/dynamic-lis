module

public import RangeLIS.BelowHalf.ReplayDefs
public import RangeLIS.BelowHalf.ReplayLog
public import RangeLIS.BelowHalf.RouteAge

/-!
# Part 9: the invariant of an outer low term

`qOf X c Z t = H(min(t, c), c)` for the points `Z` of the span; `lowTurn` are the points of height at most `c` on the reflected grid. `Low.Is`: both families are right for the present points;
the log leads from the moment `M₀` of the last capture to the present one; the saved strands are right for `M₀`; no piece of `fwd` can reach the age `T` before the next capture, so
**no ticket of the log crosses a new installation**.

* `qOf_turn`, `qOf_turned`: the last vector of the reflected family is `q`, and its change is that of `q`.
* **`Low.ask_spec`**: `ask i j = H(i, j)` for all `l ≤ i ≤ c ≤ j ≤ w`, with one replay of the log.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Route

open Steps WaveLIS
open Piece (Turns)
open DynLIS.CubeOuter (lg)

variable {ρ γ τ ν σ : Type} {K : Kit ρ γ τ ν} {V : KitInv ρ γ τ ν} {cov : Frame → List Point → List Point → Prop} {n T D κ : ℕ}
  {X Y l c w : ℤ} {N N' M M' : Past} {𝓕 𝓕' : Set Frame} {Z Z' : List Point} {z : Point} {up : Bool}

/-! ### The function `q` -/

/-- `q(t) = H(min(t, c), c)` for the points `Z`. -/
def qOf (X c : ℤ) (Z : List Point) (t : ℤ) : ℤ := strip Z 0 X (min t c) c

/-- The points in the span up to height `c`, reflected. -/
def lowTurn (X Y l c : ℤ) (Z : List Point) : List Point := turn X Y ((Frame.mk 0 X l c).box Z)

theorem qOf_falls (hZ : Sorted Z) (X c a b : ℤ) : Falls (qOf X c Z) a b := fun _ _ _ h _ => strip_anti hZ 0 X (min_le_min_right c h) c

theorem qOf_zero (Z : List Point) (X : ℤ) {c t : ℤ} (h : c ≤ t) : qOf X c Z t = 0 := by
  rw [qOf, min_eq_right h]; exact strip_flat Z 0 X (Or.inl le_rfl)

/-- The reflected vector from `(0, Y - c)` is `q`. -/
theorem qOf_turn (Z : List Point) (X Y : ℤ) {l c t : ℤ} (h1 : l ≤ t) (h2 : t ≤ c) : strip (lowTurn X Y l c Z) 0 X (Y - c) (Y - t) = qOf X c Z t := by
  have h := score_turn X Y ((Frame.mk 0 X l c).box Z) (0, t) (X, c)
  simp only [turnV, sub_self, sub_zero] at h
  rw [qOf, min_eq_left h2, strip, lowTurn, h]
  exact strip_box ⟨0, X, l, c⟩ Z h1 le_rfl

/-- A change of the reflected vector as a change of `q`. -/
theorem qOf_turned {e : Wave} (he : ∀ j, Y - c ≤ j → j ≤ Y - l → strip (lowTurn X Y l c Z') 0 X (Y - c) j = strip (lowTurn X Y l c Z) 0 X (Y - c) j + e.at j)
    {t : ℤ} (h1 : l ≤ t) : qOf X c Z' t = qOf X c Z t + (Low.turnW Y l c e).at t := by
  by_cases h2 : t ≤ c
  · rw [← qOf_turn Z' X Y h1 h2, ← qOf_turn Z X Y h1 h2, he _ (by omega) (by omega)]
    congr 1
    simp only [Wave.at, Low.turnW]
    congr 1
    rw [eq_iff_iff]; omega
  · rw [qOf_zero _ _ (by omega), qOf_zero _ _ (by omega), Wave.at, if_neg (by simp only [Low.turnW]; omega)]; rfl

/-- An edit above `c` does not change `q`. -/
theorem lowTurn_off (h : Turns up z Z Z') (hz : c < z.2) : lowTurn X Y l c Z' = lowTurn X Y l c Z := by
  have hm : ∀ W : List Point, (Frame.mk 0 X l c).box (W.erase z) = (Frame.mk 0 X l c).box W := fun W => boxOf_erase_off (by
    simp only [WaveLIS.interior, decide_eq_false_iff_not]; omega) _
  obtain ⟨W, -, ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩⟩ := Turns.erased h
  · rw [lowTurn, lowTurn, hm]
  · rw [lowTurn, lowTurn, hm]

/-- An edit at height at most `c`, reflected. -/
theorem lowTurn_turns (h : Turns up z Z Z') (hZ : Sorted Z) (hZ' : Sorted Z') (hx : 0 < z.1 ∧ z.1 ≤ X) (hy : l < z.2 ∧ z.2 ≤ c) :
    Turns up (turnP X Y z) (lowTurn X Y l c Z) (lowTurn X Y l c Z') := by
  have h' := turns_box ⟨0, X, l, c⟩ h hx hy
  have hm : ∀ W : List Point, z ∈ W → turnP X Y z ∈ turn X Y W := fun W hW => List.mem_reverse.2 (List.mem_map_of_mem hW)
  have s1 : Sorted ((Frame.mk 0 X l c).box Z) := sorted_box _ _ hZ
  have s2 : Sorted ((Frame.mk 0 X l c).box Z') := sorted_box _ _ hZ'
  unfold lowTurn
  cases up
  · exact ⟨hm _ h'.1, by rw [h'.2, turn_erase X Y s1]⟩
  · refine ⟨hm _ h'.1, ?_⟩
    have := h'.2
    rw [this, turn_erase X Y s2]

/-! ### The invariant -/

/-- What is fixed for a low term. -/
structure Low.Fits (n T D κ : ℕ) (X Y l c w : ℤ) : Prop where
  axes : (0 < X ∧ X ≤ n) ∧ (0 ≤ l ∧ l ≤ c) ∧ c ≤ w ∧ w ≤ Y ∧ Y ≤ n
  half : 1 ≤ D ∧ D ≤ T / 2
  log : 2 * lg n + 3 ≤ κ

/-- What holds at one date, with the pasts `N` of `fwd` and `M` of `rot`. `Q` bounds the height of the part below `c`. -/
structure Low.Day (cov : Frame → List Point → List Point → Prop) (n T Q : ℕ) (X Y l c w : ℤ) (N M : Past) (𝓕 𝓕' : Set Frame) (Z : List Point) : Prop where
  fwd : World cov n T 0 X l w N 𝓕 Z
  rot : World cov n T 0 X (Y - c) (Y - l) M 𝓕' (lowTurn X Y l c Z)
  low : strip Z 0 X l c ≤ Q

/-- The present moment. -/
def Low.now (X l c w : ℤ) (Z : List Point) (R : Family ρ γ ν) : Moment γ := ⟨R.slabs.map (Slab.seg l w Z), qOf X c Z⟩

/-- Both families are right. -/
structure Low.Half (V : KitInv ρ γ τ ν) (n T : ℕ) (X Y l c w : ℤ) (N M : Past) (𝓕 𝓕' : Set Frame) (Z : List Point) (L : Low ρ γ τ ν) : Prop where
  axes : L.X = X ∧ L.Y = Y ∧ L.l = l ∧ L.c = c
  fwd : L.fwd.Is V n T 0 X l w N 𝓕 [(0, l)] Z
  rot : L.rot.Is V n T 0 X (Y - c) (Y - l) M 𝓕' [(0, Y - c)] (lowTurn X Y l c Z)
  young : ∀ s ∈ L.rot.slabs, s.age < T

structure Low.Is (V : KitInv ρ γ τ ν) (n T D : ℕ) (X Y l c w : ℤ) (N M : Past) (𝓕 𝓕' : Set Frame) (Z : List Point) (L : Low ρ γ τ ν) : Prop
    extends Low.Half V n T X Y l c w N M 𝓕 𝓕' Z L where
  count : L.count = L.log.length ∧ L.count < D
  ages : ∀ s ∈ L.fwd.slabs, s.age < (T + 1) / 2 + L.count
  log : ∃ M₀ : Moment γ, Logged V l l w L.log M₀ (Low.now X l c w Z L.fwd) ∧ V.vec L.q₀ (Y - c) (Y - l) (fun u => M₀.q (Y - u)) ∧
    ∀ i, l ≤ i → i ≤ c → ∃ s, L.saved[(M₀.q l - M₀.q i).toNat]? = some s ∧ Copy V l w M₀ i s

theorem Low.Half.edge {L : Low ρ γ τ ν} (hX : 0 < X) (H : L.Half V n T X Y l c w N M 𝓕 𝓕' Z) : L.fwd.slabs ≠ [] := fun h => by
  have := H.fwd.path; rw [h] at this; exact hX.ne this

/-- **The answer of a low term.** -/
theorem Low.ask_spec (G : K.Good V cov n T κ) (F : Low.Fits n T D κ X Y l c w) (hZ : Sorted Z) {L : Low ρ γ τ ν} (H : L.Is V n T D X Y l c w N M 𝓕 𝓕' Z) {i j : ℤ}
    (i1 : l ≤ i) (i2 : i ≤ c) (j1 : c ≤ j) (j2 : j ≤ w) : let r := L.ask K i j
    r.val = strip Z 0 X i j ∧ r.cost ≤ 7 * κ * ((L.fwd.slabs.length + 1) * D) := by
  obtain ⟨⟨hX, -⟩, ⟨-, hlc⟩, hcw, hwY, -⟩ := F.axes
  obtain ⟨M₀, m1, m2, m3⟩ := H.log
  obtain ⟨a1, a2⟩ := G.rd (t := Y - l) m2 (by omega) le_rfl
  obtain ⟨b1, b2⟩ := G.rd (t := Y - i) m2 (by omega) (by omega)
  rw [sub_sub_cancel] at a1 b1
  obtain ⟨s, s1, s2⟩ := m3 i i1 i2
  obtain ⟨c1, c2⟩ := replay_spec G i1 (i2.trans hcw) m1 s2
  have hne : (Low.now X l c w Z L.fwd).segs ≠ [] := by
    have := H.edge hX; simpa [Low.now] using this
  obtain ⟨d1, d2⟩ := replay_exact G hZ (x := 0) (X := X) le_rfl i1 i2 j1 j2 hne (H.fwd.path.row Z) (fun t _ _ => rfl) c1
  have hlen : M₀.segs.length = L.fwd.slabs.length := by rw [← m1.length]; simp [Low.now]
  rw [hlen] at c2
  simp only [Low.ask, H.axes.2.1, H.axes.2.2.1, val_bind, cost_bind, a1, b1, s1]
  refine ⟨d1, ?_⟩
  have hD := H.count
  have hκ := G.pos.1
  generalize L.fwd.slabs.length = g at *
  have h1 : ((4 * κ + 2) * (g + 1) + 1) * L.log.length ≤ ((4 * κ + 2) * (g + 1) + 1) * (D - 1) := Nat.mul_le_mul_left _ (by omega)
  obtain ⟨k, rfl⟩ : ∃ k, D = k + 1 := ⟨D - 1, by omega⟩
  rw [Nat.add_sub_cancel] at h1
  have h2 : (4 * κ + 2) * (g + 1) + 1 ≤ 7 * κ * (g + 1) := by nlinarith
  have h3 := Nat.mul_le_mul_right k h2
  nlinarith

end RangeLIS.BelowHalf.Route
