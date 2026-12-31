import RangeLIS.Short.ClaimsCross
import RangeLIS.Short.LegMove

/-!
# Short proof: helpers on fewer entries and in the turned grid

**Paper:** `sec:sizes`: "one in the turned grid for the first legs"; `sec:file`, *Turning*: "The turned grid reverses an ordered list. So we have to reverse the list, and then it is ordered in the same sense again. The same holds for lists of products of intervals."

* `Side.Good.cut`: a helper on fewer rows and columns, with greater prices.
* **`Side.Good.mirror`**: `D' x p = D (w + 1 - p) (n - x)`; an element costs 3 steps more.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open Steps
open RangeLIS.BelowHalf.Meet (Mat Shape Rising)
open RangeLIS.Curve hiding Place

/-- The matrix in the turned grid. -/
def turnM (w n : ℤ) (M : Mat) : Mat := fun x p => M (w + 1 - p) (n - x)

variable {r₀ r₁ c₀ c₁ w n : ℤ}

theorem Side.Good.cut {a b c d : ℤ} (i1 : r₀ ≤ a) (i2 : b ≤ r₁) (i3 : c₀ ≤ c) (i4 : d ≤ c₁) {s : Side} {A B : Mat} {k ω ω' κ κ' φ φ' ρ ρ' : ℕ} {fin : Prop} (h : s.Good (full r₀ r₁ c₀ c₁) A B k ω κ φ ρ fin)
    (h1 : ω ≤ ω') (h2 : κ ≤ κ') (h3 : φ ≤ φ') (h4 : ρ ≤ ρ') : s.Good (full a b c d) A B k ω' κ' φ' ρ' fin where
  old p z f := (h.old p z (feas_cut i1 i2 i3 i4 f)).imp id fun q => q.trans h1
  path := by
    obtain ⟨N, p, e⟩ := h.path
    exact ⟨N, p.cut i1 i2 i3 i4, fun x z f => e x z (feas_cut i1 i2 i3 i4 f)⟩
  diff := (h.diff.cut i1 i2 i3 i4 h2 h4).mono le_rfl h3
  new e p z f := (h.new e p z (feas_cut i1 i2 i3 i4 f)).imp id fun q => q.trans h1
  flat e b hb := (h.flat e b ⟨hb.1, fun p j q => feas_cut i1 i2 i3 i4 (hb.2 p j q)⟩).imp id fun q => q.trans h1

/-! ### The turned grid -/

theorem feas_mirror {x p : ℤ} (f : (full (n - c₁) (n - c₀) (w + 1 - r₁) (w + 1 - r₀)).Feas x p) : (full r₀ r₁ c₀ c₁).Feas (w + 1 - p) (n - x) := feas_full.2 (by have := feas_full.1 f; omega)

/-- The turned box. -/
def Box.mirror (w n : ℤ) (b : Box) : Box := ⟨w + 1 - b.c₂, w + 1 - b.c₁, n - b.r₂, n - b.r₁⟩

theorem has_mirror {b : Box} {p x : ℤ} (h : b.Has x p) : (Box.mirror w n b).Has (w + 1 - p) (n - x) := by unfold Box.Has Box.mirror at *; dsimp only; omega
theorem has_mirror' {b : Box} {p x : ℤ} (h : (Box.mirror w n b).Has p x) : b.Has (n - x) (w + 1 - p) := by unfold Box.Has Box.mirror at *; dsimp only at h; omega

theorem mirror_in {b : Box} (h : b.In (full (n - c₁) (n - c₀) (w + 1 - r₁) (w + 1 - r₀))) : (Box.mirror w n b).In (full r₀ r₁ c₀ c₁) := by
  refine ⟨by have := h.1; unfold Box.mirror; dsimp only; omega, fun p j hp => ?_⟩
  have := feas_full.1 (h.2 _ _ (has_mirror' hp))
  exact feas_full.2 (by omega)

theorem step_mirror {M M' : Mat} (h : OneStep (full r₀ r₁ c₀ c₁) M M') : OneStep (full (n - c₁) (n - c₀) (w + 1 - r₁) (w + 1 - r₀)) (turnM w n M) (turnM w n M') := by
  obtain ⟨A, hA, e, he, h⟩ := h.cases
  have es : BelowHalf.Dual.sign (decide (e = 1)) = e := by rcases he with rfl | rfl <;> decide
  refine .of (A := fun x p => (full (n - c₁) (n - c₀) (w + 1 - r₁) (w + 1 - r₀)).Feas x p ∧ A (w + 1 - p) (n - x))
    (fun s t j k z x h1 h2 h3 h4 h5 h6 => ⟨feas_full.2 ?_, hA _ _ _ _ _ _ h2.2 h1.2 (by omega) (by omega) (by omega) (by omega)⟩) (fun p x a => a.1) (decide (e = 1)) fun p x f => ?_
  · have a1 := feas_full.1 h1.1
    have a2 := feas_full.1 h2.1
    omega
  · have := h _ _ (feas_mirror f)
    rw [es]
    exact ⟨fun a => this.1 a.2, fun a => this.2 fun c => a ⟨f, c⟩⟩

theorem rising_mirror {M : Mat} (h : Rising (full r₀ r₁ c₀ c₁) M) : Rising (full (n - c₁) (n - c₀) (w + 1 - r₁) (w + 1 - r₀)) (turnM w n M) :=
  rising_full.2 fun s t j k h1 h2 h3 h4 h5 h6 => by
    have := rising_full.1 h (w + 1 - k) (w + 1 - j) (n - t) (n - s) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    unfold turnM; omega

theorem path_mirror {k : ℕ} {M M' : Mat} (h : Path (full r₀ r₁ c₀ c₁) k M M') : Path (full (n - c₁) (n - c₀) (w + 1 - r₁) (w + 1 - r₀)) k (turnM w n M) (turnM w n M') := by
  induction h with
  | refl h => exact .refl (rising_mirror h)
  | step _ s r ih => exact .step ih (step_mirror s) (rising_mirror r)

/-- **The screens stay right.** -/
theorem screen_mirror {Q : Screen} {D : Mat} {κ φ ρ : ℕ} (h : Q.Good (full r₀ r₁ c₀ c₁) D κ φ ρ) : (Screen.mirror w n Q).Good (full (n - c₁) (n - c₀) (w + 1 - r₁) (w + 1 - r₀)) (turnM w n D) (κ + 3) φ ρ := by
  constructor
  · intro L hL ho
    have ho' : OrderedPts (L.reverse.map fun x : ℤ × ℤ => (w + 1 - x.2, n - x.1)) := by
      rw [List.map_reverse]
      exact List.pairwise_reverse.2 (List.pairwise_map.2 (ho.imp fun h => by dsimp only; omega))
    obtain ⟨a1, a2⟩ := h.points (L.reverse.map fun x : ℤ × ℤ => (w + 1 - x.2, n - x.1)) (fun y hy => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      exact feas_mirror (hL x (List.mem_reverse.1 hx))) ho'
    simp only [Screen.mirror, val_bind, cost_bind, (revT_spec _ _).1, (revT_spec _ _).2, List.append_nil, val_mapL, cost_mapL, a1, List.length_map, List.length_reverse] at a2 ⊢
    refine ⟨by rw [List.map_map, List.map_reverse, List.reverse_reverse]; rfl, ?_⟩
    have : (κ + 3) * (L.length + 1) = κ * (L.length + 1) + 3 * (L.length + 1) := by ring
    omega
  · intro L hL ho
    have ho' : Ordered (L.reverse.map (Box.mirror w n)) := by
      rw [List.map_reverse]
      exact List.pairwise_reverse.2 (List.pairwise_map.2 (ho.imp fun h => by unfold Box.mirror; dsimp only; omega))
    obtain ⟨a1, a2, a3⟩ := h.test (L.reverse.map (Box.mirror w n)) (fun y hy => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      exact mirror_in (hL x (List.mem_reverse.1 hx))) ho'
    have l := a1.length_eq
    simp only [List.length_map, List.length_reverse] at a3 l
    have ev : ((Screen.mirror w n Q).test L).val = (Q.test (L.reverse.map (Box.mirror w n))).val.reverse := by
      simp only [Screen.mirror, val_bind, (revT_spec _ _).1, List.append_nil, val_mapL]; rfl
    have ec : ((Screen.mirror w n Q).test L).cost = (L.length + 1) + ((L.length + 1) + ((Q.test (L.reverse.map (Box.mirror w n))).cost + ((Q.test (L.reverse.map (Box.mirror w n))).val.length + 1))) := by
      simp only [Screen.mirror, val_bind, cost_bind, (revT_spec _ _).1, (revT_spec _ _).2, List.append_nil, val_mapL, cost_mapL, List.length_reverse]; rfl
    rw [ev, ec]
    refine ⟨forall_reverse ((List.forall₂_map_left_iff.1 a1).imp fun b o hb c hc p x hp => (hb c hc _ _ (has_mirror hp) : D (w + 1 - x) (n - p) = c)), by rwa [List.countP_reverse], ?_⟩
    have : (κ + 3) * (L.length + 1) = κ * (L.length + 1) + 3 * (L.length + 1) := by ring
    omega

/-- **A helper in the turned grid.** -/
theorem Side.Good.mirror {s : Side} {A B : Mat} {k ω κ φ ρ : ℕ} {fin : Prop} (h : s.Good (full r₀ r₁ c₀ c₁) A B k ω κ φ ρ fin) :
    (s.mirror w n).Good (full (n - c₁) (n - c₀) (w + 1 - r₁) (w + 1 - r₀)) (turnM w n A) (turnM w n B) k (ω + 1) (κ + 3) φ ρ fin where
  old x p f := by
    obtain ⟨a, b⟩ := h.old _ _ (feas_mirror f)
    exact ⟨a, by simp only [Side.mirror, cost_bind, cost_tick]; omega⟩
  path := by
    obtain ⟨N, p, e⟩ := h.path
    exact ⟨turnM w n N, path_mirror p, fun x z f => e _ _ (feas_mirror f)⟩
  diff := screen_mirror h.diff
  new e x p f := by
    obtain ⟨a, b⟩ := h.new e _ _ (feas_mirror f)
    exact ⟨a, by simp only [Side.mirror, cost_bind, cost_tick]; omega⟩
  flat e b hb := by
    obtain ⟨h1, h2⟩ := h.flat e _ (mirror_in hb)
    refine ⟨fun c => ?_, by simp only [Side.mirror, cost_bind, cost_tick]; exact (Nat.add_comm _ _).trans_le (Nat.add_le_add_right h2 1)⟩
    refine (h1 c).trans ⟨fun q x p hp => q _ _ (has_mirror hp), fun q p x hp => ?_⟩
    have := q _ _ (has_mirror' hp)
    unfold turnM at this
    beta_reduce at this ⊢
    rwa [show w + 1 - (w + 1 - p) = p by ring, show n - (n - x) = x by ring] at this

end RangeLIS.Short
