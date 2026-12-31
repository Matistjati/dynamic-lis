module

public import RangeLIS.CubeOuter.EventList
public import RangeLIS.CubeOuter.EventPure

/-!
# The bands and the two ends, values and steps

`Sees`: the numbers that the search reads are those of a `Scene`, and a probe costs at most `A`. Proved here, each with its steps:

* `grew_spec`, `test_spec`: comparing the two probes at a key.
* `bands_spec`: a result is a key that grew; no result means that no key grew whose least winner is seen by one of the short windows.
* `finish_spec`: the interval of the change, from one key that grew.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter.O6

open WaveLIS DirectLIS RangeLIS RangeLIS.Steps

variable {S V : Finset ℤ} {κ A : ℕ}

/-- The two probes are those of the scene. -/
structure Sees (E : Look) (S V : Finset ℤ) (D : ℤ → ℤ) (lo hi : Grid) (z : Point) (l r : ℤ) (f f' : ℤ → Found) (κ A : ℕ) : Prop where
  scene : Scene V S D lo hi z l r f f'
  find : Finds S E.find κ
  lo_eq : ∀ j, (E.lo j).val.1 = f j ∧ (E.lo j).cost ≤ A
  up_eq : ∀ j, (E.up j).val.1 = f' j ∧ (E.up j).cost ≤ A
  short : ∀ x ∈ E.shorts, (∀ a ∈ x.1.a, a ∈ V) ∧ IsBands x.1 lo hi l r x.2

variable {E : Look} {D : ℤ → ℤ} {lo hi : Grid} {z : Point} {l r : ℤ} {f f' : ℤ → Found}

theorem grew_spec (h : Sees E S V D lo hi z l r f f' κ A) (j : ℤ) :
    ((grewS E j).val = true ↔ Up f f' j) ∧ (grewS E j).cost ≤ 2 * A + 1 := by
  obtain ⟨e, c⟩ := h.lo_eq j
  obtain ⟨e', c'⟩ := h.up_eq j
  simp only [grewS, val_bind, cost_bind, cost_tick, val_pure, cost_pure, e, e', decide_eq_true_eq, Up, true_and]
  omega

theorem test_spec (h : Sees E S V D lo hi z l r f f' κ A) (o : Option ℤ) : (testS E o).cost ≤ 2 * A + 2 ∧
    (∀ j, (testS E o).val = some j → o = some j ∧ Up f f' j) ∧ ((testS E o).val = none → ∀ j, o = some j → ¬ Up f f' j) := by
  cases o with
  | none => simp [testS]
  | some j =>
    obtain ⟨e, c⟩ := grew_spec h j
    simp only [testS, val_bind, cost_bind, cost_tick, val_pure, cost_pure]
    cases k : (grewS E j).val
    · have := mt e.2 (by simp [k])
      refine ⟨by omega, by simp, ?_⟩
      rintro - _ ⟨⟩
      exact this
    · have := e.1 k
      refine ⟨by omega, ?_, by simp⟩
      simp only [ite_true]
      rintro _ ⟨⟩
      exact ⟨rfl, this⟩

theorem band_spec (hS : SweepStmt) (h : Sees E S V D lo hi z l r f f' κ A) {x : Win × List Band} (hx : x ∈ E.shorts) {b : Band}
    (hb : b ∈ x.2) : (bandS E b).cost ≤ κ * (A + 2) + (2 * A + 2) ∧ (∀ j, (bandS E b).val = some j → j ∈ S ∧ Up f f' j) ∧
      ((bandS E b).val = none → ∀ j ∈ S, Pass f' b j → ∃ s ∈ S, Pass f' b s ∧ (∀ s' ∈ S, Pass f' b s' → s ≤ s') ∧ ¬ Up f f' s) := by
  obtain ⟨wV, bands⟩ := h.short x hx
  have spec := find_spec (p := Pass f' b) (q := A + 1) h.find (d := fun s => do
      tick
      if s < b.c0 then return false
      else
        let f ← E.up s
        return since b.r0 f.1.lo) (fun s _ => by
    obtain ⟨e, c⟩ := h.up_eq s
    simp only [val_bind, cost_bind, cost_tick, val_ite, cost_ite]
    split_ifs with k
    · exact ⟨⟨fun p => absurd p (by simp), fun p => absurd p.1 k.not_ge⟩, by simp⟩
    · simp only [val_pure, cost_pure, since_iff, e]
      exact ⟨⟨fun p => ⟨not_lt.1 k, p⟩, fun p => p.2⟩, by omega⟩)
    fun s _ s' _ ss p => h.scene.band_up hS bands wV hb ss p
  unfold bandS
  simp only [val_bind, cost_bind]
  generalize E.find _ = o at spec ⊢
  obtain ⟨c, v⟩ := spec
  replace c : o.cost ≤ κ * (A + 2) := c
  obtain ⟨c', s', n'⟩ := test_spec h o.val
  refine ⟨by omega, fun j hj => ?_, fun hn j jS p => ?_⟩
  · obtain ⟨e, u⟩ := s' j hj
    rw [e] at v
    exact ⟨v.1, u⟩
  · cases e : o.val with
    | none => rw [e] at v; exact absurd p (v j jS)
    | some s => rw [e] at v; exact ⟨s, v.1, v.2.1, v.2.2, n' hn s e⟩

/-- **The bands.** Either a key that grew, or no key grew whose least winner without the point is seen by a short window. -/
theorem bands_spec (hS : SweepStmt) (h : Sees E S V D lo hi z l r f f' κ A) {B : ℕ} (hB : ∀ x ∈ E.shorts, x.2.length ≤ B) :
    let o := firstS (fun x : Win × List Band => firstS (bandS E) x.2) E.shorts
    o.cost ≤ E.shorts.length * (B * (κ * (A + 2) + 2 * A + 3) + 2) + 1 ∧ (∀ j, o.val = some j → j ∈ S ∧ Up f f' j) ∧
      (o.val = none → ∀ x ∈ E.shorts, ∀ j ∈ S, Up f f' j → ¬ x.1.Covers (f j).lo j) := by
  intro o
  have one := fun x (hx : x ∈ E.shorts) => first_spec (f := bandS E) (l := x.2) fun b hb => (band_spec hS h hx hb).1
  obtain ⟨c, s, n⟩ := first_spec (f := fun x : Win × List Band => firstS (bandS E) x.2) (l := E.shorts)
    (c := B * (κ * (A + 2) + 2 * A + 3) + 1) fun x hx => (one x hx).1.trans (by
      have := Nat.mul_le_mul_right (κ * (A + 2) + (2 * A + 2) + 1) (hB x hx)
      rw [show κ * (A + 2) + 2 * A + 3 = κ * (A + 2) + (2 * A + 2) + 1 by omega]
      omega)
  refine ⟨c, fun j hj => ?_, fun hn x hx j jS u cov => ?_⟩
  · obtain ⟨x, hx, k⟩ := s j hj
    obtain ⟨b, hb, k⟩ := (one x hx).2.1 j k
    exact (band_spec hS h hx hb).2.1 j k
  · obtain ⟨b, hb, p, hit⟩ := h.scene.band_hits (h.short x hx).2 (h.short x hx).1 jS u cov
    obtain ⟨s, sS, ps, least, no⟩ := (band_spec hS h hx hb).2.2 ((one x hx).2.2 (n hn x hx) b hb) j jS p
    exact no (hit s sS ps least)

/-- **The two ends.** -/
theorem finish_spec (hK : KeyStmt) (hF : FloorStmt) (h : Sees E S V D lo hi z l r f f' κ A) (kl : Keys S D D lo lo l r)
    (kh : Keys S D D hi hi l r) {o : Option ℤ} (ho : match o with
      | none => ∀ j ∈ S, ¬ Up f f' j
      | some j => j ∈ S ∧ Up f f' j) :
    (finishS E o).cost ≤ 2 * (κ * (2 * A + 3)) + 1 ∧
      ∀ g g' : ℤ → ℤ, (∀ j, IsBest none D lo l (r, j) (g j) ∧ IsBest none D hi l (r, j) (g' j)) → Raised g g' (finishS E o).val := by
  cases o with
  | none =>
    refine ⟨by simp [finishS], fun g g' hg => ?_⟩
    exact h.scene.none_up hK hF kl kh ho hg
  | some j =>
    obtain ⟨jS, ju⟩ := ho
    have conv := (convexStmt D lo hi z l r _ _ h.scene.prof h.scene.grew h.scene.best).2
    have s₁ := find_spec (p := fun s => j ≤ s ∨ Up f f' s) (q := 2 * A + 2) h.find (d := fun s => do
        tick
        if j ≤ s then return true else grewS E s) (fun s _ => by
      obtain ⟨e, c⟩ := grew_spec h s
      simp only [val_bind, cost_bind, cost_tick, val_ite, cost_ite]
      split_ifs with k
      · simp [k]
      · simp only [k, false_or]; exact ⟨e, by omega⟩)
      fun s _ s' _ ss k => by
        rcases le_or_gt j s' with js | js
        · exact .inl js
        · exact .inr (conv s s' j ss js.le (k.resolve_left (by omega)) ju)
    have s₂ := find_spec (p := fun s => j < s ∧ ¬ Up f f' s) (q := 2 * A + 2) h.find (d := fun s => do
        tick
        if s ≤ j then return false
        else
          let x ← grewS E s
          return !x) (fun s _ => by
      obtain ⟨e, c⟩ := grew_spec h s
      simp only [val_bind, cost_bind, cost_tick, val_ite, cost_ite]
      split_ifs with k
      · simp [k]
      · simp only [not_le.1 k, true_and, ← e, val_pure, cost_pure]
        exact ⟨by simp, by omega⟩)
      fun s _ s' _ ss k => ⟨k.1.trans_le ss, fun u => k.2 (conv j s s' k.1.le ss ju u)⟩
    unfold finishS
    simp only [val_bind, cost_bind, cost_tick]
    generalize E.find _ = a at s₁ ⊢
    generalize E.find _ = b at s₂ ⊢
    obtain ⟨c₁, v₁⟩ := s₁
    obtain ⟨c₂, v₂⟩ := s₂
    replace c₁ : a.cost ≤ κ * (2 * A + 3) := c₁
    replace c₂ : b.cost ≤ κ * (2 * A + 3) := c₂
    cases ea : a.val with
    | none => rw [ea] at v₁; exact absurd (.inl le_rfl) (v₁ j jS)
    | some a' =>
      rw [ea] at v₁
      refine ⟨by simp only [cost_pure]; omega, fun g g' hg => ?_⟩
      refine h.scene.finish hK hF kl kh jS ju v₁.1 (fun s sS => ⟨v₁.2.2 s sS, fun k => ?_⟩) ?_ hg
      · rcases le_or_gt j s with js | js
        · exact .inl js
        · exact .inr (conv a' s j k js.le (v₁.2.1.resolve_left (by omega)) ju)
      · cases eb : b.val with
        | none => rw [eb] at v₂; exact fun s sS k => by_contra fun u => v₂ s sS ⟨k, u⟩
        | some b' =>
          rw [eb] at v₂
          exact ⟨v₂.1, fun s sS => ⟨v₂.2.2 s sS, fun k =>
            ⟨v₂.2.1.1.trans_le k, fun u => v₂.2.1.2 (conv j b' s v₂.2.1.1.le k ju u)⟩⟩⟩

end DynLIS.CubeOuter.O6
