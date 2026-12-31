import RangeLIS.Curve.TLegReads
import RangeLIS.Curve.TAdoptStatements

/-!
# T2: turning, `back_good`

**Paper:** `lem:adoptions`, `lem:edges`.

"For a fixed terminal reverse the orders of pivots and starts and use the transpose of the first leg.  Then all preceding arguments apply verbatim."
* `back_good`: the turned screen; the reversed list of turned boxes is ordered.
* `back_path`, `back_masks`: turned masks are masks, turned increasing differences are increasing differences.
* `backR_spec`: the runs in the old order.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps
open RangeLIS.BelowHalf.Meet (Mat Shape Rising)
open RangeLIS.BelowHalf.Store (Splits)

/-- The turned box. -/
def Box.back (b : Box) : Box := ⟨-b.c₂, -b.c₁, -b.r₂, -b.r₁⟩

variable {r₀ r₁ c₀ c₁ : ℤ}

theorem has_back {b : Box} {p x : ℤ} : b.Has p x ↔ b.back.Has (-x) (-p) := by unfold Box.Has Box.back; dsimp only; omega

theorem back_ordered {L : List Box} (h : Ordered L) : Ordered (L.reverse.map Box.back) := by
  rw [List.map_reverse]
  exact List.pairwise_reverse.2 (List.pairwise_map.2 (h.imp fun h => by unfold Box.back; dsimp only; omega))

theorem back_in {b : Box} (h : b.In (full (-c₁) (-c₀) (-r₁) (-r₀))) : b.back.In (full r₀ r₁ c₀ c₁) := by
  refine ⟨by have := h.1; unfold Box.back; dsimp only; omega, fun p j hp => ?_⟩
  have := feas_full.1 (h.2 (-j) (-p) (has_back.2 (by rwa [neg_neg, neg_neg])))
  exact feas_full.2 (by omega)

theorem forall_reverse {α β : Type} {R : α → β → Prop} {A : List α} {B : List β} (h : List.Forall₂ R A.reverse B) : List.Forall₂ R A B.reverse := by
  have := List.rel_reverse h; rwa [List.reverse_reverse] at this

/-- **The screens stay right.** -/
theorem back_good : BackGood := by
  intro r₀ r₁ c₀ c₁ D Q κ φ ρ h
  constructor
  · intro L hL ho
    have ho' : OrderedPts (L.reverse.map fun x : ℤ × ℤ => (-x.2, -x.1)) := by
      rw [List.map_reverse]
      exact List.pairwise_reverse.2 (List.pairwise_map.2 (ho.imp fun h => by dsimp only; omega))
    obtain ⟨a1, a2⟩ := h.points (L.reverse.map fun x : ℤ × ℤ => (-x.2, -x.1)) (fun y hy => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      have := feas_full.1 (hL x (List.mem_reverse.1 hx))
      exact feas_full.2 (by dsimp only; omega)) ho'
    simp only [Screen.back, val_bind, cost_bind, (revT_spec _ _).1, (revT_spec _ _).2, List.append_nil, val_mapL, cost_mapL, a1, List.length_map, List.length_reverse] at a2 ⊢
    refine ⟨by rw [List.map_map, List.map_reverse, List.reverse_reverse]; rfl, ?_⟩
    have : (5 * κ + 20) * (L.length + 1) = κ * (L.length + 1) + 4 * κ * (L.length + 1) + 20 * (L.length + 1) := by ring
    have := Nat.zero_le (4 * κ * (L.length + 1))
    omega
  · intro L hL ho
    obtain ⟨a1, a2, a3⟩ := h.test (L.reverse.map Box.back) (fun y hy => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      exact back_in (hL x (List.mem_reverse.1 hx))) (back_ordered ho)
    have l := a1.length_eq
    simp only [List.length_map, List.length_reverse] at a3 l
    have ev : (Q.back.test L).val = (Q.test (L.reverse.map Box.back)).val.reverse := by
      simp only [Screen.back, val_bind, (revT_spec _ _).1, List.append_nil, val_mapL]; rfl
    have ec : (Q.back.test L).cost = (L.length + 1) + ((L.length + 1) + ((Q.test (L.reverse.map Box.back)).cost + ((Q.test (L.reverse.map Box.back)).val.length + 1))) := by
      simp only [Screen.back, val_bind, cost_bind, (revT_spec _ _).1, (revT_spec _ _).2, List.append_nil, val_mapL, cost_mapL, List.length_reverse]; rfl
    rw [ev, ec]
    refine ⟨forall_reverse ((List.forall₂_map_left_iff.1 a1).imp fun b o hb c hc p x hp => (hb c hc (-x) (-p) (has_back.1 hp) : D (-x) (-p) = c)), by rwa [List.countP_reverse], ?_⟩
    have : (5 * κ + 20) * (L.length + 1) = κ * (L.length + 1) + 4 * κ * (L.length + 1) + 20 * (L.length + 1) := by ring
    have := Nat.zero_le (4 * κ * (L.length + 1))
    omega

/-! ### Masks and increasing differences -/

theorem back_step {M M' : Mat} (h : OneStep (full r₀ r₁ c₀ c₁) M M') : OneStep (full (-c₁) (-c₀) (-r₁) (-r₀)) (back M) (back M') := by
  obtain ⟨A, hA, e, he, h⟩ := h.cases
  have es : BelowHalf.Dual.sign (decide (e = 1)) = e := by rcases he with rfl | rfl <;> decide
  refine .of (A := fun p x => (full (-c₁) (-c₀) (-r₁) (-r₀)).Feas p x ∧ A (-x) (-p)) (fun s t j k z x h1 h2 h3 h4 h5 h6 => ⟨feas_full.2 ?_, hA _ _ _ _ _ _ h2.2 h1.2 (by omega) (by omega) (by omega) (by omega)⟩) (fun p x a => a.1) (decide (e = 1)) fun p x f => ?_
  · have a1 := feas_full.1 h1.1
    have a2 := feas_full.1 h2.1
    omega
  · have f' := feas_full.1 f
    have := h (-x) (-p) (feas_full.2 (by omega))
    rw [es]
    exact ⟨fun a => this.1 a.2, fun a => this.2 fun c => a ⟨f, c⟩⟩

theorem back_rising {M : Mat} (h : Rising (full r₀ r₁ c₀ c₁) M) : Rising (full (-c₁) (-c₀) (-r₁) (-r₀)) (back M) :=
  rising_full.2 fun u v a b h1 h2 h3 h4 h5 h6 => by
    have := rising_full.1 h (-b) (-a) (-v) (-u) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    show M (-b) (-u) + M (-a) (-v) ≤ M (-a) (-u) + M (-b) (-v)
    omega

theorem back_path {k : ℕ} {M M' : Mat} (h : Path (full r₀ r₁ c₀ c₁) k M M') : Path (full (-c₁) (-c₀) (-r₁) (-r₀)) k (back M) (back M') := by
  induction h with
  | refl h => exact .refl (back_rising h)
  | step _ s r ih => exact .step ih (back_step s) (back_rising r)

theorem back_masks {k : ℕ} {D : Mat} (h : Masks (full r₀ r₁ c₀ c₁) k D) : Masks (full (-c₁) (-c₀) (-r₁) (-r₀)) k (back D) := by
  induction h with
  | zero h => exact .zero fun p x f => h _ _ (feas_full.2 (by have := feas_full.1 f; omega))
  | step _ s ih => exact .step ih (back_step s)

/-! ### Runs -/

theorem splits_snoc {g : ℤ → ℤ} {q : Piece} : ∀ {P : List Piece} {l : ℤ}, Splits g (q.1 - 1) l P → l ≤ q.1 → q.1 ≤ q.2.1 → (∀ i, q.1 ≤ i → i ≤ q.2.1 → g i = q.2.2) → Splits g q.2.1 l (P ++ [q])
  | [], l, h, h1, h2, h3 => by
    simp only [Splits] at h
    obtain rfl : l = q.1 := by omega
    exact ⟨⟨rfl, h2, le_rfl⟩, h3, by simp only [Splits]; omega⟩
  | p :: P, l, ⟨a1, a2, a3⟩, h1, h2, h3 => ⟨⟨a1.1, a1.2.1, by omega⟩, a2, splits_snoc a3 (by omega) h2 h3⟩

theorem backR_spec {g : ℤ → ℤ} {h : ℤ} {L : List Piece} : ∀ {l : ℤ}, Splits g h l L → l ≤ h + 1 → Splits (fun i => g (-i)) (-l) (-h) (backR L).val := by
  have ev : ∀ L, (backR L).val = L.reverse.map fun p : Piece => (-p.2.1, -p.1, p.2.2) := fun L => by simp only [backR, val_bind, (revT_spec _ _).1, List.append_nil, val_mapL]
  simp only [ev]
  induction L with
  | nil => intro l H _; simp only [Splits, List.reverse_nil, List.map_nil] at H ⊢; omega
  | cons p L ih =>
    rintro l ⟨a1, a2, a3⟩ _
    have := ih a3 (by omega)
    rw [List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
    have s := splits_snoc (q := (-p.2.1, -p.1, p.2.2)) (P := L.reverse.map fun p : Piece => (-p.2.1, -p.1, p.2.2)) (g := fun i => g (-i)) (l := -h) (by rwa [show -(p.2.1 + 1) = -p.2.1 - 1 by ring] at this) (by dsimp only; omega) (by dsimp only; omega)
      fun i i1 i2 => a2 (-i) (by dsimp only at i2; omega) (by dsimp only at i1; omega)
    dsimp only at s
    rw [show -l = -p.1 by rw [a1.1]]; exact s

theorem backR_runs {g : ℤ → ℤ} {l h : ℤ} {L : List Piece} (H : Runs g l h L) (hl : l ≤ h) : Runs (fun i => g (-i)) (-h) (-l) (backR L).val ∧ (backR L).val.length = L.length ∧ (backR L).cost = 2 * (L.length + 1) := by
  refine ⟨⟨backR_spec H.1 (by omega), ?_⟩, by simp [backR, (revT_spec _ _).1, val_mapL], by simp only [backR, cost_bind, (revT_spec _ _).1, (revT_spec _ _).2, List.append_nil, cost_mapL, List.length_reverse]; ring⟩
  have ev : (backR L).val = (L.map fun p : Piece => ((-p.2.1, -p.1, p.2.2) : Piece)).reverse := by simp only [backR, val_bind, (revT_spec _ _).1, List.append_nil, val_mapL, List.map_reverse]
  rw [ev, List.isChain_reverse, List.isChain_map]
  exact H.2.imp fun _ _ h => Ne.symm h

end RangeLIS.Curve
