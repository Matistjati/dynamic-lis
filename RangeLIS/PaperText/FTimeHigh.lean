import RangeLIS.PaperText.FTimeDefs
import RangeLIS.PaperText.FOuter

/-!
# A query in a high rectangle (a section of an earlier version of the text, equation (high-query)): "It is found in `Õ(R³)` time, without looking at any piece."

`offersT` goes through the pivots of all layers and reads both legs from the profiles at `X` of the two routes of the layer.
-/

namespace RangeLIS.PaperText.Below
open Finset RangeLIS.Steps
open RangeLIS.BelowHalf.Route (Kit)

variable {ρ γ τ ν : Type} {κ : ℕ} {K : Kit ρ γ τ ν} {P : Finset Pt} {X n x₁ z₂ x z : ℤ}

/-- A pivot: its height, the profile at `X` of the turned pivot in the turned grid, and its own profile at `X`. -/
structure TPivot (ρ : Type) where
  height : ℤ
  first : ρ
  second : ρ

/-- The best offer of all pivots with heights in `[x,z]`, and `b`. -/
def offersT (K : Kit ρ γ τ ν) (n x z : ℤ) : List (TPivot ρ) → ℤ → Steps ℤ
  | [], b => do tick; return b
  | p :: ps, b => do
    tick
    if x ≤ p.height ∧ p.height ≤ z then
      let a ← K.rd p.first (n - x)
      let c ← K.rd p.second z
      offersT K n x z ps (max b (a + c))
    else offersT K n x z ps b

/-- Each value of the two profiles is right for the points `P` and is read in `κ` steps.  These are word for word the conclusions of `lem_route_time` about reading, for the route with the pivots as sources and
the range `[x₁,z₂]`, and for the route in the turned grid (range `[n-z₂,n-x₁]`). -/
structure PivotSim (K : Kit ρ γ τ ν) (κ : ℕ) (P : Finset Pt) (X n x₁ z₂ : ℤ) (p : Pt) (t : TPivot ρ) : Prop where
  height : t.height = p.2
  first : ∀ s, (turnV X n p).2 ≤ s → s ≤ n - x₁ → ((K.rd t.first s).val = ch (turn X n P) (turnV X n p) (X, s) ∧ (K.rd t.first s).cost ≤ κ)
  second : ∀ s, p.2 ≤ s → s ≤ z₂ → ((K.rd t.second s).val = ch P p (X, s) ∧ (K.rd t.second s).cost ≤ κ)

theorem offersT_spec (h1 : x₁ ≤ x) (h2 : z ≤ z₂) : ∀ {ps : List Pt} {ts : List (TPivot ρ)} (b : ℤ), List.Forall₂ (PivotSim K κ P X n x₁ z₂) ps ts →
    let q := offersT K n x z ts b
    b ≤ q.val ∧ (∀ p ∈ ps, x ≤ p.2 → p.2 ≤ z → ((ch P (0, x) p + ch P p (X, z) : ℕ) : ℤ) ≤ q.val) ∧
      (q.val = b ∨ ∃ p ∈ ps, x ≤ p.2 ∧ p.2 ≤ z ∧ q.val = (ch P (0, x) p + ch P p (X, z) : ℕ)) ∧ q.cost ≤ ps.length * (2 * κ + 1) + 1
  | [], _, b, .nil => ⟨le_rfl, fun p h => absurd h List.not_mem_nil, .inl rfl, by simp [offersT]⟩
  | p :: ps, t :: ts, b, .cons h hs => by
    rw [List.length_cons, Nat.succ_mul]
    intro q
    by_cases c : x ≤ p.2 ∧ p.2 ≤ z
    · obtain ⟨a1, a2⟩ := h.first (n - x) (by change n - p.2 ≤ n - x; omega) (by omega)
      obtain ⟨b1, b2⟩ := h.second z c.2 h2
      have e1 : (K.rd t.first (n - x)).val = ch P (0, x) p := by rw [a1, first_leg_turned]
      have e2 : (K.rd t.second z).val = ch P p (X, z) := b1
      have ct : x ≤ t.height ∧ t.height ≤ z := by rw [h.height]; exact c
      obtain ⟨g1, g2, g3, g4⟩ := offersT_spec h1 h2 (max b ((ch P (0, x) p : ℤ) + ch P p (X, z))) hs
      have ev : q.val = (offersT K n x z ts (max b ((ch P (0, x) p : ℤ) + ch P p (X, z)))).val := by
        simp only [q, offersT, val_bind, val_ite, ite_eq_left ct, e1, e2]
      have ec : q.cost = 1 + ((K.rd t.first (n - x)).cost + ((K.rd t.second z).cost + (offersT K n x z ts (max b ((ch P (0, x) p : ℤ) + ch P p (X, z)))).cost)) := by
        simp only [q, offersT, cost_bind, cost_tick, cost_ite, ite_eq_left ct, e1, e2]
      rw [ev, ec]
      refine ⟨(le_max_left _ _).trans g1, fun p' hp' x1 x2 => ?_, ?_, by omega⟩
      · rcases List.mem_cons.1 hp' with rfl | hp'
        · push_cast; exact (le_max_right _ _).trans g1
        · exact g2 p' hp' x1 x2
      · rcases g3 with g3 | ⟨p', hp', k⟩
        · rw [g3]
          rcases max_choice b ((ch P (0, x) p : ℤ) + ch P p (X, z)) with k | k
          · exact .inl k
          · exact .inr ⟨p, List.mem_cons_self, c.1, c.2, by rw [k]; push_cast; rfl⟩
        · exact .inr ⟨p', List.mem_cons_of_mem _ hp', k⟩
    · have ct : ¬ (x ≤ t.height ∧ t.height ≤ z) := by rw [h.height]; exact c
      obtain ⟨g1, g2, g3, g4⟩ := offersT_spec h1 h2 b hs
      have ev : q.val = (offersT K n x z ts b).val := by simp only [q, offersT, val_bind, val_ite, ite_eq_right ct]
      have ec : q.cost = 1 + (offersT K n x z ts b).cost := by simp only [q, offersT, cost_bind, cost_tick, cost_ite, ite_eq_right ct]
      rw [ev, ec]
      refine ⟨g1, fun p' hp' x1 x2 => ?_, g3.imp id fun ⟨p', hp', k⟩ => ⟨p', List.mem_cons_of_mem _ hp', k⟩, by omega⟩
      rcases List.mem_cons.1 hp' with rfl | hp'
      · exact absurd ⟨x1, x2⟩ c
      · exact g2 p' hp' x1 x2

/-- **Equation (high-query) with its time**: "The rectangle is good, so a query is the best offer of all pivots …  It is found in `Õ(R³)` time, without looking at any piece."  `ps` lists the pivots of all layers (`Q` layers with at most `N`
pivots each; the text has `N ≤ R³` and `Q = O(log n)`), and `κ` is the time to read one value of a stored profile (`Õ(1)`).  The value is `T(x,z)`, in at most `Q N (2κ+1) + 1` steps.
Difference: that both profiles are right is the hypothesis `hs`; `layer_routes_time` proves it for both routes of every layer. -/
theorem high_query_time {Q N : ℕ} {χ : Fin Q → ℕ} (hP : OneEach P) {P₀ : Finset Pt} {Pm W : ℕ} {η : Term} (hη : η ∈ terms P₀ 0 X Pm W 0 n) (hh : η.isHigh)
    (hg : η.Good P₀ 0 X W χ P) (hm : η.Mem P₀ 0 X W x z) {ps : List Pt} {ts : List (TPivot ρ)}
    (hps : ∀ p, p ∈ ps ↔ ∃ q, p ∈ layer P₀ 0 X (η.x₁ P₀ 0 X W) (η.z₂ P₀ 0 X W) (χ q)) (len : ps.length ≤ Q * N)
    (hs : List.Forall₂ (PivotSim K κ P X n (η.x₁ P₀ 0 X W) (η.z₂ P₀ 0 X W)) ps ts) :
    (offersT K n x z ts 0).val = tr P 0 X x z ∧ (offersT K n x z ts 0).cost ≤ Q * N * (2 * κ + 1) + 1 := by
  obtain ⟨g1, g2, g3, g4⟩ := offersT_spec (P := P) (X := X) (lo_le hm.1) (le_hi hm.2.1) 0 hs
  obtain ⟨⟨q, p, hp, x1, x2, e⟩, top⟩ := eq_high_query hP hη hh hg hm
  refine ⟨le_antisymm ?_ ?_, g4.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ len) _)⟩
  · rcases g3 with g3 | ⟨p', hp', y1, y2, k⟩
    · rw [g3]; positivity
    · obtain ⟨q', hq'⟩ := (hps p').1 hp'
      rw [k]; exact_mod_cast top ⟨q', p', hq', y1, y2, rfl⟩
  · rw [e]; exact g2 p ((hps p).2 ⟨q, hp⟩) x1 x2

end RangeLIS.PaperText.Below
