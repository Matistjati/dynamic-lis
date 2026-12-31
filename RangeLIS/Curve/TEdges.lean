import RangeLIS.Curve.TStanding

/-!
# T2: the four lines of a high cell between any two dates, `edgesGood`

**Paper:** `lem:adoptions`, `lem:edges`.

"at each date and each `j` more than half the layers give exactly `T_t(x_*,j)-T_u(x_*,j)`"; "For a fixed terminal reverse the orders of pivots and starts …. Then all preceding arguments apply verbatim."
* `Standing.few`: at most one of 100 layers misses a pair.
* **`edgesGood`**: `edgeGood` for the four ends, the lines along `X` turned back by `backR`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps
open RangeLIS.BelowHalf.Meet (Mat Shape)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (Cheap)

variable {z : Box} {E : List StandLayer} {T : ℕ → Mat} {A C : StandLayer → ℕ → Mat} {ht : StandLayer → ℤ → ℤ} {ev : ℕ → ℕ} {at_ : StandLayer → ℕ → ℕ} {birth now n κ φ Pa H η : ℕ} {Λ : ℤ}

theorem Standing.few (h : Standing z E T A C ht ev at_ birth now n κ φ Pa H η Λ) {s : ℕ} {x j : ℤ} (hs : birth ≤ s) (hs' : s ≤ now) (hz : z.Has x j) {Q : StandLayer → Prop} (hQ : ∀ l ∈ E, HasContact T A C ht l s x j → Q l) :
    100 * Nat.card {γ : Fin E.length // ¬ Q (E.get γ)} ≤ E.length := by
  have le : Nat.card {γ : Fin E.length // ¬ Q (E.get γ)} ≤ Nat.card {γ : Fin E.length // ¬ HasContact T A C ht (E.get γ) s x j} :=
    Nat.card_le_card_of_injective (fun γ => ⟨γ.1, fun c => γ.2 (hQ _ (List.get_mem E γ.1) c)⟩) fun γ γ' e => Subtype.ext (congrArg (fun q => q.1) e)
  exact (Nat.mul_le_mul h.sample le).trans (h.cover s x j hs hs' hz)

set_option maxHeartbeats 800000 in
/-- **The edge comparisons.** -/
def edgesGood : {P // EdgesGood P} := by
  obtain ⟨P₁, h₁⟩ := acrossGood
  obtain ⟨P₂, h₂⟩ := edgeGood
  obtain ⟨P₃, h₃⟩ : Cheap fun n κ => P₂.unit n (5 * P₁.unit n κ + 2 * κ + 20) + 8 := by cheap
  obtain ⟨P₄, h₄⟩ : Cheap fun n κ => 5 * P₁.unit n κ + 2 * κ + 21 := by cheap
  refine ⟨⟨P₃.c * P₄.c, P₃.e + P₄.e⟩, fun n κ φ Pa H η birth now Λ z E T A C ht ev at_ h u t hu hut ht' s => ?_⟩
  have h₃ := h₃ n κ
  have h₄ := h₄ n κ
  beta_reduce at h₃ h₄
  obtain ⟨m0, z1, z2, z3, z4⟩ := h.some
  obtain ⟨o1, o2⟩ := h.ends_in s
  have pa : 1 ≤ Pa := (h.legs _ (List.getElem_mem m0)).2.1.allow.2
  -- along `Z`
  obtain ⟨a1, a2, a3⟩ := h₂ StandLayer n (5 * P₁.unit n κ + 2 * κ + 20) (φ + 2) Pa H birth now z.c₁ z.c₂ E (fun l => l.fromStart z s) (fun l u p => A l u (ends z false s) p) C ev (lastOf at_) (fun u j => T u (ends z false s) j) z2
    (fun l hl => ⟨⟨rfl, rfl⟩, fun hr => h.start_good h₁ hl s hr⟩) m0 (fun v j v1 v2 j1 j2 => h.few v1 v2 ⟨o1, j1, j2⟩ (Q := fun l => (l.fromStart z s).Gets (fun p => A l v (ends z false s) p) (C l v) j (T v (ends z false s) j)) fun l hl c => h.start_gets hl s v1 v2 ⟨j1, j2⟩ c)
    u t (ends z false s) hu hut ht' (((h.masks u t hu hut ht').cut o1.1 o1.2 le_rfl le_rfl).congr fun p j f => by
      obtain ⟨⟨f1, f2⟩, -⟩ := feas_full.1 f
      obtain rfl := le_antisymm f2 f1; rfl) pa
  -- along `X`, turned
  obtain ⟨b1, b2, b3⟩ := h₂ StandLayer n (5 * P₁.unit n κ + 2 * κ + 20) (φ + 2) Pa H birth now (-z.r₂) (-z.r₁) E (fun l => l.fromEnd z s) (fun l u q => C l u (-q) (ends z true s)) (fun l u => back (A l u)) ev (lastOf at_) (fun u y => T u (-y) (ends z true s)) (neg_le_neg z1)
    (fun l hl => ⟨⟨rfl, rfl⟩, fun hr => h.end_good h₁ hl s (neg_le_neg_iff.1 hr)⟩) m0 (fun v y v1 v2 y1 y2 => h.few v1 v2 ⟨⟨by omega, by omega⟩, o2⟩ (Q := fun l => (l.fromEnd z s).Gets (fun q => C l v (-q) (ends z true s)) (back (A l v)) y (T v (-y) (ends z true s))) fun l hl c => h.end_gets hl s v1 v2 ⟨by omega, by omega⟩ c)
    u t (-ends z true s) hu hut ht' (((back_masks (h.masks u t hu hut ht')).cut (neg_le_neg o2.2) (neg_le_neg o2.1) le_rfl le_rfl).congr fun p j f => by
      obtain ⟨⟨f1, f2⟩, -⟩ := feas_full.1 f
      obtain rfl := le_antisymm f2 f1
      simp only [back, neg_neg]) pa
  obtain ⟨c1, c2, c3⟩ := backR_runs b1 (neg_le_neg z1)
  -- the price
  set k := evs ev u t
  set m := E.length
  set κ' := 5 * P₁.unit n κ + 2 * κ + 20
  set q := (φ + 3) * (m + 1) ^ 2 * (Pa + k) with hq
  have q1 : m + 1 + (Pa + k) ≤ 2 * q := by
    have s1 : 1 ≤ (m + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have s2 : m + 1 ≤ (m + 1) ^ 2 := Nat.le_self_pow two_ne_zero _
    have s3 : (m + 1) ^ 2 * (Pa + k) ≤ q := by rw [hq, mul_assoc]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have s4 : m + 1 ≤ (m + 1) ^ 2 * (Pa + k) := s2.trans (Nat.le_mul_of_pos_right _ (by omega))
    have s5 : Pa + k ≤ (m + 1) ^ 2 * (Pa + k) := Nat.le_mul_of_pos_left _ s1
    omega
  have key : P₂.unit n κ' * (κ' + 1) * (φ + 2 + 1) * (m + 1) ^ 2 * (Pa + k) + 8 * q ≤ Price.unit ⟨P₃.c * P₄.c, P₃.e + P₄.e⟩ n κ * (κ + 1) * (φ + 3) * (m + 1) ^ 2 * (Pa + k) := by
    have e1 : Price.unit ⟨P₃.c * P₄.c, P₃.e + P₄.e⟩ n κ * (κ + 1) = P₃.unit n κ * P₄.unit n κ := by simp only [Price.unit, pow_add]; ring
    have e2 : (P₂.unit n κ' + 8) * (κ' + 1) ≤ P₃.unit n κ * P₄.unit n κ := Nat.mul_le_mul h₃ h₄
    have e3 : P₂.unit n κ' * (κ' + 1) + 8 ≤ (P₂.unit n κ' + 8) * (κ' + 1) := by rw [Nat.add_mul]; omega
    calc _ = (P₂.unit n κ' * (κ' + 1) + 8) * q := by rw [hq]; ring
      _ ≤ (P₃.unit n κ * P₄.unit n κ) * q := Nat.mul_le_mul_right _ (e3.trans e2)
      _ = _ := by rw [e1, hq]; ring
  have v1 : edgesT z E u t true s = (do let L ← mapL (fun l : StandLayer => l.fromStart z s) E; edgeT z.c₁ z.c₂ L u t) := by simp only [edgesT, if_true]
  have v2 : edgesT z E u t false s = (do let L ← mapL (fun l : StandLayer => l.fromEnd z s) E; let r ← edgeT (-z.r₂) (-z.r₁) L u t; backR r) := by simp only [edgesT, Bool.false_eq_true, if_false]
  refine ⟨⟨?_, ?_⟩, fun a => ?_⟩
  · rw [v2]; simp only [val_bind, val_mapL]
    simpa only [neg_neg] using c1
  · rw [v1]; simp only [val_bind, val_mapL]; exact a1
  · cases a
    · rw [v2]; simp only [val_bind, cost_bind, val_mapL, cost_mapL, c2, c3]
      exact ⟨b2, by omega⟩
    · rw [v1]; simp only [val_bind, cost_bind, val_mapL, cost_mapL]
      exact ⟨a2, by omega⟩

end RangeLIS.Curve
