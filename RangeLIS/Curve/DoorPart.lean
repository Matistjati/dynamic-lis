import RangeLIS.Curve.DoorPartK

/-!
# E1: `DoorPart`, for the repaired price of `Rates.Door.Good`

**Paper:** `lem:query`, `lem:assignments`.

With `K * PC` in `Rates.Door.Good` `door_part` is `DoorPart` itself, for every step that uses `doorT` and has E2 (`NearPart`).
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps

namespace Rates

/-- A factor of the prices goes into the constant. -/
theorem Door.Good.up {Q : Door} {G : History} {s S K c J q : ℕ} {PC : Term → ℕ} (h : Q.Good G s S (fun C => c * PC C) K J q) {K' : ℕ} (hK : K ≤ K') (hc : K * c ≤ K') : Q.Good G s S PC K' J q := by
  have pt : ∀ {f : List (ℤ × ℤ) → Steps (List ℤ)} {M : BelowHalf.Meet.Mat} {ok : ℤ → ℤ → Prop} (C : Term), Points f M ok K (K * (c * PC C)) → Points f M ok K' (K' * PC C) := fun C k L a b =>
    ⟨(k L a b).1, (k L a b).2.trans (Nat.add_le_add (Nat.mul_le_mul_right _ hK) (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hc))⟩
  refine ⟨fun x j h1 h2 h3 => ?_⟩
  obtain ⟨a, g, hg, hC, ho, m⟩ := h.find x j h1 h2 h3
  refine ⟨a.trans hK, g, hg, hC, ho, ?_⟩
  cases hk : (Q.find x j).val.2 with
  | direct => rw [hk] at m; exact ⟨m.1, m.2.trans hK⟩
  | low => rw [hk] at m; exact ⟨m.1, pt _ m.2⟩
  | few =>
    rw [hk] at m
    obtain ⟨m1, m2, ps, A, B, m3, m4⟩ := m
    exact ⟨m1.trans hK, m2.trans hK, ps, A, B, m3, fun l hl => ⟨(m4 l hl).1, (m4 l hl).2.trans (Nat.mul_le_mul_right _ hK)⟩⟩
  | high =>
    rw [hk] at m
    obtain ⟨m0, m1, m2, ps, A, B, m3, m4⟩ := m
    refine ⟨m0, m1.trans hK, m2.trans hK, ps, A, B, m3, fun l hl => ?_⟩
    obtain ⟨⟨u1, u2, u3⟩, u4, u5⟩ := m4 l hl
    exact ⟨⟨u1, u2.trans (Nat.mul_le_mul_right _ hK), u3.trans (Nat.mul_le_mul_right _ hK)⟩, pt _ u4, pt _ u5⟩

end Rates

namespace Ind

open RangeLIS.PaperText.Below (bits)

/-- **E1, E2: the door of every step that uses the program.** -/
theorem door_part (B : ℕ) {Φ : Step} (Ψ : Sense Φ) (E : Doors Φ) (hn : NearPart B Ψ E) : DoorPart B Φ Ψ := by
  obtain ⟨b, hb⟩ := door_part_k B Ψ E hn
  refine ⟨2 * b, fun p st κ₀ K K' A A' Z Z' W r hB hs h k D hk t h1 h2 => ?_⟩
  have hL := one_le_bits p.n
  have hK : 1 ≤ K := (Nat.one_le_pow _ _ (by omega)).trans (hB.read.1.trans hB.read.2)
  obtain ⟨c, hc⟩ : ∃ c, c = (2 * bits p.n) ^ b * K ^ b := ⟨_, rfl⟩
  have c1 : 1 ≤ c := hc ▸ Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos hK)
  have c2 : c * c ≤ K' := le_trans (le_of_eq (by rw [hc]; ring)) hB.up
  have B' := hB.less (b' := b) (by omega)
  have G := hb p st κ₀ K c A A' Z Z' W r ⟨B'.par, B'.deep, B'.place, B'.read, hc.ge⟩ hs h k D hk t h1 h2
  exact G.up ((Nat.le_mul_of_pos_left _ c1).trans c2) c2

end Ind

end RangeLIS.Curve
