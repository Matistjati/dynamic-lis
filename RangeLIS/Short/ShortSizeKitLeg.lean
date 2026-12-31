import RangeLIS.Short.ShortSizeKitNum
import RangeLIS.Short.AdvanceKit

/-!
# Short proof, sizes of the numbers in the desks, 4: **`legKit.Sized KitNum`**

**Paper:** `sec:formal`, "The size of the numbers".  The numbers in the desk of a leg calculation at the date `u` are at most `(n + u + 2)^19`.  The exponent does not depend on `b` or on the exponent of the views.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Steps
open RangeLIS.Curve hiding Place
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L)

/-- **The numbers in the desk of a leg calculation are polynomial**, for every program that does what lem:group-intervals says: the clauses of the contract (the proof of `legKitOf_ok`, with `Laws`), and the numbers. -/
theorem legKitOf_sized {gi : Intervals} (hgi : IntervalsOk gi) : (legKitOf gi).Sized KitNum := fun b => by
  obtain ⟨β, h₁⟩ := birth_ok
  obtain ⟨γ, h₂⟩ := prof_cheap β
  obtain ⟨a₀, h₃⟩ := inv_advance hgi b β
  refine ⟨γ + a₀, 19, fun a => ?_⟩
  obtain ⟨K₀, h₄⟩ := h₃ a
  obtain ⟨e, h₅⟩ := inv_cold β a
  obtain ⟨K, eK⟩ : ∃ K, K = K₀ + e := ⟨_, rfl⟩
  obtain ⟨m, h₆⟩ := h₄ K (by omega)
  obtain ⟨E, h₇⟩ := inv_desk β K a
  refine ⟨γ + a₀ + (β + 2) + e + m + E, by omega, fun C W u G T s => AInv b β K C W u G T s, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun C W u G T s M nm i h => inv_num i nm h⟩
  · exact fun C W u G T s i hG hT => (h₇ i hG hT).mono (Text.pow_mono _ (by omega))
  · exact fun C W u G T s i => (h₂ i C.t le_rfl).mono (Text.pow_mono _ (by omega))
  · exact fun C W u G G' T T' s i F sub => inv_follows i F sub
  · intro C W now trans src i₀ G hW hn ok cuts kind hs ht r
    obtain ⟨i, c⟩ := h₁ b K C W now trans src i₀ G hW hn ok cuts kind hs ht
    exact ⟨i, c.trans (Nat.mul_le_mul_right _ (Text.pow_mono _ (by omega)))⟩
  · intro C W u G T s f j τ i _ _ hG f1 f2 ej hf r
    obtain ⟨i', c⟩ := h₅ (K := K) (by omega) i hG f1 f2 ej hf
    exact ⟨i', c.trans (Nat.mul_le_mul_right _ (Text.pow_mono _ (by omega)))⟩
  · intro C W u D X s src trans v i₀ k ω i hW hn ok d1 d2 k1 kind tr hv pt ht hp r
    subst tr
    obtain ⟨i', S, c⟩ := h₆ i ok d1 d2 k1 kind pt ht hp
    have up : L W.n ^ a₀ ≤ L W.n ^ (γ + a₀) := Text.pow_mono _ (by omega)
    exact ⟨fun G' T F sub => inv_follows i' F sub, S.larger up up (Nat.mul_le_mul_right _ up) (Nat.mul_le_mul_right _ up), c.trans (Nat.mul_le_mul_right _ (Text.pow_mono _ (by omega)))⟩

/-- **`C*.lean`, sizes.** -/
theorem legKit_sized : legKit.Sized KitNum := legKitOf_sized intervals_ok
theorem legKitG_sized : legKitG.Sized KitNum := legKitOf_sized intervalsG_ok

end RangeLIS.Short
