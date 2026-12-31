import RangeLIS.Machine.BelowRoom

/-!
# The setting of the third theorem exists

`wide_exists`: for every `G` there is a word size `W · bits` such that a real machine of `Statement.lean` has a setting that is `Wide` (`BelowRoomClaim.lean`). So `SafeOk` is not about an empty set of settings.
-/

open RangeLIS RangeLIS.Machine RangeLIS.Machine.BelowRoom

/-- `Wide` is not empty: the constant `W` of the word size is chosen before `n` and `B`, as in the theorem, and every larger one is good too. -/
theorem wide_exists (K e a c G : ℕ) : ∃ W₀, ∀ W ≥ W₀, ∀ n B : ℕ, ∃ σ, Sim.Matches σ ⟨W * RangeLIS.Final.bits n B, []⟩ ∧ Wide σ K e a c G n B := by
  refine ⟨1024 + 2 * G + 8 * (Nat.log 2 (topQ K e a c + 1) + 1), fun W hW n B => ?_⟩
  obtain ⟨σ, ag, tight, whole, lim, slow, room⟩ := setting_of (W := W) (G := G) (Q := topQ K e a c) (bits_pos n B) (by omega) (by omega) (by omega)
  exact ⟨σ, ag, tight, whole, slow, room, no_tape ag, lim.ge⟩
