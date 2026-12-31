import RangeLIS.Machine.BelowWork
import RangeLIS.Machine.BelowStoreState
import RangeLIS.Machine.BelowRoomNum
import RangeLIS.BelowHalf.SizeClosed

/-!
# The hypotheses of `SafeOk` can hold together, for states that the program reaches

`SafeOk` (`BelowRoomClaim.lean`; proved in `BelowJoin.lean`) says: under `Wide`, for a state that is stored in the machine and an operation in range, the conditions of the programs hold. It would say nothing if no state
met its hypotheses.

**`safe_possible`**: with the constants `K`, `e` of the counted theorem; for every `G`, every array of `n ≥ 1` numbers up to `B`, and at most `n ^ a` assignments in range, fixed in advance: there is a tape such that
* every assignment has a phase, and every phase edits the state of a term in a live epoch (`Busy`, `BelowWork.lean`): so these are not states of a sampled index that was given up;
* for every word size `W · bits n B` with `W` large enough there is a setting of the machine with `Wide`, in which the states after all prefixes of the assignments are stored.
These are all hypotheses of `SafeOk.start`, `.assign`, `.ask` except that the operation is in range (`n ≥ 1`, so there is one); the `example`s use them so.

What this does NOT say:
* that the states are stored for the `W` of the theorem: here `W` may depend on `n`, `B`, the array and the assignments. For the `W` of the theorem only `Wide` is shown (`wide_exists`, `BelowRoomTest.lean`); that the states are
  stored there too is a part of the simulation (`run_space`), which uses `SafeOk`.
* which branch inside a term is taken. `SafeOk` itself is proved elsewhere (`safe_ok`).
-/

set_option autoImplicit false

namespace RangeLIS.Machine.BelowPossible

open Filter
open RangeLIS.BelowHalf RangeLIS.BelowHalf.Frame
open RangeLIS.BelowHalf.Odds (numBits)
open RangeLIS.Machine.BelowRoom (stateAt ledgerAt play₀ reach_play Wide topQ SafeOk setting_of bits_pos)
open RangeLIS.Machine.BelowStore (large large_iff state_rep Big)
open Final (bits)

variable {K e a c : ℕ} {A : List ℤ}

/-- **All numbers of the state after some assignments are listed**, by `stored_small`. -/
theorem words_at (hA : 1 ≤ A.length) (ω : List Bool) {as : List (ℕ × ℤ)} (h : ∀ x ∈ as, x.1 < A.length) : ∃ B₀ C₀, Words.state B₀ C₀ (stateAt K e a c ω A as) := by
  have valid : (play₀ as).Valid A.length := fun seen q hq => by
    obtain ⟨x, h1, rfl⟩ := Option.map_eq_some_iff.1 hq
    exact h x (List.mem_of_getElem? h1)
  have small := (stored_small K e a c A hA ω valid as.length).1
  obtain ⟨g, r⟩ := remembers_ok epochS K e a c ω A hA valid as.length
  have h2 := reach_play (rangeLisS K e a c) as as [] ((rangeLisS K e a c).start ω A).val [] rfl rfl
  change Remembers epochS K e a c ω A ((rangeLisS K e a c).reach (play₀ as) as.length ((rangeLisS K e a c).start ω A).val []).1 ((rangeLisS K e a c).reach (play₀ as) as.length ((rangeLisS K e a c).start ω A).val []).2 _ _ g _ at r
  rw [h2] at r
  have h3 : g = ledgerAt K e a c ω A as := r.led
  have h4 : ((rangeLisS K e a c).reach (play₀ as) as.length ((rangeLisS K e a c).start ω A).val []).1 = stateAt K e a c ω A as := Prod.ext r.file (r.frame.trans (congrArg Prod.fst h3))
  exact ⟨_, _, h4 ▸ small⟩

/-- **`Wide` and the stored states together**, for any constants of the limits and any tape. -/
theorem stored_large (K e a c G n B : ℕ) (hA : A.length = n) (hn : 1 ≤ n) (ω : List Bool) {as : List (ℕ × ℤ)} (h : ∀ x ∈ as, x.1 < n) : ∃ W₀, ∀ W ≥ W₀, ∃ σ : Setting, Sim.Matches σ ⟨W * bits n B, []⟩ ∧
    Wide σ K e a c G n B ∧ ∀ pre, pre <+: as → ∃ w, Below.StateR σ (stateAt K e a c ω A pre) w := by
  subst hA
  have all : ∀ᶠ σ in large, ∀ pre ∈ {pre | pre <+: as}, ∃ w, Below.StateR σ (stateAt K e a c ω A pre) w := by
    refine (eventually_all_finite ((List.finite_toSet as.inits).subset fun pre hp => (List.mem_inits _ _).2 hp)).2 fun pre hp => ?_
    obtain ⟨B₀, C₀, k⟩ := words_at (K := K) (e := e) (a := a) (c := c) hn ω fun x hx => h x (List.IsPrefix.subset hp hx)
    obtain ⟨w, hw⟩ := state_rep k
    exact hw.mono fun σ s => ⟨w, s⟩
  obtain ⟨N, key⟩ := large_iff.1 all
  have ℓ := bits_pos A.length B
  refine ⟨1024 + 2 * (G + N) + 8 * (Nat.log 2 (topQ K e a c + 1) + 1), fun W hW => ?_⟩
  obtain ⟨σ, ag, tight, whole, lim, slow, room⟩ := setting_of (W := W) (G := G + N) (Q := topQ K e a c) ℓ (by omega) (by omega) (by omega)
  have big : N ≤ σ.lim := by
    rw [lim]
    exact ((Nat.le_add_left N G).trans (Nat.le_mul_of_pos_right _ ℓ)).trans Nat.lt_two_pow_self.le
  have long : N ≤ σ.L := by
    have e : σ.L = W * bits A.length B := ag.word
    rw [e]
    exact (show N ≤ W by omega).trans (Nat.le_mul_of_pos_right _ ℓ)
  exact ⟨σ, ag, ⟨tight, whole, slow, room, no_tape ag, lim ▸ Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))⟩, key σ ⟨slow, long, big⟩⟩

/-- **All hypotheses of `SafeOk` together**, for the states of a run in which every assignment works. -/
theorem safe_possible (a c : ℕ) : ∃ K e : ℕ, Headline.BelowHalfFor a c (rangeLisS K e a c) (Headline.Stores epochS K e a c) ∧
    ∀ (G n B : ℕ) (A : List ℤ), A.length = n → 1 ≤ n → ∀ as : List (ℕ × ℤ), (∀ x ∈ as, x.1 < n ∧ |x.2| ≤ B) → as.length ≤ n ^ a →
      ∃ ω : List Bool, ω.length = numBits a c n ∧ Busy K e a c ω A as ∧ ∃ W₀, ∀ W ≥ W₀, ∃ σ : Setting, Sim.Matches σ ⟨W * bits n B, []⟩ ∧ Wide σ K e a c G n B ∧
        ∀ pre, pre <+: as → ∃ w, Below.StateR σ (stateAt K e a c ω A pre) w := by
  obtain ⟨K, e, head, run⟩ := works_run a c
  refine ⟨K, e, head, fun G n B A hA hn as has len => ?_⟩
  subst hA
  obtain ⟨ω, h1, h2⟩ := run A hn as (fun x hx => (has x hx).1) len
  exact ⟨ω, h1, h2, stored_large K e a c G A.length B rfl hn ω fun x hx => (has x hx).1⟩

/-! ### These are the hypotheses of `SafeOk`, word for word -/

example {σ : Setting} {G n B : ℕ} (ok : SafeOk K e a c G) {ω : List Bool} (w : Wide σ K e a c G n B) (hA : A.length = n) (hn : 1 ≤ n) (hB : ∀ y ∈ A, |y| ≤ B) (hω : ω.length = numBits a c n) {as : List (ℕ × ℤ)}
    (has : ∀ x ∈ as, x.1 < n ∧ |x.2| ≤ B) (st : ∀ pre, pre <+: as → ∃ w, Below.StateR σ (stateAt K e a c ω A pre) w) :
    C.RangeLIS.BelowHalf.Frame.Layers.startG.Safe σ K e a c ω A ∧ ∀ pre, pre <+: as →
      (∀ x v, x < n → |v| ≤ (B : ℤ) → Below.AssignSafe σ K e a c (stateAt K e a c ω A pre) x v) ∧ ∀ l r, l ≤ n → r < n → Below.AskSafe σ K e a c (stateAt K e a c ω A pre) l r :=
  ⟨ok.start σ n B ω A w hA hn hB hω, fun pre hp => ⟨fun x v => ok.assign σ n B ω A w hA hn hB hω pre (fun y hy => has y (hp.subset hy)) (st pre hp) x v,
    fun l r => ok.ask σ n B ω A w hA hn hB hω pre (fun y hy => has y (hp.subset hy)) (st pre hp) l r⟩⟩

/-- An instance of the assumptions: one cell, one assignment, `a = 1`. -/
example (c : ℕ) : ∃ (K e : ℕ) (ω : List Bool), Busy K e 1 c ω [0] [(0, 1)] := by
  obtain ⟨K, e, -, h⟩ := safe_possible 1 c
  obtain ⟨ω, -, b, -⟩ := h 0 1 1 [0] rfl le_rfl [(0, 1)] (by simp) (by simp)
  exact ⟨K, e, ω, b⟩

end RangeLIS.Machine.BelowPossible
