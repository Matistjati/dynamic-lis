import RangeLIS.Machine.CubeRoom

/-!
# From the space between two assignments to `Final.Play` with `n · b` pairs

`room_play`: a run by certificates (`Sim.EvPlay`: this is the side of the running time) in which every assignment takes at most `t` steps, and preprocessing `t₀`, is a run of `Statement.lean` (`Final.Play`) with at most
`S` pairs **at every moment**, if `S` is at least `need c N t₀ t`. The constant `c` depends on the two programs only.

`need_le`: if `t ≤ n ^ (1 / 3) · b₀` and `t₀ ≤ n · b₀` with `b₀ = C₀ · bits ^ C₀`, then `need c n t₀ t ≤ n · b` for `b = C · bits ^ C`, for every `C` from some number on, which depends on `c` and `C₀` only. This is the
space clause of `WholeLIS`.

What they do NOT say: that there is such a run in time (`EvPlay` and the two bounds are hypotheses); see also the head of `CubeRoom.lean`.
-/

set_option autoImplicit false
set_option maxRecDepth 20000

namespace RangeLIS.Machine.CubeRoom

open DynLIS.CubeOuter (side)
open DirectLIS (repetitions)
open Final (Heap Event Within Play Run bits cell listOf)
open Final.Word
open Sim

/-- The pairs that are enough: between two assignments, and inside one of them or in preprocessing. -/
def need (c N t₀ t : ℕ) : ℕ := c * (N + side (N + 3) ^ 2 + t₀ + side (N + 3) ^ 2 * (t + 1) + 1) + 3 * t + 4

theorem run_more {M : Final.Machine} {p : Final.Word} {policy : List ℤ → Final.Op} {S S' : ℕ} (le : S ≤ S') : ∀ (s : ℕ) {h : Heap} {d : Final.Word} {seen : List ℤ} {es : List Event},
    Run M p policy S s h d seen es → Run M p policy S' s h d seen es
  | 0, _, _, _, _, e => e
  | s + 1, _, _, _, _, ⟨t, h', v, d', z, es', r, h1, h2, h3⟩ => ⟨t, h', v, d', z, es', ⟨r.1, fun i hi s e => (r.2 i hi s e).mono (fun _ => id) le⟩, h1, h2, run_more le s h3⟩

/-- **Certificates give `Final.Play` with this space**, on the tape of the setting. -/
theorem room_play : ∀ I P : Final.Tree, I.val = initU → P.val = progV → ∃ c : ℕ, ∀ (q : ℕ) (σ : Setting) (L : ℕ) (tape : List ℕ), Matches σ ⟨L, tape⟩ → σ.W = σ.L → σ.Slow 2 → σ.Room topQ →
    ∀ (A : List (Option ℤ)) (N B s t₀ t S : ℕ) (words : ℕ → ℕ) (policy : List ℤ → Final.Op) (es : List Event), A.length = N → (∀ y, some y ∈ A → σ.fits y) → σ.fits B → Prep σ N q →
      let T := side (N + 3); let R := repetitions (N + 3) q
      OnTape σ R words → StartSafe σ T R B (table words T R) A → (startTop q words A B).cost ≤ σ.lim → Along σ words T R policy s (startTop q words A B).val.2.2 [] →
      EvPlay L σ σ I P (.pair (.num B) (.num q)) A policy t₀ s es → (∀ e ∈ es, e.time ≤ t) → need c N t₀ t ≤ S → Play L tape tape I P (.pair (.num B) (.num q)) A policy t₀ S s es := by
  intro I P hI hP
  obtain ⟨c, hc⟩ := room I P hI hP
  refine ⟨c + (I.pairs + P.pairs) + 5, ?_⟩
  intro q σ L tape ag whole slow roomy A N B s t₀ t S words policy es hN hA hB prep T R onTape safe le along play ht hS
  obtain ⟨f1, f2, f3, h', d, r, r'⟩ := play.heap ag ag
  have between := hc q σ _ ag whole slow roomy A N B s t₀ t words policy hN hA hB prep onTape safe le along h' d es r r' ht
  have w0 : Within #[] [] 0 := within_iff.2 ⟨∅, by simp, by simp, fun a ha => by simp at ha⟩
  have w := within_load (Final.Tree.pair (listOf (A.map cell)) (.pair (.num B) (.num q))) (within_load P (within_load I w0))
  have r₀ := (r.within (w.mono (ds' := [_, _]) (fun w hw => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢; tauto) le_rfl)).1
  unfold need at hS
  have split : ∀ X : ℕ, (c + (I.pairs + P.pairs) + 5) * (X + 1) = c * (X + 1) + (I.pairs + P.pairs) * (X + 1) + 5 * X + 5 := fun X => by ring
  have more : ∀ X : ℕ, I.pairs + P.pairs ≤ (I.pairs + P.pairs) * (X + 1) := fun X => Nat.le_mul_of_pos_right _ (by omega)
  rw [split] at hS
  have m := more (N + T ^ 2 + t₀ + T ^ 2 * (t + 1))
  change c * (N + T ^ 2 + t₀ + T ^ 2 * (t + 1) + 1) + (I.pairs + P.pairs) * (N + T ^ 2 + t₀ + T ^ 2 * (t + 1) + 1) + 5 * (N + T ^ 2 + t₀ + T ^ 2 * (t + 1)) + 5 + 3 * t + 4 ≤ S at hS
  have start : 0 + I.pairs + P.pairs + (Final.Tree.pair (listOf (A.map cell)) (.pair (.num B) (.num q))).pairs + 3 * t₀ ≤ S := by
    have := input_pairs A
    simp only [Final.Tree.pairs]
    omega
  have same : c * (N + T ^ 2 + t₀ + T ^ 2 * (t + 1) + 1) = c * (N + side (N + 3) ^ 2 + t₀ + side (N + 3) ^ 2 * (t + 1) + 1) := rfl
  exact ⟨f1, f2, f3, h', d, ⟨r₀.1, fun i hi s e => (r₀.2 i hi s e).mono (fun _ => id) start⟩, run_more (by omega) s (between.run s)⟩

/-! ### The arithmetic -/

theorem one_le_bits (n B : ℕ) : 1 ≤ bits n B := Nat.le_add_left _ _

/-- A constant factor goes into the power of the logarithm. -/
theorem absorb {C₀ D C β : ℕ} (hβ : 1 ≤ β) (h : D * C₀ + C₀ ≤ C) : D * (C₀ * β ^ C₀) ≤ C * β ^ C := by
  calc D * (C₀ * β ^ C₀) = D * C₀ * β ^ C₀ := by ring
    _ ≤ C * β ^ C := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hβ (by omega))

/-- **The space is `n b`** up to a constant, if one assignment takes `n ^ (1 / 3) b` steps and preprocessing `n b`. -/
theorem need_core (c : ℕ) {b n t₀ t : ℕ} (b1 : 1 ≤ b) (hn : 2 ≤ n) (ht : (t : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) * (b : ℕ)) (ht₀ : t₀ ≤ n * b) : need c n t₀ t ≤ n * ((78 * c + 7) * b) := by
  -- the side of a grid
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (n : ℝ) ^ (1 / 3 : ℝ) := ⟨_, rfl⟩
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have r1 : 1 ≤ r := hr ▸ Real.one_le_rpow n1 (by norm_num)
  have cube : r ^ 3 = n := by rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]; norm_num
  have side_ : (side (n + 3) : ℝ) ≤ 5 * r := hr ▸ DynLIS.CubeOuter.O8.side_real hn
  rw [← hr] at ht
  have b1' : (1 : ℝ) ≤ b := by exact_mod_cast b1
  have square : (side (n + 3) : ℝ) ^ 2 ≤ 25 * r ^ 2 := by
    calc (side (n + 3) : ℝ) ^ 2 ≤ (5 * r) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) side_ 2
      _ = _ := by ring
  have s1 : ((side (n + 3) ^ 2 : ℕ) : ℝ) ≤ 25 * (n * b) := by
    push_cast
    calc (side (n + 3) : ℝ) ^ 2 ≤ 25 * (r ^ 2 * 1) := by linarith
      _ ≤ 25 * (r ^ 2 * (r * (b : ℝ))) := by gcongr; nlinarith
      _ = 25 * ((n : ℝ) * (b : ℝ)) := by rw [← cube]; ring
  have s2 : ((side (n + 3) ^ 2 * t : ℕ) : ℝ) ≤ 25 * (n * b) := by
    push_cast
    calc (side (n + 3) : ℝ) ^ 2 * (t : ℝ) ≤ 25 * r ^ 2 * (r * (b : ℝ)) := by gcongr
      _ = 25 * ((n : ℝ) * (b : ℝ)) := by rw [← cube]; ring
  have s3 : (t : ℝ) ≤ n * b := by
    calc (t : ℝ) ≤ 1 * (r * (b : ℝ)) := by linarith
      _ ≤ r ^ 2 * (r * (b : ℝ)) := by gcongr; nlinarith
      _ = (n : ℝ) * (b : ℝ) := by rw [← cube]; ring
  have s1' : side (n + 3) ^ 2 ≤ 25 * (n * b) := by exact_mod_cast s1
  have s2' : side (n + 3) ^ 2 * t ≤ 25 * (n * b) := by exact_mod_cast s2
  have s3' : t ≤ n * b := by exact_mod_cast s3
  have s4 : n ≤ n * b := Nat.le_mul_of_pos_right _ b1
  have total : n + side (n + 3) ^ 2 + t₀ + side (n + 3) ^ 2 * (t + 1) + 1 ≤ 78 * (n * b) := by rw [Nat.mul_add, Nat.mul_one]; omega
  have e : n * ((78 * c + 7) * b) = c * (78 * (n * b)) + 7 * (n * b) := by ring
  have := Nat.mul_le_mul_left c total
  unfold need
  omega

/-- **The space is `n · polylog`.** `t`: one assignment, `t₀`: preprocessing. -/
theorem need_le (c C₀ : ℕ) (h₀ : 1 ≤ C₀) : ∃ C₁ : ℕ, ∀ C ≥ C₁, ∀ (n B t₀ t : ℕ), 2 ≤ n → (t : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) * (C₀ * bits n B ^ C₀ : ℕ) → t₀ ≤ n * (C₀ * bits n B ^ C₀) →
    need c n t₀ t ≤ n * (C * bits n B ^ C) :=
  ⟨(78 * c + 7) * C₀ + C₀, fun _ hC n B _ _ hn ht ht₀ =>
    (need_core c (Nat.mul_pos h₀ (Nat.pow_pos (one_le_bits n B))) hn ht ht₀).trans (Nat.mul_le_mul_left n (absorb (one_le_bits n B) hC))⟩

end RangeLIS.Machine.CubeRoom
