import RangeLIS.PaperText.DStripSteps
import RangeLIS.PaperText.DShort

/-!
# The time part of (F1): the program of Lemma "Strip" for a short window

The two staircases are the lowest and the highest one; they are read by a formula in one step.
-/

namespace RangeLIS.PaperText

open Legs DynLIS DynLIS.CubeOuter DynLIS.CubeBlock

namespace Legs

/-- The lowest staircase, by its formula. -/
def lowR (M : ℕ) (s : ℤ) : Run ℤ := do RangeLIS.Steps.tick; return max 0 ((M : ℤ) - max 0 (s + M))
/-- The highest staircase, by its formula. -/
def highR (M Y : ℕ) (s : ℤ) : Run ℤ := do RangeLIS.Steps.tick; return min (M : ℤ) ((M : ℤ) + Y - max 0 (s + M))

theorem reads_low (M Y : ℕ) : Reads (cutOf (lowest M Y)) (lowR M) 1 := by
  intro s
  refine ⟨?_, le_rfl⟩
  change max 0 ((M : ℤ) - max 0 (s + M)) = (if (s + M).toNat ≤ M then ((M : ℤ) - (s + M).toNat, (0 : ℤ)) else _).1
  split_ifs <;> simp only <;> omega

theorem reads_high (M Y : ℕ) : Reads (cutOf (highest M Y)) (highR M Y) 1 := by
  intro s
  refine ⟨?_, le_rfl⟩
  change min (M : ℤ) ((M : ℤ) + Y - max 0 (s + M)) =
    (if (s + M).toNat ≤ Y then ((M : ℤ), ((s + M).toNat : ℤ)) else ((M : ℤ) + Y - (s + M).toNat, (Y : ℤ))).1
  split_ifs <;> simp only <;> omega

end Legs

/-- **(F1)**, the times.  "For a short window, the structure for `T(x,z)` can be built in `Õ(m_W+1)` time and changed in
`Õ(S)` time.  The change returns a list of `O(S)` pairs of neighbouring starts `x-1,x` that contains all those for which
`T(x,z)-T(x-1,z)` changes at some `z`."  `u = c₀·(lg(M+Y))^e₀·2`; the length is at most `801S` (`short_length`), so an
event takes at most `u·(801S+2)` steps and the list has at most `1602S+2` elements; the pair `x-1,x` is the element with
first entry `x-1`.  The rest of (F1), the intervals `[r₀(z),r₁(z)]`, comes from the same list: `F1_change`, `lem_strip_all`.
Differences: the program is the library's `stripOps`, as in `lem_strip_steps`.  The points are given as a list, sorted by
position (`gridOf`); sorting them is not counted. -/
theorem F1_steps : ∃ c₀ e₀ : ℕ, ∀ M Y : ℕ, ∃ Stands : K6.Strip _ → Finset Pair → Prop,
    (∀ A, PointSet M Y A → let out := (stripOps domOps).build (M + Y) M Y (lowR M) (highR M Y) (gridOf A)
      Stands out.val.1 A ∧ out.cost ≤ c₀ * lg (M + Y) ^ e₀ * 2 * (A.card + 1)) ∧
    ∀ σ B, Stands σ B →
      (∀ x z : ℕ, x ≤ Y → z ≤ Y → ((stripOps domOps).read σ x ((z : ℤ) - M)).val = TT M B x z ∧
        ((stripOps domOps).read σ x ((z : ℤ) - M)).cost ≤ c₀ * lg (M + Y) ^ e₀ * 2) ∧
      ∀ A c B' S, Event A c B B' → PointSet M Y (insert c A) → len (insert c A) ≤ 801 * S →
        let out := (stripOps domOps).toggle σ c
        Stands out.val.1 B' ∧ out.cost ≤ c₀ * lg (M + Y) ^ e₀ * 2 * (801 * S + 2) ∧
          out.val.2.1.length ≤ 1602 * S + 2 ∧
          ∀ x z : ℕ, 1 ≤ x → x ≤ Y → z ≤ Y →
            TT M (insert c A) x z - TT M (insert c A) (x - 1) z ≠ TT M A x z - TT M A (x - 1) z →
              ∃ q ∈ out.val.2.1, q.1 = (x : ℤ) - 1 := by
  obtain ⟨c₀, e₀, h⟩ := lem_strip_steps
  refine ⟨c₀, e₀, fun M Y => ?_⟩
  have hle : StLe (lowest M Y) (highest M Y) :=
    ((short_strip (P := ∅) ⟨by simp, by simp, by simp, by simp⟩).2 (highest M Y)).1
  obtain ⟨St, h1, h2⟩ := h 1 M Y (lowest M Y) (highest M Y) (lowR M) (highR M Y) hle (reads_low M Y) (reads_high M Y)
  refine ⟨St, fun A hA => h1 A (short_strip hA).1, fun σ B hσ => ⟨fun x z hx hz => ?_, ?_⟩⟩
  · obtain ⟨a, b⟩ := (h2 σ B hσ).1 (M + x) (by omega) z (by omega)
    rw [show ((M + x : ℕ) : ℤ) - M = x by push_cast; ring] at a b
    exact ⟨a.trans (TT_eq B hz).symm, b⟩
  · intro A c B' S hev hI hS
    have hstr := (short_strip hI).1
    have hstA := (short_strip (hI.mono (Finset.subset_insert _ _))).1
    obtain ⟨a, b, l, hmv⟩ := (h2 σ B hσ).2 A c B' hev hstr
    have hlen : len B ≤ 801 * S := by
      rcases hev.2 with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact (len_mono (Finset.subset_insert _ _)).trans hS
      · exact hS
    refine ⟨a, b.trans (Nat.mul_le_mul_left _ (by omega)), l.trans (by omega), fun x z hx1 hx2 hz hne => ?_⟩
    obtain ⟨πu, hu⟩ := exists_kernel hle hstr
    obtain ⟨πd, hd⟩ := exists_kernel hle hstA
    obtain ⟨r₀, r₁, hr⟩ := exists_rows (Γ := lowest M Y) (Γ' := highest M Y) hev.1 hI.injPos
    have hch := (F1_change hI hS hu hd hr).1 x z hx1 hx2 hz hne
    have ru := hu.range (ξ := M + x) (by omega) (by omega)
    have rd := hd.range (ξ := M + x) (by omega) (by omega)
    have e : ((M + x : ℕ) : ℤ) - 1 - M = (x : ℤ) - 1 := by push_cast; ring
    rcases hev.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, ((hmv πd πu hd hu).2 (M + x) _ _ (by omega) (by omega) rd.1 rd.2 ru.1 ru.2).mpr ⟨rfl, rfl, hch.symm⟩, e⟩
    · exact ⟨_, ((hmv πu πd hu hd).2 (M + x) _ _ (by omega) (by omega) ru.1 ru.2 rd.1 rd.2).mpr ⟨rfl, rfl, hch⟩, e⟩

end RangeLIS.PaperText
