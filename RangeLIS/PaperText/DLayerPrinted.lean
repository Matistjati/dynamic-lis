import RangeLIS.PaperText.DLayerSteps

/-!
# `lem:layer` with the bounds as they are printed

`lem_layer_steps` has the bound `H` on the length of the relevant points; here `H = min(800D, m_W)`, and the bounds are those
of the text.  (whose proof this follows.)
-/

namespace RangeLIS.PaperText

open Legs DynLIS DynLIS.CubeOuter DynLIS.CubeBlock

namespace Legs

variable {M r : ℕ}

theorem rel_idem (p : Fin r → Pair) (P : Finset Pair) : rel p (rel p P) = rel p P := by
  unfold rel; rw [Finset.filter_filter]; simp

/-- "Only the points `c` with `c > p_i` for some `i` matter for the second legs." -/
theorem leg_relevant (p : Fin r → Pair) (P : Finset Pair) (i : Fin r) (z : ℤ) :
    secondLeg (M := M) p (rel p P) i z = secondLeg (M := M) p P i z :=
  ch_congr fun _ hx _ => ⟨fun h => (Finset.mem_filter.mp h).1, fun h => Finset.mem_filter.mpr ⟨h, i, hx⟩⟩

end Legs

/-- **lem:layer** as printed.  "The structure for the legs of a layer has the properties (i) and (ii), and it can be built in
`Õ(m_W+1)` time."  There are constants `c₀,e₀` such that, with `u = c₀·(lg n)^e₀` and `n = 2(M+Y)+2`, for every layer of a
window of scale `D` (a multiple of `S`) with the points `P₀` at the build, `m_W = |P₀|`:
* the build takes at most `u·(m_W+1)` steps;
* (i) a value `b_i(z)` is read in `u` steps, before and after an event (states are values);
* (ii) an event takes at most `u·(S+(r+1)(1+D/S))` steps and returns for each `i` the interval where `b_i` changes; the
  interval is on the doubled scale, `x₁ ≤ 2z+1 ≤ x₂`.  An event at a point that is not relevant changes no `b_i`, and the
  same state stands for the new points.  "At most `S` local events follow": `a < S`, where `a` counts both kinds.
The hypotheses are those of the text: the pivots are an antichain, `Λ ≤ 800D`, and `rD ≤ m_W` (eq:pivots).  The last one is
used for the build only, because `lem_layer_steps` charges `(r+1)(1+H/S)` for it.
Differences: the program is the library's variant, see `lem_layer_steps`. -/
theorem lem_layer_printed : ∃ c₀ e₀ : ℕ, ∀ (M Y r S D : ℕ) (p : Fin r → Pair) (P₀ : Finset Pair), Pivots M Y p →
    PointSet M Y P₀ → 1 ≤ S → S ∣ D → 1 ≤ D → len (rel p P₀) ≤ 800 * D → r * D ≤ P₀.card →
    ∃ Stands : K8.Leg _ _ _ _ → Finset Pair → ℕ → Prop,
      (let out := legsProg.build (2 * (M + Y) + 2) S ((2 * M + 1 : ℕ) : ℤ) ((2 * Y + 1 : ℕ) : ℤ) (fun _ => pure 0) (srcOf p)
          (gridOf (relOf p P₀));
        Stands out.val P₀ 0 ∧ out.cost ≤ c₀ * lg (2 * (M + Y) + 2) ^ e₀ * (P₀.card + 1)) ∧
      ∀ σ B a, Stands σ B a →
        (∀ (i : Fin r) (z : ℕ), z ≤ Y → p i ≤ ((M : ℤ), (z : ℤ)) →
          (legsProg.read σ i (2 * (z : ℤ) + 1)).val = secondLeg (M := M) p B i z ∧
          (legsProg.read σ i (2 * (z : ℤ) + 1)).cost ≤ c₀ * lg (2 * (M + Y) + 2) ^ e₀) ∧
        ∀ A c B', Event A c B B' → PointSet M Y (insert c A) → a < S →
          (¬ Relevant p c → Stands σ B' (a + 1) ∧
            ∀ i z, secondLeg (M := M) p (insert c A) i z = secondLeg (M := M) p A i z) ∧
          (Relevant p c → let out := legsProg.toggle σ (dblP c)
            Stands out.val.1 B' (a + 1) ∧
            (∀ i : Fin r, ∃ o, out.val.2[(i : ℕ)]? = some o ∧ ∀ z : ℕ, z ≤ Y → p i ≤ ((M : ℤ), (z : ℤ)) →
              secondLeg (M := M) p (insert c A) i z = secondLeg (M := M) p A i z +
                if ∃ I ∈ o, I.1 ≤ 2 * (z : ℤ) + 1 ∧ 2 * (z : ℤ) + 1 ≤ I.2 then 1 else 0) ∧
            out.cost ≤ c₀ * lg (2 * (M + Y) + 2) ^ e₀ * (S + (r + 1) * (1 + D / S))) := by
  classical
  obtain ⟨c₀, e₀, h⟩ := lem_layer_steps
  refine ⟨c₀ * 803, e₀, fun M Y r S D p P₀ hp h₀ hS hSD hD hL hr => ?_⟩
  obtain ⟨St, hb, hs⟩ := h M Y r S (min (800 * D) P₀.card) p hp hS
  generalize lg (2 * (M + Y) + 2) ^ e₀ = L at hb hs ⊢
  have more : ∀ {x k k' : ℕ}, x ≤ c₀ * L * k → k ≤ 803 * k' → x ≤ c₀ * 803 * L * k' := fun {x k k'} h1 h2 =>
    h1.trans ((Nat.mul_le_mul_left _ h2).trans (le_of_eq (by ring)))
  have hlen : len (rel p P₀) ≤ P₀.card :=
    len_le_iff.mpr fun C hC _ => Finset.card_le_card (hC.trans (Finset.filter_subset _ _))
  -- the program holds the relevant points; `a'` counts the events at relevant points
  refine ⟨fun σ B a => ∃ a' ≤ a, St σ (rel p B) a', ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := hb (rel p P₀) (h₀.mono (Finset.filter_subset _ _)) (by rw [rel_idem]; exact le_min hL hlen)
    have e : relOf p (rel p P₀) = relOf p P₀ := by unfold relOf; rw [rel_idem]
    rw [e] at h1 h2
    refine ⟨⟨0, le_rfl, h1⟩, more h2 ?_⟩
    have h3 := layer_build_total (S := S) hr ((Nat.le_mul_of_pos_right r hD).trans hr)
    have h4 : (rel p P₀).card ≤ P₀.card := Finset.card_filter_le _ _
    omega
  · rintro σ B a ⟨a', ha', hσ⟩
    obtain ⟨rd, tg⟩ := hs σ _ a' hσ
    refine ⟨fun i z hz hi => ⟨(rd i z hz hi).1.trans (leg_relevant p B i z), ?_⟩, fun A c B' hev hI ha =>
      ⟨fun hn => ⟨?_, fun i z => layer_not_relevant hn i _⟩, fun hrel => ?_⟩⟩
    · exact (rd i z hz hi).2.trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by norm_num)))
    · have e : rel p (insert c A) = rel p A := by unfold rel; rw [Finset.filter_insert, ite_eq_right hn]
      have e' : rel p B' = rel p B := by
        rcases hev.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact e
        · exact e.symm
      exact ⟨a', by omega, by rw [e']; exact hσ⟩
    · have e : rel p (insert c A) = insert c (rel p A) := by unfold rel; rw [Finset.filter_insert, ite_eq_left hrel]
      have hev' : Event (rel p A) c (rel p B) (rel p B') := by
        refine ⟨fun h => hev.1 (Finset.mem_filter.mp h).1, ?_⟩
        rcases hev.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, e⟩
        · exact Or.inr ⟨e, rfl⟩
      obtain ⟨h1, h2, h3⟩ := tg _ c _ hev' (by rw [← e]; exact hI.mono (Finset.filter_subset _ _)) hrel (by omega)
      refine ⟨⟨a' + 1, by omega, h1⟩, fun i => ?_, more h3 ?_⟩
      · obtain ⟨o, ho, h4⟩ := h2 i
        refine ⟨o, ho, fun z hz hi => ?_⟩
        have := h4 z hz hi
        rwa [← e, leg_relevant, leg_relevant] at this
      · exact (layer_event_total (m := P₀.card) (r := r) hSD).trans (Nat.mul_le_mul_right _ (by norm_num))

end RangeLIS.PaperText
