import RangeLIS.Short.LeafCost
import RangeLIS.Curve.EQuick
import RangeLIS.Curve.BLittle

/-!
# Leaf units, part 23: **`LeafOk`**

**Paper (short proof):** `lem:small`: "a part with at most `S²` points and a lifetime of `S/M` events … all its scores are patches", with `lem:prices` for leaf units.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Leaf

open RangeLIS.Steps
open RangeLIS.Curve hiding Place Term
open RangeLIS.Curve.Little hiding Dense
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L)
open RangeLIS.BelowHalf.Piece (Keep)

variable {σs σl : Type} {K : Kit σs σl} {V : Keep σs σl} {P : Little.Parts} {W : Truth} {r : Life} {E : Env}

theorem rects_le (P : Little.Parts) (q : Site) : 8 * (q.M + 1) * q.S ≤ rectsOf P q * q.S := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)

/-- **The leaf unit of any right kit.** -/
theorem leaf_of (hP : P.Good K V) : LeafOk (leafOf K siteOf) := by
  intro b
  obtain ⟨a, ha⟩ := slight_site (slight_all P) b
  refine ⟨a, a, fun n H K' hn hK => ?_⟩
  have alive : ∀ {W : Truth} {r : Life}, r.Ok W ⟨b, n, H⟩ → (r.G.src = [] ∧ (r.G.Z.length ≤ r.G.N.S ^ 2 ∨ r.G.I.e ≤ r.G.I.d + 1) ∧ r.G.x = 1 ∧ r.Quota W) → Alive W ⟨b, n, H⟩ r := fun h ⟨p1, p2, p3, p4⟩ => ⟨h, p1, p2, p3, p4⟩
  have K1 : 1 ≤ K' := (L_one n _).trans hK
  have full : ∀ {W : Truth} {r : Life}, Alive W ⟨b, n, H⟩ r → ∀ k ≤ r.cs.length, Full K (siteOf r.G) W r.G.I r.G.I.D₀ (r.saved k) (r.date k) (exactOf P (siteOf r.G)) (rectsOf P (siteOf r.G) * (siteOf r.G).S) (r.fin k) (r.gplay (leafOf K siteOf) k) :=
    fun al => life_state hP al (nice_all P _)
  refine ⟨fun W r h hp => ?_, fun W r h hp k hk => ?_, fun W r h hp k hk => ?_, fun W r h hp j τ hτ => ?_, fun W r h hp k c e => ⟨List.nodup_nil, fun j τ hτ => ?_⟩, fun _ _ _ _ _ _ _ _ j hj => absurd hj List.not_mem_nil, fun W r h hp k hk j τ ls hτ hb l hl => ?_, fun W r h hp k hk => ?_⟩
  all_goals have al := alive h hp
  all_goals have w := h.right
  all_goals have om := ha al
  all_goals have wd := wide_all P (siteOf r.G) om
  all_goals obtain ⟨S, hZ⟩ := sit_of al
  · -- the birth
    refine (birth_cost hP al).trans (Nat.mul_le_mul_right _ (le_trans ?_ (om.trans hK)))
    unfold allOf; omega
  · -- the commands
    have p := run_cost hP al k hk
    unfold runB
    simp only [Nat.mul_zero, Nat.add_zero]
    refine p.trans (Nat.mul_le_mul_right _ (le_trans ?_ (om.trans hK)))
    unfold allOf; omega
  · -- the view
    have sl := w.saved_le k
    have v := view_good S hP w.place sl.1 sl.2 (w.dates k).1.2 wd (rects_le P _) (site_nums al).2.2.2.2.2 (full al k hk) r.G.i₀
    rw [al.src]
    have KK : K' ≤ K' * K' := Nat.le_mul_of_pos_right _ K1
    refine v.larger le_rfl ?_ ?_ ?_ <;> split_ifs <;> (try rw [Nat.mul_one]) <;> omega
  · -- the terms of the birth
    have f := full al 0 (Nat.zero_le _)
    rw [Life.saved_zero, Life.date_zero] at f
    obtain ⟨e, he, -, x, g, -, -, rfl, -⟩ := term_of S hP le_rfl le_rfl S.given.story.span f wd hτ
    exact fresh_zero S he x g _ _
  · -- the terms stay
    have hk := (List.getElem?_eq_some_iff.1 e).1
    have hl := w.saved_le k; have hl' := w.saved_le (k + 1)
    obtain ⟨y, hy, i, x', g', a', -, rfl, -⟩ := term_of S hP hl'.1 hl'.2 (w.dates (k + 1)).1.2 (full al (k + 1) hk) wd hτ
    obtain ⟨x, g, a1, -, a3, -⟩ := term_val S hP hl.1 hl.2 (w.dates k).1.2 (full al k hk.le) wd hy
    subst i
    split_ifs with c0
    · exact absurd c0 List.not_mem_nil
    · exact ⟨_, a3, stays g g' a1 a'⟩
  · -- the pivots of a layer
    have sl := w.saved_le k
    obtain ⟨y, hy, -, x, g, a1, -, rfl, -⟩ := term_of S hP sl.1 sl.2 (w.dates k).1.2 (full al k hk) wd hτ
    refine (narrow_at S hy g a1 hb l hl).trans (Nat.mul_le_mul_right _ (le_trans ?_ om))
    unfold allOf; omega
  · -- the sizes
    have sl := w.saved_le k
    have z := sizes_le S hP sl.1 sl.2 (w.dates k).1.2 (full al k hk) wd
    have u : 2 * sizeUnit (siteOf r.G) ≤ K' := le_trans (by unfold allOf; omega) (om.trans hK)
    have S1 : 1 ≤ r.G.N.S := by have := S.given.site.bins; change 2 ≤ _ ∧ _ ≤ r.G.N.S ∧ _ at this; omega
    change _ * r.G.N.S ≤ _ * (r.G.N.S + _) at z
    rw [← hZ] at z
    refine Nat.le_of_mul_le_mul_right (z.trans ?_) S1
    have d := Nat.lt_div_mul_add (a := r.G.Z.length + r.events k) S1
    generalize (r.G.Z.length + r.events k) / r.G.N.S = m at *
    calc _ ≤ sizeUnit (siteOf r.G) * (2 * ((1 + m) * r.G.N.S)) := Nat.mul_le_mul_left _ (by rw [Nat.add_mul, Nat.one_mul]; omega)
      _ = 2 * sizeUnit (siteOf r.G) * ((1 + m) * r.G.N.S) := by ring
      _ ≤ K' * ((1 + m) * r.G.N.S) := Nat.mul_le_mul_right _ u
      _ = _ := by ring

/-- **`LeafOk`** for the program of `LeafDefs.lean`, `lem:small`. -/
theorem leaf_ok : LeafOk leaf := by
  obtain ⟨V, PL, PS, h⟩ := quick_text
  exact leaf_of (parts_good h)

end RangeLIS.Short.Leaf
