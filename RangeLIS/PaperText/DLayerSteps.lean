import RangeLIS.PaperText.DStripSteps
import RangeLIS.PaperText.DStatic
import RangeLIS.PaperText.DLayer

/-!
# The time part of `lem:layer`: the library's program for the legs, read in the terms of the text

`sideGood'` (`CubeBlock/BlockAssembly.lean`) counts the steps of the program `legsOps`: strips, static scores, selectors and
the two searches.  It wants points and pivots without common coordinates, so we double the coordinates as in Lemma "Static
scores" (`dblP`, `dblV`).
-/

namespace RangeLIS.PaperText

open Legs DynLIS DynLIS.CubeOuter DynLIS.CubeBlock

namespace Legs

variable {M Y r : ℕ} {p : Fin r → Pair} {P A : Finset Pair} {c : Pair}

/-- The library's program for the legs on one side of a layer. -/
abbrev legsProg := legsOps domOps snapOps (K5.selOps mapOps) (stripOps domOps) waveOps

/-- The pivots, as the program gets them. -/
def srcOf (p : Fin r → Pair) : List Pair := List.ofFn fun i => dblV (p i)

/-- The relevant points, as the program gets them. -/
noncomputable def relOf (p : Fin r → Pair) (P : Finset Pair) : Finset Pair := (rel p P).image dblP

theorem dblP_slt (a b : Pair) : dblP a ≺ dblP b ↔ a ≺ b := by
  constructor
  · rintro ⟨h1, h2⟩; simp only [dblP] at h1 h2; exact ⟨by omega, by omega⟩
  · rintro ⟨h1, h2⟩; exact ⟨by simp only [dblP]; omega, by simp only [dblP]; omega⟩

theorem pivots_dbl (hp : Pivots M Y p) : Pivots (2 * M + 1) (2 * Y + 1) fun i => dblV (p i) := by
  refine ⟨fun i => ?_, fun i j h => ?_⟩
  · obtain ⟨a1, a2, a3, a4⟩ := hp.vert i
    exact ⟨by simp only [dblV]; omega, by simp only [dblV]; push_cast; omega, by simp only [dblV]; omega,
      by simp only [dblV]; push_cast; omega⟩
  · obtain ⟨h1, h2⟩ := hp.anti i j h
    exact ⟨by simp only [dblV]; omega, by simp only [dblV]; omega⟩

theorem pointSet_dbl (hP : PointSet M Y P) : PointSet (2 * M + 1) (2 * Y + 1) (P.image dblP) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx y hy e => ?_, fun x hx y hy e => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    have := hP.pos a ha; simp only [dblP]; push_cast; omega
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    have := hP.key a ha; simp only [dblP]; push_cast; omega
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    simp only [dblP] at e; rw [hP.injPos a ha b hb (by omega)]
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    simp only [dblP] at e; rw [hP.injKey a ha b hb (by omega)]

theorem relOf_pts (hP : PointSet M Y P) : PointSet (2 * M + 1) (2 * Y + 1) (relOf p P) :=
  pointSet_dbl (hP.mono (Finset.filter_subset _ _))

theorem relOf_insert (hr : Relevant p c) : relOf p (insert c P) = insert (dblP c) (relOf p P) := by
  classical
  unfold relOf rel
  rw [Finset.filter_insert, ite_eq_left hr, Finset.image_insert]

/-- What the program computes is the second leg. -/
theorem score_leg (hP : PointSet M Y P) (i : Fin r) {z : ℕ} (hz : p i ≤ ((M : ℤ), (z : ℤ))) :
    WaveLIS.score (gridOf (relOf p P)) (dblV (p i)) (((2 * M + 1 : ℕ) : ℤ), 2 * (z : ℤ) + 1) = secondLeg (M := M) p P i z := by
  have hle : dblV (p i) ≤ dblV ((M : ℤ), (z : ℤ)) :=
    ⟨by have := hz.1; simp only [dblV] at *; omega, by have := hz.2; simp only [dblV] at *; omega⟩
  have e : dblV ((M : ℤ), (z : ℤ)) = (((2 * M + 1 : ℕ) : ℤ), 2 * (z : ℤ) + 1) := by unfold dblV; push_cast; rfl
  have h1 : ext (gridOf (relOf p P)) (dblV (p i)) (dblV ((M : ℤ), (z : ℤ))) = _ := ite_eq_left hle
  rw [← e, ← h1, ← ch_eq_ext (relOf_pts hP).injPos]
  unfold relOf secondLeg
  rw [ch_dbl _ hz]
  exact ch_congr fun x hx _ => ⟨fun h => (Finset.mem_filter.mp h).1, fun h => Finset.mem_filter.mpr ⟨h, i, hx⟩⟩

/-- "The pivots are an antichain": at most `M+1`. -/
theorem pivots_card (hp : Pivots M Y p) : r ≤ M + 1 := by
  have h : ∀ i j, (p i).1.toNat = (p j).1.toNat → i = j := by
    intro i j e
    have a := (hp.vert i).1; have b := (hp.vert j).1
    rcases lt_trichotomy i j with h | h | h
    · have := (hp.anti i j h).1; omega
    · exact h
    · have := (hp.anti j i h).1; omega
  have := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin r))) (t := Finset.range (M + 1))
    (fun i => (p i).1.toNat) (fun i _ => by
      have a := hp.vert i; simp only [Finset.coe_range, Set.mem_Iio]; have := a.1; have := a.2.1; omega) (fun i _ j _ e => h i j e)
  simpa using this

end Legs

/-- **lem:layer** and (F2), the times, for the library's program `legsOps`.  There are constants `c₀,e₀` such that, with
`u = c₀·(lg n)^e₀` and `n = 2(M+Y)+2`, for pivots that are an antichain of vertices and a bound `H` on the length of the
relevant points at the build:
* the build takes at most `u·(m + (r+1)(1+H/S))` steps (see `layer_build_total`: `Õ(m_W+1)`);
* (i) "a value `b_i(z)` can be read in `Õ(1)` time, before and after an event": `u` steps; states are values, and
  `Stands σ P a` says that `σ` is a state for the points `P` after `a` events;
* (ii) "a local event takes `Õ(S+(r+1)(1+D/S))` time and returns for each `i` the interval where `b_i` changes": `H ≤ 800D`,
  and for each `i` the program returns an interval `[x₁,x₂]` or nothing; `b_i(z)` changes iff `x₁ ≤ 2z+1 ≤ x₂`.
  "At most `S` local events follow": the age before an event is less than `S`.
This theorem says nothing about the state after an event at a point that is not relevant.  Such an event changes no
second leg (`layer_not_relevant`); `lem_layer_printed` has the clause for it, and the bounds as they are printed.
Differences: the program is the library's variant (first strip by a sweep, later ones by the searches (A), (B)); it gets
only the relevant points, sorted and with doubled coordinates; the changes of all sources are in one store for each
staircase.  It never reads the staircase that it is given as an argument
(here `0`). -/
theorem lem_layer_steps : ∃ c₀ e₀ : ℕ, ∀ (M Y r S H : ℕ) (p : Fin r → Pair), Pivots M Y p → 1 ≤ S →
    ∃ Stands : K8.Leg _ _ _ _ → Finset Pair → ℕ → Prop,
      (∀ P₀, PointSet M Y P₀ → len (rel p P₀) ≤ H →
        let out := legsProg.build (2 * (M + Y) + 2) S ((2 * M + 1 : ℕ) : ℤ) ((2 * Y + 1 : ℕ) : ℤ) (fun _ => pure 0) (srcOf p)
          (gridOf (relOf p P₀))
        Stands out.val P₀ 0 ∧ out.cost ≤ c₀ * lg (2 * (M + Y) + 2) ^ e₀ * (P₀.card + (r + 1) * (1 + H / S))) ∧
      ∀ σ B a, Stands σ B a →
        (∀ (i : Fin r) (z : ℕ), z ≤ Y → p i ≤ ((M : ℤ), (z : ℤ)) →
          (legsProg.read σ i (2 * (z : ℤ) + 1)).val = secondLeg (M := M) p B i z ∧
          (legsProg.read σ i (2 * (z : ℤ) + 1)).cost ≤ c₀ * lg (2 * (M + Y) + 2) ^ e₀) ∧
        ∀ A c B', Event A c B B' → PointSet M Y (insert c A) → Relevant p c → a < S →
          let out := legsProg.toggle σ (dblP c)
          Stands out.val.1 B' (a + 1) ∧
          (∀ i : Fin r, ∃ o, out.val.2[(i : ℕ)]? = some o ∧ ∀ z : ℕ, z ≤ Y → p i ≤ ((M : ℤ), (z : ℤ)) →
            secondLeg (M := M) p (insert c A) i z = secondLeg (M := M) p A i z +
              if ∃ I ∈ o, I.1 ≤ 2 * (z : ℤ) + 1 ∧ 2 * (z : ℤ) + 1 ≤ I.2 then 1 else 0) ∧
          out.cost ≤ c₀ * lg (2 * (M + Y) + 2) ^ e₀ * (S + (r + 1) * (1 + H / S)) := by
  classical
  obtain ⟨⟨c₀, e₀⟩, inv, h⟩ := sideGood'
  refine ⟨c₀, e₀, fun M Y r S H p hp hS => ?_⟩
  have unit : Price.unit ⟨c₀, e₀⟩ (2 * (M + Y) + 2) 0 = c₀ * lg (2 * (M + Y) + 2) ^ e₀ := by simp [Price.unit]
  have hp' := pivots_dbl hp
  obtain ⟨g, Γ, hΓ⟩ := exists_layerStairs hp' (P₀ := ∅) ⟨by simp, by simp, by simp, by simp⟩ 1
  have hsrc : ∀ q ∈ srcOf p, ∃ i, q = dblV (p i) := fun q hq => by
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp hq; exact ⟨i, rfl⟩
  have hlen : (srcOf p).length = r := List.length_ofFn
  have hget : ∀ i : Fin r, (srcOf p)[(i : ℕ)]? = some (dblV (p i)) := fun i => by
    unfold srcOf; rw [List.getElem?_eq_getElem (by simp)]; simp
  have hanti : Antichain (srcOf p) := by
    unfold Antichain srcOf
    rw [List.pairwise_ofFn]
    exact fun i j hij => hp'.anti i j hij
  obtain ⟨hb, he⟩ := h (2 * (M + Y) + 2) S H ((2 * M + 1 : ℕ) : ℤ) ((2 * Y + 1 : ℕ) : ℤ) (cutOf (Γ 0)) (srcOf p) hS (by omega)
    (by omega) (by push_cast; omega) isCut hanti (by rw [hlen]; have := pivots_card hp; omega) (by
      intro q hq
      obtain ⟨i, rfl⟩ := hsrc q hq
      obtain ⟨s, hs, e⟩ := hΓ.low_on i
      have hv := hp'.vert i
      obtain ⟨a1, a2, a3, a4⟩ := hv
      refine ⟨?_, a1, a2, a3, a4⟩
      have d := (Γ 0).diag hs
      rw [← e, d, vertex_cutOf hs])
  have hpast : ∀ x, Relevant p x → PointSet M Y {x} → Past (cutOf (Γ 0)) (dblP x) := by
    rintro x ⟨i, hi⟩ hx
    have hx' := pointSet_dbl hx
    rw [past_iff (hx'.isVertex (Finset.mem_image_of_mem _ (Finset.mem_singleton_self x)))]
    refine past_zero hp' hΓ ⟨i, ?_⟩
    obtain ⟨h1, h2⟩ := hi
    exact ⟨by simp only [dblV, dblP]; omega, by simp only [dblV, dblP]; omega⟩
  refine ⟨fun σ P a => PointSet M Y P ∧
    inv (2 * (M + Y) + 2) S H ((2 * M + 1 : ℕ) : ℤ) ((2 * Y + 1 : ℕ) : ℤ) (cutOf (Γ 0)) (srcOf p) σ (gridOf (relOf p P)) a,
    fun P₀ h₀ hH => ?_, ?_⟩
  · have hpts := relOf_pts (p := p) h₀
    obtain ⟨a, b⟩ := hb (fun s => pure (cutOf (Γ 0) s)) (gridOf (relOf p P₀)) 0 (fun s => ⟨rfl, le_rfl⟩) (inGrid hpts) (by
        intro z hz
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (mem_gridOf.mp hz)
        obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
        refine ⟨hpast x hx2 (h₀.mono (Finset.singleton_subset_iff.mpr hx1)), fun q hq => ?_⟩
        obtain ⟨i, rfl⟩ := hsrc q hq
        simp only [dblV, dblP]; omega)
      ((lis_le hpts).trans (by unfold relOf; rwa [len_image dblP_inj dblP_slt]))
    refine ⟨⟨h₀, a⟩, b.trans ?_⟩
    rw [unit, hlen, length_gridOf]
    refine Nat.mul_le_mul_left _ (Nat.add_le_add_right ?_ _)
    exact Finset.card_image_le.trans (Finset.card_le_card (Finset.filter_subset _ _))
  · rintro σ B a ⟨hB, hσ⟩
    obtain ⟨rd, tg⟩ := he σ (gridOf (relOf p B)) a hσ
    refine ⟨fun i z hz hi => ?_, fun A c B' hev hI hrel ha => ?_⟩
    · obtain ⟨h1, h2⟩ := rd i (dblV (p i)) (2 * (z : ℤ) + 1) (hget i) (by have := hi.2; simp only [dblV] at *; omega)
        (by push_cast; omega)
      rw [unit] at h2
      exact ⟨h1.trans (score_leg hB i hi), h2⟩
    · obtain ⟨hc, hev⟩ := hev
      have hA : PointSet M Y A := hI.mono (Finset.subset_insert _ _)
      have hIr : relOf p (insert c A) = insert (dblP c) (relOf p A) := relOf_insert hrel
      have hcr : dblP c ∉ relOf p A := fun h' => by
        obtain ⟨x, hx, e⟩ := Finset.mem_image.mp h'
        exact hc (dblP_inj e ▸ (Finset.mem_filter.mp hx).1)
      have hinj : InjPos (insert (dblP c) (relOf p A)) := by rw [← hIr]; exact (relOf_pts hI).injPos
      have m1 : dblP c ∈ gridOf (relOf p (insert c A)) := mem_gridOf.mpr (by rw [hIr]; exact Finset.mem_insert_self _ _)
      have m2 : dblP c ∉ gridOf (relOf p A) := fun h' => hcr (mem_gridOf.mp h')
      have hB' : PointSet M Y B' := by rcases hev with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
      have hfl : Flip (gridOf (relOf p B)) (gridOf (relOf p B')) (dblP c) := by
        rcases hev with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hIr]; exact flip_insert hcr hinj
        · rw [hIr]; exact flip_erase hcr hinj
      have hhi : (if dblP c ∈ gridOf (relOf p B) then gridOf (relOf p B) else gridOf (relOf p B')) =
          gridOf (relOf p (insert c A)) := by
        rcases hev with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ite_eq_right m2
        · exact ite_eq_left m1
      have hlo : (if dblP c ∈ gridOf (relOf p B) then gridOf (relOf p B') else gridOf (relOf p B)) = gridOf (relOf p A) := by
        rcases hev with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ite_eq_right m2
        · exact ite_eq_left m1
      obtain ⟨h1, h2, h3, h4⟩ := tg (gridOf (relOf p B')) (dblP c) ha hfl (by rw [hhi]; exact inGrid (relOf_pts hI))
        (hpast c hrel (hI.mono (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))))
      rw [unit, hlen] at h4
      rw [hlen] at h2
      refine ⟨⟨hB', h1⟩, fun i => ?_, h4⟩
      refine ⟨_, List.getElem?_eq_getElem (by rw [h2]; exact i.2), fun z hz hi => ?_⟩
      have := h3 i (dblV (p i)) _ (hget i) (List.getElem?_eq_getElem (by rw [h2]; exact i.2)) (2 * (z : ℤ) + 1)
        (by have := hi.2; simp only [dblV] at *; omega) (by push_cast; omega)
      rwa [hhi, hlo, score_leg hI i hi, score_leg hA i hi] at this

/-- "It can be built in `Õ(m_W+1)` time": "`r ≤ m_W`, and since `Λ ≤ m_W`, there are at most `1+m_W/S` strips".  A layer is
built only if at most `m_W/D` points have the rank of its pivots, so `rD ≤ m_W`; and `H = min(800D, m_W)`. -/
theorem layer_build_total {m r S D : ℕ} (h : r * D ≤ m) (hr : r ≤ m) :
    m + (r + 1) * (1 + min (800 * D) m / S) ≤ 803 * (m + 1) := by
  have h1 : min (800 * D) m / S ≤ min (800 * D) m := Nat.div_le_self _ _
  have h2 : r * min (800 * D) m ≤ 800 * m := by
    calc r * min (800 * D) m ≤ r * (800 * D) := Nat.mul_le_mul_left _ (min_le_left _ _)
      _ = 800 * (r * D) := by ring
      _ ≤ 800 * m := Nat.mul_le_mul_left _ h
  have h3 : min (800 * D) m ≤ m := min_le_right _ _
  calc m + (r + 1) * (1 + min (800 * D) m / S) ≤ m + (r + 1) * (1 + min (800 * D) m) := by gcongr
    _ = m + r + 1 + r * min (800 * D) m + min (800 * D) m := by ring
    _ ≤ 803 * (m + 1) := by omega

/-- "This is `Õ(S+(r+1)(1+D/S))`." -/
theorem layer_event_total {m r S D : ℕ} (hS : S ∣ D) :
    S + (r + 1) * (1 + min (800 * D) m / S) ≤ 800 * (S + (r + 1) * (1 + D / S)) := by
  have h1 : min (800 * D) m / S ≤ 800 * (D / S) := by
    rw [← Nat.mul_div_assoc _ hS]; exact Nat.div_le_div_right (min_le_left _ _)
  calc S + (r + 1) * (1 + min (800 * D) m / S) ≤ S + (r + 1) * (1 + 800 * (D / S)) := by gcongr
    _ ≤ 800 * S + (r + 1) * (800 * (1 + D / S)) := by gcongr <;> omega
    _ = 800 * (S + (r + 1) * (1 + D / S)) := by ring

end RangeLIS.PaperText
