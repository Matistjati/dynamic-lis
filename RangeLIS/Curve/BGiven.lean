import RangeLIS.Curve.BDense
import RangeLIS.Curve.BKitDefs
import RangeLIS.Curve.DoorSmall

/-!
# B4 in the composition: every small generation is a story of B4

**Paper:** `lem:small`, `lem:small-lists`.

**`told`**: for a small generation of a true history (`Comp.Living`), the points `listOf` and the events `actOn` of its triangle are a life in the sense of B4 (`Given`), for the numbers `siteAt q`; the scores of the story are those of the group.  So `TriTold B U` for every tool with `U.site = siteAt` (`tri_told`), and all theorems of B4 can be used in `SmallOk`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Little

open RangeLIS.PaperText.Below (bits)
open Ind (Truth Meaning Par Stage Big Plot Nears TriTold SmallTool)
open Ind.Comp (Living)

variable {W : Truth} {I : Ind.Place} {B : ℕ} {q : Plot}

/-- The place of the triangle of the plot `q`. -/
def spot (I : Ind.Place) (q : Plot) : Ind.Place := I.sub q.dom q.D

theorem seven_bits (n : ℕ) : 7 ≤ bits n := by
  unfold bits
  refine (Nat.lt_clog_iff_pow_lt (by decide)).2 ?_
  unfold PaperText.Below.NN
  omega

/-- The numbers of the sample are at most a power of the logarithm. -/
theorem bins_mild (n : ℕ) {b : ℕ} (hb : 9 ≤ b) : 2 * Sample.bins n ≤ (2 * bits n) ^ b := by
  have h := seven_bits n
  refine le_trans ?_ (Nat.pow_le_pow_right (by omega) hb)
  unfold Sample.bins
  rw [Nat.mul_pow, show (9 : ℕ) = 6 + 3 from rfl, pow_add (bits n)]
  have k : 1 ≤ bits n ^ 3 := Nat.one_le_pow _ _ (by omega)
  calc 2 * (256 * bits n ^ 6) = 2 ^ (6 + 3) * (bits n ^ 6 * 1) := by norm_num; ring
    _ ≤ 2 ^ (6 + 3) * (bits n ^ 6 * bits n ^ 3) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ k)

theorem draws_mild (B n : ℕ) {b : ℕ} (hb : 5 + 16 * (3 * B + 20) ≤ b) : Sample.draws B n ≤ (2 * bits n) ^ b := by
  have h := seven_bits n
  refine le_trans ?_ (Nat.pow_le_pow_right (by omega) hb)
  unfold Sample.draws
  generalize 16 * (3 * B + 20) = C
  rw [pow_add, Nat.mul_comm]
  refine Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) ?_
  exact (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left (by omega) _)

theorem siteAt_eq {N : Ind.Num} (h : q.fx = ⟨N, W.seed, bits W.n, I⟩) : siteAt q = ⟨12 * W.n, N.S, Sample.bins W.n, List.ofFn W.χ, I.a, I.b, q.dom.r₁, q.dom.c₂, 4 * W.n + 4, bits W.n ^ 3,
    DynLIS.CubeOuter.lg (I.b - I.a).toNat, DynLIS.CubeOuter.lg (q.dom.c₂ - q.dom.r₁).toNat⟩ := by
  unfold siteAt siteOf
  rw [h]
  simp only [Truth.seed, Array.toList_ofFn]
  rfl

theorem spot_ok {N : Ind.Num} {M : Meaning} {g : Gen} {D v : ℕ} {shut : Bool} (h : Living W I N M g q D v shut) : (spot I q).Ok W := by
  obtain ⟨⟨⟨p1, p2⟩, p3, p4⟩, p5, p6⟩ := h.box
  have l := h.place.labels
  exact ⟨h.place.slab, ⟨l.1.trans p5, p3.trans p2, p6.trans l.2.2⟩, h.dates.1.2.trans (h.dates.2.1.trans h.dates.2.2)⟩

theorem spot_site {N : Ind.Num} (hW : W.Ok B) (h : q.fx = ⟨N, W.seed, bits W.n, I⟩) : SiteOf (siteAt q) W (spot I q) := by
  rw [siteAt_eq h]
  exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, hW.pos.2⟩

/-- **A small generation is a story of B4.** -/
theorem told (B : ℕ) : ∃ b : ℕ, ∀ (p : Par) (st : Stage) (κ₀ K K' : ℕ) (W : Truth) (I : Ind.Place) (M : Meaning) (g : Gen) (q : Plot) (D v : ℕ) (shut : Bool),
    Big B b p st κ₀ K K' → W.Ok B → W.n = p.n → Living W I st.N M g q D v shut → g.dom.Small → g.dom = q.dom → Ind.Told W I st.N q v (siteAt q) (listOf W (spot I q)) (actOn W (spot I q)) := by
  refine ⟨9 + 16 * (3 * B + 20), fun p st κ₀ K K' W I M g q D v shut hB hW hn h hs _ => ?_⟩
  have J := spot_ok h
  have SO := spot_site hW h.fix
  have e := siteAt_eq h.fix
  have b7 := seven_bits W.n
  -- the numbers
  have big : (2 * bits W.n) ^ (9 + 16 * (3 * B + 20)) ≤ st.N.S := by
    have w := hB.place.num.wide.1
    rw [← hn] at w
    exact (Nat.le_mul_of_pos_right _ hB.place.num.one.2.1).trans w
  have Sn : st.N.S ≤ W.n := by rw [hB.place.num.same.1, hn]; exact hB.par.one.2.2.2
  have m1 := (bins_mild W.n (b := 9 + 16 * (3 * B + 20)) (by omega)).trans big
  have m2 := (draws_mild B W.n (b := 9 + 16 * (3 * B + 20)) (by omega)).trans big
  have m3 : 2 ≤ Sample.bins W.n := by unfold Sample.bins; have : 1 ≤ bits W.n ^ 6 := Nat.one_le_pow _ _ (by omega); omega
  have m4 : 0 < Sample.draws B W.n := by unfold Sample.draws; exact Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  have good : (siteAt q).Good := by
    have sl := h.place.slab
    have jl := J.labels
    have X := hW.pos.2
    have jl1 : 0 ≤ q.dom.r₁ := jl.1
    have jl2 : q.dom.r₁ ≤ q.dom.c₂ := jl.2.1
    have jl3 : q.dom.c₂ ≤ W.n := jl.2.2
    rw [e]
    refine ⟨⟨m3, m1, by dsimp only; omega⟩, ⟨sl.2.1, ?_⟩, ⟨jl1, jl2, ?_⟩, ?_, ⟨?_, ?_⟩, ?_, ⟨rfl, rfl⟩⟩
    · dsimp only; push_cast; omega
    · dsimp only; push_cast; omega
    · dsimp only; omega
    · dsimp only; rw [List.length_ofFn, hW.layers]; exact m4
    · dsimp only; rw [List.length_ofFn, hW.layers]; omega
    · exact le_trans (by norm_num) (Nat.pow_le_pow_left b7 3)
  -- its life
  have quo := h.quota
  rw [if_pos hs] at quo
  have few : evs (evAll (actOn W (spot I q))) q.D v ≤ (siteAt q).quota := by
    have c := evs_all (J := spot I q) hW (t := v) h.dates.1.2
    change evs _ q.D v = _ at c
    rw [c, e]
    exact (Nat.le_div_iff_mul_le (show 0 < Sample.bins W.n by omega)).2 quo.2
  have list : listOf W (spot I q) q.D = q.pts := PaperText.Below.sorted_ext (listOf_sorted hW _ _) h.list.2.1 fun c => by
    rw [h.list.1]; unfold listOf; exact PaperText.Below.mem_pl
  have small : (listOf W (spot I q) q.D).length ≤ (siteAt q).S ^ 2 + (siteAt q).quota := by
    rw [list]
    refine (h.list.2.2.trans quo.1).trans ?_
    rw [e]; exact Nat.le_add_right _ _
  refine ⟨⟨good, story_of hW J SO h.dates.1.2, ⟨small, few⟩, dense_of hW SO J good (by rw [e]) (by rw [e]) (by rw [e]) h.dates.1.2 (h.dates.2.1.trans h.dates.2.2) few⟩, list, ?_, fun _ _ _ => rfl, fun t _ _ x j ho => ?_⟩
  · rw [e]; exact ⟨rfl, le_rfl, rfl, List.length_ofFn⟩
  · exact story_score hW SO t ho.1.1.1 ho.2 ho.1.2.2

/-- **For every tool with these numbers.** -/
theorem tri_told (B : ℕ) {σs σl : Type} {T : SmallTool} {K : Kit σs σl} (U : Nears T K) (h : ∀ q, U.site q = siteAt q) : TriTold B U := by
  obtain ⟨b, H⟩ := told B
  refine ⟨b, fun p st κ₀ K₁ K' W I M g q D v shut h1 h2 h3 h4 h5 h6 => ?_⟩
  have t := H p st κ₀ K₁ K' W I M g q D v shut h1 h2 h3 h4 h5 h6
  rw [← h] at t
  exact ⟨_, _, t⟩

/-- **`smallTool` answers E2 by the program of the exterior.** -/
def toolNears {σs σl : Type} (K : Kit σs σl) : Nears (smallTool K) K where
  site := siteAt
  kept x := ⟨x.q, x.c, x.E⟩
  near _ _ _ _ _ _ := rfl
  stand _ := List.length_mapIdx

theorem tool_told (B : ℕ) {σs σl : Type} (K : Kit σs σl) : TriTold B (toolNears K) := tri_told B _ fun _ => rfl

end RangeLIS.Curve.Little
