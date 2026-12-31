import RangeLIS.PaperText.ISizeSide
import RangeLIS.CubeBlock.SizeFace

/-!
# The size of the numbers in the legs of a layer, `legOps legsT`

The same statements as in the library for `legsAt` (`CubeBlock/SizeFace.lean`, `BelowHalf/SizeHighSpan.lean`, `BelowHalf/SizeIndex.lean`), with the same conditions `K9.Leg P m k`, `K9.Few m` and the same bounds:
`leg_newT`, `leg_changeT`, `leg_build_fewT`, `leg_event_fewT`, `new_leg_readsT`.  They hold for any points, pivots, states and events, right or wrong.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below

open RangeLIS RangeLIS.Steps WaveLIS DynLIS.CubeOuter DynLIS.CubeBlock DynLIS.CubeBlock.K9
open RangeLIS.PaperText.Cube (legsT)

variable {P : ℤ} {m k : ℕ}

/-- **An event at any place.** -/
theorem leg_changeT {T n : ℕ} {l r : ℤ} {s : Face Nums.LegS} (h : Leg P m k s) (z : Point) (add : Bool) :
    ((legOps legsT T n l r).event s z add).val.1 = s ∧ Leg P m (k + 1) ((legOps legsT T n l r).event s z add).val.2.1 := by
  change (legEventS legsT (frame n l r) s z).val.1 = s ∧ Leg P m (k + 1) (legEventS legsT (frame n l r) s z).val.2.1
  have up : grown P m k ≤ grown P m (k + 1) := grown_mono (Nat.le_succ k)
  simp only [legEventS, val_bind, val_ite]
  split_ifs
  · exact ⟨rfl, h.piv, grown_succ ▸ toggleT_held grown_pos cap_pos h.up _, h.dn.mono up⟩
  · exact ⟨rfl, h.piv, h.up.mono up, grown_succ ▸ toggleT_held grown_pos cap_pos h.dn _⟩

/-- **New legs.** -/
theorem leg_newT (T : ℕ) {n : ℕ} {l r : ℤ} (h : Room P n l r) (W : Win) {Z ps : List Point} (hZ : ∀ z ∈ Z, Nums.pt P z) (hp : ∀ p ∈ ps, Nums.pt P p) (lZ : Z.length ≤ m) (lp : ps.length ≤ m) :
    Leg P m 0 ((legOps legsT T n l r).build W Z ps).val := by
  have p1 : (1 : ℤ) ≤ P := by have := h.num; omega
  have sq : P ≤ P ^ 2 := by nlinarith
  obtain ⟨g1, g2⟩ := cap_ge (m := m) p1
  obtain ⟨c1, c2⟩ := cap_room (m := m) h.num
  obtain ⟨b1, b2⟩ := h.box
  have s := split_length (frame n l r) ps.toArray Z []
  have b := back_length (frame n l r) ps []
  have q := split_part (frame n l r) ps.toArray (Nums.pt (edge P)) Z [] (fun z hz => ⟨(h.codes (hZ z hz)).1, (h.codes (hZ z hz)).2.2.1⟩) (by simp)
  have t := back_part (frame n l r) (Nums.pt (edge P)) ps [] (fun z hz => (h.codes (hp z hz)).2.2.2) (by simp)
  have n1 : (size n : ℤ) ≤ edge P := by have := size_edge h.num; unfold edge; omega
  have x1 : |(frame n l r).X| ≤ edge P := b1.trans (by unfold edge; omega)
  have y1 : |(frame n l r).Y| ≤ edge P := b2.trans (by unfold edge; omega)
  have z0 : grown P m 0 = 4 * m := by unfold grown; push_cast; ring
  have key : ∀ (cut : ℤ → Steps ℤ) (src Z : List Point), (∀ p ∈ src ++ Z, Nums.pt (edge P) p) → src.length ≤ m → Z.length ≤ m →
      K8.Held (cap P m) (4 * m) m (legsT.build (size n) T (frame n l r).X (frame n l r).Y cut src Z).val := fun cut src Z a b c => newT_held T cut n1 x1 y1 a b c c1 c2
  simp only [List.length_nil, add_zero] at s b
  change Leg P m 0 (legBuildS legsT T n (frame n l r) Z ps).val
  simp only [legBuildS, val_bind, val_pure, val_mapL, val_toArrayL]
  refine ⟨⟨by rw [List.size_toArray]; have : (ps.length : ℤ) ≤ m := (by exact_mod_cast lp); have : 0 ≤ edge P := (by unfold edge; positivity); omega, fun p h => Nums.pt_mono g2 (hp p (by simpa using h))⟩, ?_, ?_⟩ <;> rw [z0]
  · dsimp only
    refine key _ _ _ (fun p hq => ?_) (by rw [List.length_map]; exact lp) (by omega)
    rcases List.mem_append.1 hq with hq | hq
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hq
      exact (h.codes (hp z hz)).2.1
    · exact q p (List.mem_append_left _ hq)
  · dsimp only
    refine key _ _ _ (fun p hq => ?_) (by omega) (by omega)
    rcases List.mem_append.1 hq with hq | hq
    · exact t p hq
    · exact q p (List.mem_append_right _ hq)

/-- **New legs have at most `m` pivots on each side.** -/
theorem leg_build_fewT {T n m : ℕ} {l r : ℤ} (W : Win) (Z : List Point) {ps : List Point} (h : ps.length ≤ m) : Few m ((legOps legsT T n l r).build W Z ps).val := by
  have b := back_length (frame n l r) ps []
  constructor
  · change ((mapL (frame n l r).pivot ps).val).length ≤ m
    rw [val_mapL, List.length_map]; exact h
  · change (K9.backS (frame n l r) ps []).val.length ≤ m
    rw [b, List.length_nil]; exact h

/-- **One event**, at any point: at most `m` reports. -/
theorem leg_event_fewT {T n m : ℕ} {l r : ℤ} {s : Face Nums.LegS} (h : Few m s) (z : Point) (up : Bool) :
    Few m ((legOps legsT T n l r).event s z up).val.2.1 ∧ ((legOps legsT T n l r).event s z up).val.2.2.length ≤ m := by
  change Few m (legEventS legsT (frame n l r) s z).val.2.1 ∧ (legEventS legsT (frame n l r) s z).val.2.2.length ≤ m
  simp only [legEventS, val_bind, val_ite]
  split_ifs
  · obtain ⟨a, b⟩ := toggleT_length s.up ((frame n l r).point z)
    simp only [val_pure, val_mapL, List.length_map]
    refine ⟨⟨?_, h.2⟩, b.trans h.1⟩
    change (Cube.Layer.toggleT K8.real s.up ((frame n l r).point z)).val.1.env.src.length ≤ m
    rw [a]; exact h.1
  · obtain ⟨a, b⟩ := toggleT_length s.dn ((frame n l r).turn ((frame n l r).point z))
    simp only [val_pure, bands_length, List.length_nil, Nat.add_zero]
    refine ⟨⟨h.1, ?_⟩, b.trans h.2⟩
    change (Cube.Layer.toggleT K8.real s.dn ((frame n l r).turn ((frame n l r).point z))).val.1.env.src.length ≤ m
    rw [a]; exact h.2

/-- **The values of new legs**, for any arguments. -/
theorem new_leg_readsT {n m : ℕ} (T : ℕ) (l r : ℤ) (W : Win) {Z ps : List Point} (hZ : Z.length ≤ m) (hp : ps.length ≤ m) (t : ℕ) (i : ℤ) :
    |((legOps legsT T n l r).readF ((legOps legsT T n l r).build W Z ps).val t i).val| ≤ legCap n m ∧ |((legOps legsT T n l r).readB ((legOps legsT T n l r).build W Z ps).val t i).val| ≤ legCap n m := by
  have s := split_length (frame n l r) ps.toArray Z []
  have b := back_length (frame n l r) ps []
  have key : ∀ a c : ℕ, a ≤ m → c ≤ m → ((a : ℤ) + 2 * c) * (size n + 2) ≤ legCap n m := fun a c ha hc => by
    unfold legCap
    exact mul_le_mul_of_nonneg_right (by omega) (by positivity)
  constructor
  · simp only [legOps, legFrontS, legBuildS, val_bind, val_pure, val_ite, val_toArrayL]
    split_ifs
    · simp only [val_pure, abs_zero]; unfold legCap; positivity
    · refine (newT_reads ..).trans (key _ _ ?_ ?_)
      · simp only [List.length_nil] at b; omega
      · simp only [List.length_nil] at s; omega
  · simp only [legOps, legBackS, legBuildS, val_bind, val_pure, val_toArrayL, val_mapL]
    refine (newT_reads ..).trans (key _ _ ?_ ?_)
    · rw [List.length_map]; exact hp
    · simp only [List.length_nil] at s; omega

end RangeLIS.PaperText.Below
