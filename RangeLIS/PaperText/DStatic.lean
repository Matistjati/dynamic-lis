import RangeLIS.PaperText.DBridge
import RangeLIS.PaperText.DLayerDefs
import RangeLIS.CubeBlock.Snap

/-!
# `lem:static-scores`, from the library's `snapGood`

The library's structure (`CubeBlock/SnapDefs.lean`) wants points and sources without common coordinates.  So we do what
the text does in the appendix: a coordinate `j` of a point becomes `2j`, and a coordinate `j` of a vertex `2j+1`.
-/

namespace RangeLIS.PaperText

open Legs DynLIS.CubeOuter DynLIS.CubeBlock

namespace Legs

/-- A coordinate `j` of a point becomes `2j`. -/
def dblP (c : Pair) : Pair := (2 * c.1, 2 * c.2)
/-- A coordinate `j` of a vertex becomes `2j+1`. -/
def dblV (u : Pair) : Pair := (2 * u.1 + 1, 2 * u.2 + 1)

theorem dblP_inj : Function.Injective dblP := fun a b h => by
  have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
  simp only [dblP] at h1 h2
  exact Prod.ext (by omega) (by omega)

/-- A map that respects `≺` in both directions does not change the length. -/
theorem len_image {f : Pair → Pair} (hf : Function.Injective f) (h : ∀ a b, f a ≺ f b ↔ a ≺ b) (A : Finset Pair) :
    len (A.image f) = len A := by
  classical
  apply le_antisymm
  · rw [len_le_iff]
    intro C hC hc
    have e : C = (A.filter fun a => f a ∈ C).image f := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter]
      constructor
      · intro hx
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (hC hx)
        exact ⟨a, ⟨ha, hx⟩, rfl⟩
      · rintro ⟨a, ⟨_, ha⟩, rfl⟩; exact ha
    rw [e, Finset.card_image_of_injective _ hf]
    refine card_le_len (Finset.filter_subset _ _) ?_
    intro a ha b hb hab
    have := hc (f a) (Finset.mem_filter.mp ha).2 (f b) (Finset.mem_filter.mp hb).2 (fun e => hab (hf e))
    rwa [h, h] at this
  · rw [len_le_iff]
    intro C hC hc
    rw [← Finset.card_image_of_injective C hf]
    refine card_le_len (Finset.image_subset_image hC) ?_
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    have := hc a ha b hb (fun e => hxy (by rw [e]))
    rwa [h, h]

/-- "This does not change any of the relations `u < c`, `c ≤ v` and `u ≤ v` that define the scores." -/
theorem ch_dbl (P : Finset Pair) {u v : Pair} (h : u ≤ v) : ch (P.image dblP) (dblV u) (dblV v) = ch P u v := by
  have h' : dblV u ≤ dblV v := ⟨by have := h.1; simp only [dblV]; omega, by have := h.2; simp only [dblV]; omega⟩
  unfold ch
  rw [ite_eq_left h, ite_eq_left h', Finset.filter_image, len_image dblP_inj]
  · congr 2
    apply Finset.filter_congr
    intro c _
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      simp only [dblV, dblP] at h1 h2 h3 h4
      exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨by simp only [dblV, dblP]; omega, by simp only [dblV, dblP]; omega⟩,
        by simp only [dblV, dblP]; omega, by simp only [dblV, dblP]; omega⟩
  · intro a b
    constructor
    · rintro ⟨h1, h2⟩; simp only [dblP] at h1 h2; exact ⟨by omega, by omega⟩
    · rintro ⟨h1, h2⟩; exact ⟨by simp only [dblP]; omega, by simp only [dblP]; omega⟩

/-- The structure for the pivots `p` and the points `P`: the library's program on the doubled coordinates. -/
noncomputable def static (M Y : ℕ) {r : ℕ} (p : Fin r → Pair) (P : Finset Pair) :=
  snapOps.build (2 * (M + Y) + 1) (List.ofFn fun i => dblV (p i)) (gridOf (P.image dblP))

end Legs

/-- **lem:static-scores.**  "Let `p₁,…,p_r` be an antichain of vertices, and let `m` points be given.  One can build in
`Õ(m+r)` time a structure that returns `ch(p_i,u)` for any `i` and any vertex `u ≥ p_i` in `Õ(1)` time."
`Õ` is `c·(lg n)^e` with `n = 2(M+Y)+1`; `c` and `e` are constants.
Differences: the lemma is said for points in `[1,M]×[1,Y]` with different positions and different keys, as they always
are in the paper; time is the number of steps of the library's program (`snapOps`), which gets the points sorted by
position and with doubled coordinates. -/
theorem lem_static_scores : ∃ c e : ℕ, ∀ (M Y r : ℕ) (p : Fin r → Pair) (P : Finset Pair), Pivots M Y p →
    PointSet M Y P →
      (static M Y p P).cost ≤ c * lg (2 * (M + Y) + 1) ^ e * (P.card + r + 1) ∧
      ∀ i u, IsVertex M Y u → p i ≤ u →
        (snapOps.read (static M Y p P).val i (dblV u)).val = ch P (p i) u ∧
        (snapOps.read (static M Y p P).val i (dblV u)).cost ≤ c * lg (2 * (M + Y) + 1) ^ e := by
  obtain ⟨⟨c, e⟩, h⟩ := snapGood
  refine ⟨c, e, fun M Y r p P hp hP => ?_⟩
  have inj : InjPos (P.image dblP) := by
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    simp only [dblP] at hxy
    rw [hP.injPos a ha b hb (by omega)]
  have hkey : ∀ x ∈ gridOf (P.image dblP), ∀ y ∈ gridOf (P.image dblP), x.2 = y.2 → x = y := by
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (mem_gridOf.mp hx)
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (mem_gridOf.mp hy)
    simp only [dblP] at hxy
    rw [hP.injKey a ha b hb (by omega)]
  have hnod : ((gridOf (P.image dblP)).map Prod.snd).Nodup :=
    List.Nodup.map_on (fun x hx y hy e => hkey x hx y hy e) (gridOf_nodup _)
  have hanti : Antichain (List.ofFn fun i => dblV (p i)) := by
    unfold Antichain
    rw [List.pairwise_ofFn]
    intro i j hij
    obtain ⟨h1, h2⟩ := hp.anti i j hij
    exact ⟨by simp only [dblV]; omega, by simp only [dblV]; omega⟩
  have key := h (2 * (M + Y) + 1) (List.ofFn fun i => dblV (p i)) (gridOf (P.image dblP)) (gridOf_sorted inj) hnod hanti
    ?_ ?_
  · obtain ⟨h1, h2⟩ := key
    rw [List.length_ofFn, length_gridOf, Finset.card_image_of_injective _ dblP_inj] at h1
    have unit : Price.unit ⟨c, e⟩ (2 * (M + Y) + 1) 0 = c * lg (2 * (M + Y) + 1) ^ e := by simp [Price.unit]
    rw [unit] at h1
    refine ⟨h1, fun i u hu hiu => ?_⟩
    have hle : dblV (p i) ≤ dblV u :=
      ⟨by have := hiu.1; simp only [dblV]; omega, by have := hiu.2; simp only [dblV]; omega⟩
    obtain ⟨a1, a2, a3, a4⟩ := hu
    obtain ⟨h3, h4⟩ := h2 i (dblV (p i)) (dblV u) (by
      rw [List.getElem?_eq_getElem (by simp)]; simp) hle
      (by simp only [dblV]; push_cast; omega) (by simp only [dblV]; push_cast; omega)
    rw [unit] at h4
    refine ⟨?_, h4⟩
    unfold static
    rw [h3, ← ch_dbl P hiu, ch_eq_ext inj]
    unfold ext
    rw [ite_eq_left hle]
  · intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (mem_gridOf.mp hz)
      have h1 := hP.pos a ha; have h2 := hP.key a ha
      simp only [dblP]; push_cast; omega
    · obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp hz
      obtain ⟨a1, a2, a3, a4⟩ := hp.vert i
      simp only [dblV]; push_cast; omega
  · intro z hz q hq
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (mem_gridOf.mp hz)
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp hq
    simp only [dblV, dblP]; omega

/-- From the proof (appendix "Static scores"): "If `i` prefers west and `i < i'`, `p_{i'} ≤ u`, then `i'` prefers west, too."
`w` is the vertex to the west of `u` with the same key, `t` the one to the south with the same position; `i` prefers west
if `p_i ≤ w` and `σ_i(w) ≥ σ_i(t)`, where `σ_i(t) = -∞` if `p_i ≰ t`. -/
theorem static_prefers_west {M Y r : ℕ} {p : Fin r → Pair} {P : Finset Pair} (hp : Pivots M Y p) (hP : PointSet M Y P)
    {i i' : Fin r} (hi : i < i') {u w t : Pair} (hw : w.2 = u.2 ∧ w.1 ≤ u.1) (ht : t.1 = u.1 ∧ t.2 ≤ u.2)
    (hu : p i' ≤ u) (h1 : p i ≤ w) (h2 : p i ≤ t → ch P (p i) t ≤ ch P (p i) w) :
    p i' ≤ w ∧ (p i' ≤ t → ch P (p i') t ≤ ch P (p i') w) := by
  obtain ⟨a1, a2⟩ := hp.anti i i' hi
  have b1 := h1.1; have b2 := hu.2
  refine ⟨⟨by omega, by omega⟩, fun h => ?_⟩
  have b3 := h.2
  have h3 := h2 ⟨by omega, by omega⟩
  have := ch_monge hP.injPos (p := p i) (u := p i') (q := t) (v := w) ⟨a1.le, a2.le⟩ ⟨by omega, by omega⟩
  omega

end RangeLIS.PaperText
