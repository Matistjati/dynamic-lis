module

public import RangeLIS.BelowHalf.PieceASmall
public import RangeLIS.BelowHalf.PartBuild
public import RangeLIS.BelowHalf.CertCount

/-!
# Part 7, the geometry of a small piece: where the terms lie

* `score_band`: a score between two vertices in the span needs only the points of the span. So each term may keep its own list of points, `band Z l w`, and an edit outside of the span
  does not change it (`band_off`).
* `Seat`: what the partition of part 6 says of one term. `seat_of`: it holds for all terms of `Spot.part`. The bounds `800 T` are what the imported indices ask for.
* `Rim`: what is true of the marks of a layer. `rim_of`: for all layers of a term. `rim_width`, `leg_fits`: how many marks there are, and the price of a leg index for all `2 ≤ B ≤ 400`.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Piece

open Steps WaveLIS Store
open DynLIS.CubeOuter (lg Win)
open Ord (PMat)

variable {q : Spot} {Z Z' Z₀ : List Point} {l w : ℤ} {n : ℕ}

/-! ### The points of a span -/

theorem score_band {p r : Point} (h1 : l ≤ p.2) (h2 : r.2 ≤ w) : score (band Z l w) p r = score Z p r := by
  unfold score band
  rw [List.filter_filter]
  congr 3
  refine List.filter_congr fun z _ => ?_
  rw [Bool.and_eq_left_iff_imp]
  simp only [WaveLIS.interior, decide_eq_true_eq]
  omega

theorem band_out (hZ : Sorted Z) (z : Point) (l w : ℤ) : band (Z.erase z) l w = (band Z l w).erase z := by
  rw [(nodup_sorted hZ).erase_eq_filter, (nodup_sorted (sorted_band hZ l w)).erase_eq_filter]
  unfold band
  rw [List.filter_filter, List.filter_filter]
  exact List.filter_congr fun _ _ => Bool.and_comm _ _

theorem band_off (hZ : Sorted Z) {z : Point} (h : ¬ (l < z.2 ∧ z.2 ≤ w)) : band (Z.erase z) l w = band Z l w := by
  rw [band_out hZ]
  exact List.erase_of_not_mem fun m => h (mem_band.1 m).2

theorem Spot.Holds.band (h : q.Holds Z) : band Z q.a q.b = Z :=
  List.filter_eq_self.2 fun z hz => decide_eq_true (h.inside z hz).2

theorem winOf_holds (t : Term) (k : ℕ) (y : ℤ) : (winOf t k).Holds y ↔ t.Sees y := by simp [winOf, Win.Holds, Term.Sees]

theorem winOf_covers (t : Term) (k : ℕ) (i j : ℤ) : (winOf t k).Covers i j ↔ t.l ≤ i ∧ j ≤ t.w := by simp [winOf, Win.Covers]

/-- The window of a term has exactly the points of the span. -/
theorem winOf_pts (h : q.Holds Z) (t : Term) (k : ℕ) : (winOf t k).pts (BelowHalf.band Z t.l t.w) q.x₀ q.x₁ = BelowHalf.band Z t.l t.w := by
  refine List.filter_eq_self.2 fun z hz => ?_
  have m := mem_band.1 hz
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, winOf_holds]
  exact ⟨(h.inside z m.1).1, m.2⟩

/-! ### The partition -/

/-- One term of the partition, with the points `Z₀` of the installation. -/
structure Seat (q : Spot) (Z₀ : List Point) (e : Entry) : Prop where
  takes : q.Takes e.term
  inside : q.a ≤ e.term.l ∧ e.term.w ≤ q.b
  pts : e.pts = band Z₀ e.term.l e.term.w
  short : e.term.kind ≠ .high → DynLIS.lis (e.pts.map Prod.snd) ≤ 800 * q.T
  high : e.term.kind = .high → q.B * q.T ≤ DynLIS.lis (e.pts.map Prod.snd)

theorem part_is (hq : q.Good) (h : q.Holds Z₀) : IsPart Z₀ q.x₀ q.x₁ q.B q.T q.T (perNode q.B q.n) q.a q.b (q.part Z₀) := by
  have := partS_spec (P := q.T) hq.bins.1 hq.scale.1 h.sorted hq.cols.1 (fun z hz => (h.inside z hz).1) h.size ((q.b - q.a).toNat + 1) q.a q.b 0 hq.heights.2.1 (Nat.lt_succ_self _)
  rwa [h.band] at this

/-- The longest chain of the span. -/
theorem strip_span (h : q.Holds Z₀) {e : Entry} (hp : e.pts = band Z₀ e.term.l e.term.w) : strip Z₀ q.x₀ q.x₁ e.term.l e.term.w = DynLIS.lis (e.pts.map Prod.snd) := by
  unfold strip score
  have : e.pts = Z₀.filter (WaveLIS.interior (q.x₀, e.term.l) (q.x₁, e.term.w)) := by
    rw [hp, BelowHalf.band]
    refine List.filter_congr fun z hz => decide_eq_decide.2 ?_
    have := (h.inside z hz).1
    exact ⟨fun h => ⟨this.1, h.1, this.2, h.2⟩, fun h => ⟨h.2.1, h.2.2.2⟩⟩
  rw [← this]

theorem seat_of (hq : q.Good) (h : q.Holds Z₀) {e : Entry} (he : e ∈ (q.part Z₀).entries) : Seat q Z₀ e := by
  have ok := (part_is hq h).entry e he
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := ok.bounds
  have s := strip_span h ok.pts
  have := hq.heights
  refine ⟨⟨by omega, b2, b5, b3, b6, by omega⟩, ⟨b1, b4⟩, ok.pts, fun hk => ?_, fun hk => ?_⟩
  · have hB := hq.bins.2
    have g : q.B * q.T ≤ 400 * q.T := Nat.mul_le_mul_right _ hB
    match k : e.term.kind with
    | .high => exact absurd k hk
    | .leaf =>
      have a := (ok.leaf k).1
      have b := DynLIS.lis_le_length (e.pts.map Prod.snd)
      rw [List.length_map] at b; omega
    | .low =>
      have a := ok.low k
      rw [s] at a
      have : DynLIS.lis (e.pts.map Prod.snd) < 2 * (q.B * q.T) := by exact_mod_cast a
      omega
  · have a := (ok.high hk).1
    rw [s] at a; exact_mod_cast a

/-! ### Marks -/

/-- The marks of a layer of the term `t`. -/
structure Rim (q : Spot) (t : Term) (ps : Array Point) : Prop where
  inside : ∀ p : ℤ, 0 ≤ p → p ≤ (ps.size : ℤ) - 1 → (q.x₀ < (mark ps p).1 ∧ (mark ps p).1 ≤ q.x₁) ∧ t.l < (mark ps p).2 ∧ (mark ps p).2 ≤ t.w
  stairs : ps.toList.Pairwise fun p r => r.1 < p.1 ∧ p.2 ≤ r.2
  apart : ∀ p ∈ ps.toList, ∀ r ∈ ps.toList, p.1 < r.1 → p.2 < r.2 → False

theorem mark_mem {ps : Array Point} {p : ℤ} (h1 : 0 ≤ p) (h2 : p ≤ (ps.size : ℤ) - 1) : mark ps p ∈ ps.toList ∧ ps.toList[p.toNat]? = some (mark ps p) := by
  have h : p.toNat < ps.size := by omega
  have e : mark ps p = ps[p.toNat] := by simp [mark, Array.getD, h]
  rw [e]
  exact ⟨Array.getElem_mem_toList h, by simp [h]⟩

theorem mark_of {ps : Array Point} {i : ℕ} {p : Point} (h : ps.toList[i]? = some p) : i < ps.size ∧ mark ps i = p := by
  obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 h
  have h1' : i < ps.size := by simpa using h1
  exact ⟨h1', by simpa [mark, Array.getD, h1'] using h2⟩

theorem Rim.marks {t : Term} {ps : Array Point} (h : Rim q t ps) : Sel.Marks q.x₀ q.x₁ 0 ((ps.size : ℤ) - 1) (mark ps) where
  col p h1 h2 := by have := (h.inside p h1 h2).1; omega
  nw p r h1 h2 hpr := by
    rcases hpr.eq_or_lt with rfl | lt
    · exact ⟨le_rfl, le_rfl⟩
    · have a := (mark_mem h1.1 h1.2).2
      have b := (mark_mem h2.1 h2.2).2
      obtain ⟨a1, a2⟩ := List.getElem?_eq_some_iff.1 a
      obtain ⟨b1, b2⟩ := List.getElem?_eq_some_iff.1 b
      have := List.pairwise_iff_getElem.1 h.stairs p.toNat r.toNat a1 b1 (by have := h1.1; omega)
      rw [a2, b2] at this
      exact ⟨this.1.le, this.2⟩

theorem mem_layers {B : ℕ} {ws : List ℕ} {Y : List Point} (hY : Sorted Y) {M : List Point} (h : M ∈ (layersS B ws Y).val.2) :
    ∃ r, M = layer B (DynLIS.lis (Y.map Prod.snd)) Y r := by
  rw [(layersS_spec hY ws).2] at h
  obtain ⟨w, -, e⟩ := List.mem_map.1 h
  exact ⟨_, e.symm⟩

theorem rim_of (h : q.Holds Z₀) {e : Entry} (hs : Seat q Z₀ e) {ps : Array Point} (hps : ps.toList ∈ (layersS q.B q.ws e.pts).val.2) : Rim q e.term ps := by
  have hY : Sorted e.pts := by rw [hs.pts]; exact sorted_band h.sorted _ _
  obtain ⟨r, hr⟩ := mem_layers hY hps
  refine ⟨fun p h1 h2 => ?_, by rw [hr]; exact layer_anti hY r, fun p hp p' hp' => ?_⟩
  · have m := (mark_mem h1 h2).1
    rw [hr] at m
    have m := (mem_layer.1 m).2.1
    rw [hs.pts] at m
    have m := mem_band.1 m
    exact ⟨(h.inside _ m.1).1, m.2⟩
  · rw [hr] at hp hp'; exact layer_apart hY hp hp'

/-! ### Prices -/

/-- The number of marks of a high term. -/
theorem rim_width (hq : q.Good) (h : q.Holds Z₀) {e : Entry} (hs : Seat q Z₀ e) (hk : e.term.kind = .high) {M : List Point} (hM : M ∈ (layersS q.B q.ws e.pts).val.2) :
    M.length * q.T ≤ e.pts.length := by
  have hY : Sorted e.pts := by rw [hs.pts]; exact sorted_band h.sorted _ _
  obtain ⟨r, rfl⟩ := mem_layers hY hM
  exact layer_width (by have := hq.bins.1; omega) (hs.high hk) r

theorem leg_fits {B S H m r k : ℕ} (hB : 2 ≤ B ∧ B ≤ 400) (h1 : B * S ≤ H) (h2 : H ≤ m) (h3 : r * H ≤ B * m) (hk : k = 0 ∨ 800 * S * 2 ^ (k - 1) < H) :
    (r + 1) * (1 + 2 ^ k) * S ≤ 4 * m := by
  have a : B * ((1 + 2 ^ k) * S) ≤ 2 * H := by
    rcases hk with rfl | hk
    · calc B * ((1 + 2 ^ 0) * S) = 2 * (B * S) := by ring
        _ ≤ 2 * H := Nat.mul_le_mul_left _ h1
    · cases k with
      | zero =>
        calc B * ((1 + 2 ^ 0) * S) = 2 * (B * S) := by ring
          _ ≤ 2 * H := Nat.mul_le_mul_left _ h1
      | succ k =>
        rw [Nat.add_sub_cancel] at hk
        calc B * ((1 + 2 ^ (k + 1)) * S) = B * S + B * (2 * (S * 2 ^ k)) := by ring
          _ ≤ B * S + 400 * (2 * (S * 2 ^ k)) := Nat.add_le_add_left (Nat.mul_le_mul_right _ hB.2) _
          _ = B * S + 800 * S * 2 ^ k := by ring
          _ ≤ 2 * H := by omega
  have b : B * ((r + 1) * (1 + 2 ^ k) * S) ≤ B * (4 * m) := by
    calc B * ((r + 1) * (1 + 2 ^ k) * S) = (r + 1) * (B * ((1 + 2 ^ k) * S)) := by ring
      _ ≤ (r + 1) * (2 * H) := Nat.mul_le_mul_left _ a
      _ = 2 * (r * H) + 2 * H := by ring
      _ ≤ 2 * (B * m) + B * m := Nat.add_le_add (Nat.mul_le_mul_left _ h3) (Nat.mul_le_mul hB.1 h2)
      _ ≤ B * (4 * m) := by nlinarith
  exact Nat.le_of_mul_le_mul_left b (by omega)

end RangeLIS.BelowHalf.Piece
