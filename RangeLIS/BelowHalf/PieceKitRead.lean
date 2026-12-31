module

public import RangeLIS.BelowHalf.PieceKitDefs

/-!
# Range LIS with both operations below `√n`, parts 8 and 9: a small piece as a `Kit`, outputs, prices and readers

Used by `PieceKit.lean`.

* `out_thru`, `moves_thru`: the outputs of a piece (`Spot.Out`, `Spot.Moves`) are the maxima `thru` and the changes `Wave` of the routes.
* `unit_le`: one reading of an input costs `κ₀ + 1`, so one unit of the piece at most doubles.
* `read_at`, `setup_good`: the readers of a new version return the starts and the vectors of the caller, and the setup of the version is `Good`.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Route.OfPiece

open Steps WaveLIS
open DynLIS.CubeOuter (Price)
open Piece (Spot PieceOps PieceInv PieceGood Ink Inputs Setup Covered Turns shifted sign)

variable {ι γ τ ν ρ : Type}

/-! ### Outputs -/

theorem out_thru (q : Spot) (Z : List Point) {l j : ℤ} (β : ℤ → ℤ) (h : l ≤ j) : q.Out Z l β j (thru (strip Z q.x₀ q.x₁) l β j) := by
  unfold thru
  rw [dif_pos h]
  constructor
  · obtain ⟨t, ht, e⟩ := Finset.exists_mem_eq_sup' (⟨l, Finset.mem_Icc.2 ⟨le_rfl, h⟩⟩ : (Finset.Icc l j).Nonempty) fun t => β t + strip Z q.x₀ q.x₁ t j
    exact ⟨t, Finset.mem_Icc.1 ht, e⟩
  · rintro v ⟨t, ht, rfl⟩
    exact Finset.le_sup' (fun t => β t + strip Z q.x₀ q.x₁ t j) (Finset.mem_Icc.2 ht)

theorem thru_congr' (H : ℤ → ℤ → ℤ) {l b j : ℤ} {w w' : ℤ → ℤ} (h : ∀ t, l ≤ t → t ≤ b → w t = w' t) (hj : j ≤ b) : thru H l w j = thru H l w' j := by
  unfold thru
  split_ifs with c
  · refine Finset.sup'_congr _ rfl fun t ht => ?_
    have := Finset.mem_Icc.1 ht
    rw [h t this.1 (this.2.trans hj)]
  · rfl

/-- An interval of `Moves` is a change of `thru`. -/
theorem moves_thru {q : Spot} {l : ℤ} {up : Bool} {Z Z' : List Point} {β β' w w' : ℤ → ℤ} {J : ℤ × ℤ} (h : q.Moves l up Z Z' β β' J)
    (e : ∀ t, l ≤ t → t ≤ q.b → β t = w t) (e' : ∀ t, l ≤ t → t ≤ q.b → β' t = w' t) {j : ℤ} (h1 : l ≤ j) (h2 : j ≤ q.b) :
    thru (strip Z' q.x₀ q.x₁) l w' j = thru (strip Z q.x₀ q.x₁) l w j + (Wave.mk up J.1 J.2).at j := by
  rw [← thru_congr' _ e h2, ← thru_congr' _ e' h2]
  exact h.2 j _ _ h1 h2 (out_thru q Z β h1) (out_thru q Z' β' h1)

/-! ### Sizes and prices -/

theorem length_le_of_heights {a b : ℤ} {Z : List Point} (h : (Z.map Prod.snd).Nodup) (hb : ∀ z ∈ Z, a < z.2 ∧ z.2 ≤ b) : Z.length ≤ (b - a).toNat := by
  have h1 : (Z.map Prod.snd).toFinset ⊆ Finset.Ioc a b := fun y hy => by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hy)
    exact Finset.mem_Ioc.2 (hb z hz)
  have h2 := Finset.card_le_card h1
  rwa [List.toFinset_card_of_nodup h, List.length_map, Int.card_Ioc] at h2

theorem holds_of {n T k : ℕ} {ws : List ℕ} {F : Frame} {Z : List Point} (h : F.Good n Z) : (spotOf n T ws F k).Holds Z where
  sorted := h.sorted
  heights := h.apart
  inside := h.inside
  size := by
    have h1 := length_le_of_heights h.apart fun z hz => (h.inside z hz).2
    have h2 := h.heights
    change Z.length ≤ n
    omega

/-- One step more for a reading at most doubles the price. -/
theorem unit_le (P : Price) (q : Spot) (κ₀ : ℕ) : q.unit P (κ₀ + 1) ≤ 2 * (P.unit q.n κ₀ * (q.ws.length + 1) ^ 2) := by
  unfold Spot.unit Price.unit
  calc P.c * DynLIS.CubeOuter.lg q.n ^ P.e * (κ₀ + 1 + 1) * (q.ws.length + 1) ^ 2
      ≤ P.c * DynLIS.CubeOuter.lg q.n ^ P.e * (2 * (κ₀ + 1)) * (q.ws.length + 1) ^ 2 := by gcongr; omega
    _ = _ := by ring

theorem div_le {m T : ℕ} (hT : 1 ≤ T) (h : m ≤ 2 * T ^ 2) : m / T ≤ 2 * T := Nat.div_le_of_le_mul (by nlinarith)

/-! ### Readers -/

section Readers

variable {U : Vecs ρ} {vec : ρ → ℤ → ℤ → (ℤ → ℤ) → Prop} {κ₀ : ℕ} {b : ℤ}

theorem low_get {R : Array (ℤ × ρ)} {i : ℕ} {p : ℤ × ρ} (h : R[i]? = some p) : (lowS R i).val = p.1 ∧ (lowS R i).cost = 1 := by
  simp [lowS, h]

theorem wt_get {R : Array (ℤ × ρ)} {i : ℕ} {p : ℤ × ρ} (h : R[i]? = some p) (t : ℤ) : (wtS U R i t).val = (U.rd p.2 t).val ∧ (wtS U R i t).cost = 1 + (U.rd p.2 t).cost := by
  simp [wtS, h]

/-- The roots stand for the vectors `ls`. -/
abbrev Stand (vec : ρ → ℤ → ℤ → (ℤ → ℤ) → Prop) (b : ℤ) (ins : List (ℤ × ρ)) (ls : List (ℤ × (ℤ → ℤ))) : Prop :=
  Match (fun i p => i.1 = p.1 ∧ vec i.2 p.1 b p.2) ins ls

/-- The start and the weights of the name `i`. -/
theorem read_at (hU : U.Good vec κ₀) {ins : List (ℤ × ρ)} {ls : List (ℤ × (ℤ → ℤ))} (H : Stand vec b ins ls) {i : ℕ} {p : ℤ × (ℤ → ℤ)} (hp : ls[i]? = some p) :
    ((lowS ins.toArray i).val = p.1 ∧ (lowS ins.toArray i).cost ≤ κ₀ + 1) ∧
      ∀ t, p.1 ≤ t → t ≤ b → (wtS U ins.toArray i t).val = p.2 t ∧ (wtS U ins.toArray i t).cost ≤ κ₀ + 1 := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hp
  have hi' : i < ins.length := H.length_eq ▸ hi
  have e : ins.toArray[i]? = some ins[i] := by simp [hi']
  obtain ⟨h1, h2⟩ := (List.forall₂_iff_get.1 H).2 i hi' hi
  simp only [List.get_eq_getElem] at h1 h2
  refine ⟨⟨(low_get e).1.trans h1, (low_get e).2.trans_le (Nat.le_add_left _ _)⟩, fun t h3 h4 => ?_⟩
  obtain ⟨r1, r2⟩ := hU.rd h2 h3 h4
  exact ⟨(wt_get e t).1.trans r1, (wt_get e t).2.trans_le (by omega)⟩

/-- **The setup of a new installation is good.** -/
theorem setup_good (hU : U.Good vec κ₀) {n T : ℕ} {ws : List ℕ} {F : Frame} {Z : List Point} {ins : List (ℤ × ρ)} {ls : List (ℤ × (ℤ → ℤ))} (hT : 1 ≤ T) (hn : T ≤ n)
    (hF : F.Good n Z) (hk : ins.length ≤ T) (hL : Feeds F ls) (H : Stand vec F.b ins ls) (s : ι) (g : γ) :
    ((Ver.mk (spotOf n T ws F ins.toArray.size) Z ins.toArray s g).setup U κ₀).Good := by
  have len := H.length_eq
  have sz : ins.toArray.size = ins.length := by simp
  have at' : ∀ i : ℤ, 0 ≤ i → i ≤ (ins.toArray.size : ℤ) - 1 → ∃ k : ℕ, ∃ p, i = k ∧ ls[k]? = some p ∧ p ∈ ls := fun i h1 h2 => by
    have h3 : i.toNat < ls.length := by omega
    exact ⟨i.toNat, ls[i.toNat], by omega, by simp [h3], List.getElem_mem h3⟩
  have two : ∀ (i k : ℕ) (p p' : ℤ × (ℤ → ℤ)), i < k → ls[i]? = some p → ls[k]? = some p' →
      p.1 ≤ p'.1 ∧ ∀ t u, p'.1 ≤ t → t ≤ u → u ≤ F.b → p.2 u + p'.2 t ≤ p.2 t + p'.2 u := fun i k p p' h hp hp' => by
    obtain ⟨h1, rfl⟩ := List.getElem?_eq_some_iff.1 hp
    obtain ⟨h2, rfl⟩ := List.getElem?_eq_some_iff.1 hp'
    exact List.pairwise_iff_getElem.1 hL.pair i k h1 h2 h
  refine ⟨⟨⟨hT, hn⟩, ⟨by change 2 ≤ 256; norm_num, by change 256 ≤ 400; norm_num⟩, hF.cols, hF.heights, ?_⟩, holds_of hF, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · change (ins.toArray.size : ℤ) - 1 - 0 ≤ n; omega
  · intro i h1 h2
    obtain ⟨k, p, rfl, hp, hm⟩ := at' i h1 h2
    have := hL.range p hm
    change F.a ≤ (lowS _ _).val ∧ (lowS _ _).val ≤ F.b
    rwa [(read_at hU H hp).1.1]
  · intro i k h1 h2 h3
    obtain ⟨i, p, rfl, hp, -⟩ := at' i h1 (h2.trans h3)
    obtain ⟨k, p', rfl, hp', -⟩ := at' k (h1.trans h2) h3
    change (lowS _ _).val ≤ (lowS _ _).val
    rw [(read_at hU H hp).1.1, (read_at hU H hp').1.1]
    rcases (Int.ofNat_le.1 h2).eq_or_lt with rfl | h
    · rw [Option.some.inj (hp.symm.trans hp')]
    · exact (two i k p p' h hp hp').1
  · intro i t h1 h2 h3 h4
    obtain ⟨i, p, rfl, hp, hm⟩ := at' i h1 h2
    obtain ⟨r1, r2⟩ := read_at hU H hp
    change (lowS _ _).val ≤ t at h3
    change t + 1 ≤ F.b at h4
    rw [r1.1] at h3
    change (wtS _ _ _ _).val ≤ (wtS _ _ _ _).val
    rw [(r2 t h3 (by omega)).1, (r2 (t + 1) (by omega) h4).1]
    exact hL.rise p hm t h3 h4
  · intro i k t u h1 h2 h3 h4 h5 h6
    obtain ⟨i, p, rfl, hp, -⟩ := at' i h1 (h2.trans h3)
    obtain ⟨k, p', rfl, hp', -⟩ := at' k (h1.trans h2) h3
    obtain ⟨r1, r2⟩ := read_at hU H hp
    obtain ⟨r1', r2'⟩ := read_at hU H hp'
    change (lowS _ _).val ≤ t at h4
    change u ≤ F.b at h6
    rw [r1'.1] at h4
    change (wtS _ _ _ _).val + (wtS _ _ _ _).val ≤ (wtS _ _ _ _).val + (wtS _ _ _ _).val
    rcases (Int.ofNat_le.1 h2).eq_or_lt with rfl | h
    · exact (add_comm _ _).le
    · obtain ⟨d1, d2⟩ := two i k p p' h hp hp'
      rw [(r2 u (by omega) h6).1, (r2' t h4 (by omega)).1, (r2 t (by omega) (by omega)).1, (r2' u (by omega) h6).1]
      exact d2 t u h4 h5 h6
  · intro i t h1 h2 h3 h4
    obtain ⟨i, p, rfl, hp, -⟩ := at' i h1 h2
    obtain ⟨r1, r2⟩ := read_at hU H hp
    change (lowS _ _).val ≤ t at h3
    rw [r1.1] at h3
    exact ⟨rfl, (r2 t h3 h4).2⟩
  · intro i h1 h2
    obtain ⟨i, p, rfl, hp, -⟩ := at' i h1 h2
    exact ⟨rfl, (read_at hU H hp).1.2⟩

end Readers

end RangeLIS.BelowHalf.Route.OfPiece
