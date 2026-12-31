import RangeLIS.Short.FixedFresh
import RangeLIS.Short.LegCutMain

/-!
# lem:fixed, part 11: the calculation

**Paper:** `lem:fixed`, "Many points": "For legs this is a leg calculation, and for a transfer the calculation just described."

`calcFor`: the calculation of both kinds for the cuts of `cutT`.  **`calc_facts`**: it is a calculation; its last profiles are the scores that we want; its profiles at all cuts are those that the scores of the birth give; its new names.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Fixed

open RangeLIS.Curve hiding Place
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.BelowHalf.Meet (Mat Shape)

variable {b : ℕ} {W : Truth} {leg : Bool} {G : Given} {C : CalcData} {Zs : List (List PaperText.Below.Pt)} {g : ℕ}

noncomputable def calcFor (leg : Bool) (W : Truth) (G : Given) (C : CalcData) : Calc := ⟨C, G.I, if leg then (legCalc W G.I C (source' G.src G.i₀)).F else (transCalc W G.I C).F⟩

/-- The first names, in the words of KindLeg. -/
theorem cut_names (hs : Right true W G) (H : CutDone W G.I g G.src (r₀Of true G) (r₁Of true G) true C Zs) : C.i₁ = G.i₀ + G.src.length - 1 ∧ C.Sorts (source' G.src G.i₀) G.i₀ := by
  have l : C.i₁ = G.i₀ + G.src.length - 1 := H.last
  obtain ⟨s0, s1⟩ := H.sorts rfl
  have t1 := H.cuts.1.1
  have pos := List.length_pos_iff.2 (hs.some rfl)
  have s0 : C.fst 0 = G.i₀ + G.src.length - 1 + 1 := s0
  have s1 : ∀ f, 1 ≤ f → f ≤ C.t → (G.i₀ ≤ C.fst f ∧ C.fst f ≤ G.i₀ + G.src.length) ∧ ∀ j : ℕ, j < G.src.length → (C.fst f ≤ G.i₀ + j ↔ (G.src.getD j (0, 0)).1 ≤ C.cut f) := s1
  refine ⟨l, by omega, ?_, fun f hf => ?_, fun f f1 f2 i i1 i2 => ?_⟩
  · obtain ⟨a, b⟩ := s1 C.t t1 le_rfl
    have := (b 0 pos).2 (by rw [H.cuts.2.1.2, List.getD_eq_getElem _ _ pos]; exact (hs.srcs.1 _ (List.getElem_mem pos)).1.2)
    push_cast at this; omega
  · rcases Nat.eq_zero_or_pos f with rfl | p
    · omega
    · have := (s1 f p hf).1; omega
  · have := (s1 f f1 f2).2 (i - G.i₀).toNat (by omega)
    rw [show G.i₀ + ((i - G.i₀).toNat : ℤ) = i by omega] at this
    exact this

/-- **The calculation of lem:fixed.** -/
structure Facts (leg : Bool) (W : Truth) (G : Given) (C : CalcData) : Prop where
  ok : ∀ now, G.I.D₀ ≤ now → now ≤ W.es.length → (calcFor leg W G C).Ok W now
  last : ∀ D i z, (calcFor leg W G C).F D C.t i z = matOf leg W G D i z
  shape : C.shape G.I C.t = shapeOf leg G
  prof : ∀ D, ∀ f ≤ C.t, (calcFor leg W G C).F D f = cutOf leg W G D (C.cut f)
  has : ∀ f ≤ C.t, ∀ i, C.fst f ≤ i → i ≤ C.i₁ → (r₀Of leg G ≤ i ∧ i ≤ r₁Of leg G) ∧ Has leg G (C.cut f) i
  /-- the names whose first cut is behind the group `f + 1` -/
  enter : ∀ D, G.I.D₀ ≤ D → D ≤ W.es.length → ∀ f < C.t, ∀ i z, (C.newShape G.I (f + 1)).Feas i z → leg = true ∧ (calcFor leg W G C).F D (f + 1) i z = legSecond (ptsOf W (C.slab G.I (f + 1)) D) (C.cut (f + 1)) (source' G.src G.i₀) (Om W.n) i z
  zero : ∀ i z, (C.newShape G.I 0).Feas i z → leg = false

theorem calc_facts (hW : W.Ok b) (hG : Right leg W G) (H : CutDone W G.I g G.src (r₀Of leg G) (r₁Of leg G) leg C Zs) : Facts leg W G C := by
  have pl := hG.place
  have t1 := H.cuts.1.1
  cases leg with
  | true =>
    obtain ⟨l, so⟩ := cut_names hG H
    have ra := so.2.2.1
    have S : Sources G.I G.src := ⟨hG.some rfl, hG.srcs⟩
    have K := fun now h1 h2 => leg_calc (now := now) hW pl ⟨h1, h2⟩ H.cuts S l so
    refine ⟨fun now h1 h2 => (K now h1 h2).1, fun D i z => (K G.I.D₀ le_rfl pl.birth).2.1 D i z, ?_, fun _ _ _ => rfl, fun f hf i i1 i2 => ?_, fun D h1 h2 f hf i z q => ⟨rfl, (K D h1 h2).2.2 D h1 le_rfl f hf i z q⟩, fun i z q => ?_⟩
    · change full (C.fst C.t) C.i₁ _ _ = full G.i₀ (G.i₀ + G.src.length - 1) _ _
      rw [so.2.1, l]
    · have r := ra f hf
      refine ⟨⟨by change G.i₀ ≤ i; omega, by change i ≤ G.i₀ + G.src.length - 1; omega⟩, fun _ => ?_⟩
      rcases Nat.eq_zero_or_pos f with rfl | p
      · have := so.1; omega
      · exact (so.2.2.2 f p hf i (by omega) i2).1 i1
    · have := (feas_full.1 q).1
      have := so.1; omega
  | false =>
    have A : C.AllFirst G.I.d G.I.e := ⟨H.last, H.all rfl⟩
    have K := fun now h1 h2 => trans_calc (now := now) hW pl ⟨h1, h2⟩ H.cuts A
    refine ⟨fun now h1 h2 => (K now h1 h2).1, fun D i z => (K G.I.D₀ le_rfl pl.birth).2 D i z, ?_, fun D f hf => ?_, fun f hf i i1 i2 => ?_, fun D _ _ f hf i z q => ?_, fun _ _ _ => rfl⟩
    · change full (C.fst C.t) C.i₁ _ _ = full G.I.d G.I.e _ _
      rw [A.2 _ le_rfl, A.1]
    · exact trans_part hW (I := G.I) (J := ⟨G.I.g, G.I.a, C.cut f, G.I.d, G.I.e, G.I.D₀⟩) ⟨rfl, rfl, rfl⟩ le_rfl (H.cuts.inside hf).2
    · rw [A.2 f hf] at i1; rw [A.1] at i2
      exact ⟨⟨i1, i2⟩, fun h => by cases h⟩
    · have := (feas_full.1 q).1
      rw [A.2 _ hf, A.2 _ hf.le] at this; omega

end RangeLIS.Short.Fixed
