import RangeLIS.Short.BottomGood
import RangeLIS.Short.LeafSide

/-!
# Bottom units, part 6: prices

**`event_cost`**, **`birth_cost`** (`lem:static-index` (b), `lem:signed`): `≲ 1 + m + p` for `m` points and `p` sources.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Bottom

open RangeLIS.Steps
open RangeLIS.Curve hiding Place
open RangeLIS.Curve.Text (L pow_mono const_le six_le unit_le)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Short.LegRects (unit_square legRectsT)

variable {b : ℕ}

theorem Fits.now {W : Truth} {G : Given} {u D m : ℕ} (h : Fits W G u D m) : Fits W G D D m := ⟨h.place, h.seed, h.srcs, h.some, le_rfl, h.few.2, h.few.2⟩

theorem birth_cost : ∃ a, ∀ {W : Truth} {G : Given} {m : ℕ}, W.Ok b → Fits W G G.I.D₀ G.I.D₀ m → G.Z = ptsOf W G.I G.I.D₀ →
    (birthT G).cost ≤ L (12 * W.n) ^ a * (1 + G.Z.length + G.src.length) := by
  obtain ⟨β, hβ⟩ := LegRects.lem_static_index_b
  refine ⟨β + 1, fun {W G m} hW h hZ => ?_⟩
  have c := (hβ (12 * W.n) (ptsOf W G.I G.I.D₀) G.src G.I.a G.I.b G.I.d G.I.e G.i₀ (pts_fit hW G.I _) h.srcs.fit h.place.slab.2.1 h.place.labels.2.1 (h.long hW).1 (h.long hW).2).1
  have six := six_le (12 * W.n)
  have o := L_one (12 * W.n) β
  rw [← hZ] at c
  have e : (birthT G).cost = G.src.length + 1 + (G.src.length + 1 + (legRectsT G.Z G.src G.I.a G.I.b G.I.d G.I.e G.i₀).cost) := by
    unfold birthT
    cases hh : G.src with
    | nil => exact absurd hh h.some
    | cons x l => simp [hh]
  rw [e, pow_succ]
  generalize L (12 * W.n) ^ β = q at *
  generalize L (12 * W.n) = l at *
  have h1 : q * (1 + G.Z.length + G.src.length) * 6 ≤ q * (1 + G.Z.length + G.src.length) * l := Nat.mul_le_mul_left _ six
  have h2 : 1 * (1 + G.Z.length + G.src.length) ≤ q * (1 + G.Z.length + G.src.length) := Nat.mul_le_mul_right _ o
  have h3 : q * l * (1 + G.Z.length + G.src.length) = q * (1 + G.Z.length + G.src.length) * l := by ring
  omega

theorem event_cost : ∃ a, ∀ {W : Truth} {G : Given} {u t D m : ℕ} {v : PaperText.Below.Ev}, W.Ok b → Fits W G u D m → m ≤ 4 * W.n → (ptsOf W G.I t).length ≤ m →
    ptsOf W G.I D = Clock.onePt (ptsOf W G.I t) v → ((stateAt W G u t).event v).cost ≤ L (12 * W.n) ^ a * (1 + m + G.src.length) := by
  obtain ⟨β, hβ⟩ := LegRects.lem_static_index_b
  obtain ⟨P₂, h₂⟩ := rectGood
  obtain ⟨β₂, k₂⟩ := unit_square P₂
  refine ⟨β + β₂ + 2, fun {W G u t D m v} hW h hm ht hv => ?_⟩
  obtain ⟨g1, g2, -⟩ := gap_spec hW h
  have r := fun d => hβ (12 * W.n) (ptsOf W G.I d) G.src G.I.a G.I.b G.I.d G.I.e G.i₀ (pts_fit hW G.I d) h.srcs.fit h.place.slab.2.1 h.place.labels.2.1 (h.long hW).1 (h.long hW).2
  have c := (r D).1
  have l1 := (r D).2.2.1
  have l2 := (r u).2.2.1
  have f1 := h.few.1; have f2 := h.few.2
  have pos := h.pos
  have x := (h₂ (12 * W.n + 1) G.i₀ (G.i₀ + G.src.length - 1) G.I.d G.I.e (gapOf W G u D) (by omega) (h.rows hW) h.place.labels.2.1 ((h.long hW).2.trans (by push_cast; omega)) g2).1
  have o2 : P₂.unit (12 * W.n + 1 + (gapOf W G u D).length) 0 ≤ L (12 * W.n) ^ β₂ := k₂ (12 * W.n) _ (by nlinarith)
  have z : (editT v (ptsOf W G.I t)).val = ptsOf W G.I D ∧ (editT v (ptsOf W G.I t)).cost ≤ m + 1 := by
    rw [hv]; exact ⟨(editT_spec _ _).1, (editT_spec _ _).2.trans (by omega)⟩
  have e : ((stateAt W G u t).event v).cost = (editT v (ptsOf W G.I t)).cost + ((legRectsT (ptsOf W G.I D) G.src G.I.a G.I.b G.I.d G.I.e G.i₀).cost
      + ((legsOf W G u).2.length + 1 + ((legsOf W G D).2.length + 1 + (rectsT G.i₀ (G.i₀ + G.src.length - 1) G.I.d G.I.e (gapOf W G u D)).cost))) := by
    unfold BSt.event stateAt
    simp only [cost_bind, val_bind, cost_pure, cost_mapL, cost_appendL, val_mapL, val_appendL, z.1, Nat.add_zero]
    rfl
  change (legsOf W G D).2.length ≤ _ at l1
  change (legsOf W G u).2.length ≤ _ at l2
  have six := six_le (12 * W.n)
  have o := L_one (12 * W.n) β
  have o' := L_one (12 * W.n) β₂
  have big : L (12 * W.n) ^ (β + β₂ + 2) = L (12 * W.n) ^ β * L (12 * W.n) ^ β₂ * (L (12 * W.n) * L (12 * W.n)) := by ring
  have x' := x.trans (Nat.mul_le_mul o2 (Nat.add_le_add_right g1 1))
  have c' := c.trans (Nat.mul_le_mul_left _ (show 1 + (ptsOf W G.I D).length + G.src.length ≤ 1 + m + G.src.length by omega))
  have z' := z.2
  rw [e, big]
  generalize L (12 * W.n) ^ β = q at *
  generalize L (12 * W.n) ^ β₂ = q' at *
  generalize L (12 * W.n) = l at *
  have h1 : q ≤ q * q' := Nat.le_mul_of_pos_right _ o'
  have h2 : q' ≤ q * q' := Nat.le_mul_of_pos_left _ o
  have h3 : 1 ≤ q * q' := Nat.mul_pos o o'
  have h4 : 36 ≤ l * l := Nat.mul_le_mul six six
  generalize q * q' = Q at *
  have h5 : q * (1 + m + G.src.length) ≤ Q * (1 + m + G.src.length) := Nat.mul_le_mul_right _ h1
  have h6 : q' * (4 * m + 1) ≤ Q * (4 * (1 + m + G.src.length)) := Nat.mul_le_mul h2 (by omega)
  have h7 : 1 * (1 + m + G.src.length) ≤ Q * (1 + m + G.src.length) := Nat.mul_le_mul_right _ h3
  have h8 : Q * 36 * (1 + m + G.src.length) ≤ Q * (l * l) * (1 + m + G.src.length) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h4)
  nlinarith

end RangeLIS.Short.Bottom
