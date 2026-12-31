import RangeLIS.Short.BottomState

/-!
# Bottom units, part 4: right answers

**Paper (short proof):** `sec:sizes`, `lem:static-index` (b), `lem:signed`, eq:steep.

`Fits`: the hypotheses about a place and its sources that the parent keeps.  **`state_good`**: the helper of `stateAt` is right: present and saved legs are read directly, `2 k` flags and the price `≲ k` for `k` events, and the exact test of one box.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Bottom

open RangeLIS.Steps
open WaveLIS (score Sorted)
open RangeLIS.Curve hiding Place
open RangeLIS.Curve.Text (L pow_mono const_le six_le unit_le)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.BelowHalf.Meet (Mat Shape)
open RangeLIS.Short.LegRects (legRectsT legRead leg Proper unit_square)

variable {b : ℕ} {W : Truth} {G : Given} {k u D m : ℕ}

/-- What the parent keeps, for the dates of a period; `m` bounds the numbers of points. -/
structure Fits (W : Truth) (G : Given) (u D m : ℕ) : Prop where
  place : G.I.Ok W
  seed : G.sd = W.seed
  srcs : Srcs G.I G.src
  some : G.src ≠ []
  dates : u ≤ D
  few : (ptsOf W G.I u).length ≤ m ∧ (ptsOf W G.I D).length ≤ m

theorem Fits.long (h : Fits W G u D m) (hW : W.Ok b) : G.I.b - G.I.a ≤ ((12 * W.n : ℕ) : ℤ) ∧ G.I.e - G.I.d ≤ ((12 * W.n : ℕ) : ℤ) := by
  have h1 := h.place.slab; have h2 := h.place.labels; have h3 := hW.pos.2
  constructor <;> push_cast <;> omega

theorem Fits.pos (h : Fits W G u D m) : 0 < G.src.length := List.length_pos_iff.2 h.some

theorem Fits.rows (h : Fits W G u D m) (hW : W.Ok b) : G.i₀ + (G.src.length : ℤ) - 1 - G.i₀ ≤ ((12 * W.n + 1 : ℕ) : ℤ) := by
  have h1 := LegRects.src_few h.srcs.fit h.place.labels.2.1
  have h2 := h.place.labels; push_cast; omega

/-- The rectangles of the difference. -/
theorem gap_spec : ∀ {W : Truth}, W.Ok b → Fits W G u D m → (gapOf W G u D).length ≤ 4 * m ∧ (∀ x ∈ gapOf W G u D, x.1.r₁ ≤ x.1.r₂ ∧ x.1.c₁ ≤ x.1.c₂) ∧
    ∀ i z, (legShape G.I G.src G.i₀).Feas i z → rectSum (gapOf W G u D) i z = legsAt W G.I G.src G.i₀ D i z - legsAt W G.I G.src G.i₀ u i z := by
  intro W hW h
  obtain ⟨β, hβ⟩ := LegRects.lem_static_index_b
  have one := fun t => hβ (12 * W.n) (ptsOf W G.I t) G.src G.I.a G.I.b G.I.d G.I.e G.i₀ (pts_fit hW G.I t) h.srcs.fit h.place.slab.2.1 h.place.labels.2.1 (h.long hW).1 (h.long hW).2
  obtain ⟨-, -, a1, a2, a3⟩ := one u
  obtain ⟨-, -, b1, b2, b3⟩ := one D
  have f1 := h.few.1; have f2 := h.few.2
  unfold gapOf
  change (legsOf W G u).2.length ≤ _ at a1
  change (legsOf W G D).2.length ≤ _ at b1
  refine ⟨?_, fun x hx => ?_, fun i z f => ?_⟩
  · rw [List.length_append, List.length_map]; omega
  · rcases List.mem_append.1 hx with hx | hx
    · have := b2 x hx; exact ⟨this.1.2.1, this.2.1.2.1⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      have := a2 y hy; exact ⟨this.1.2.1, this.2.1.2.1⟩
  · have f' := feas_full.1 f
    rw [rectSum_append, rectSum_neg, steep_gap]
    have e1 := a3 i z f'.1.1 f'.1.2 f'.2.2
    have e2 := b3 i z f'.1.1 f'.1.2 f'.2.2
    change rectSum (legsOf W G u).2 i z = _ at e1
    change rectSum (legsOf W G D).2 i z = _ at e2
    rw [e1, e2]; ring

/-- An extended leg is read directly. -/
theorem read_good : ∃ a, ∀ {W : Truth} {G : Given} {u D m t : ℕ} (s : BSt), W.Ok b → Fits W G u D m → s.G = G → s.src = G.src.toArray → s.p = G.src.length →
    Entry.Reads (s.steepRead (legsOf W G t).1) (legShape G.I G.src G.i₀) (legsAt W G.I G.src G.i₀ t) (L (12 * W.n) ^ a) := by
  obtain ⟨β, hβ⟩ := LegRects.lem_static_index_b
  refine ⟨β + 1, fun {W G u D m t} s hW h e1 e2 e3 i z f => ?_⟩
  obtain ⟨-, rd, -⟩ := hβ (12 * W.n) (ptsOf W G.I t) G.src G.I.a G.I.b G.I.d G.I.e G.i₀ (pts_fit hW G.I t) h.srcs.fit h.place.slab.2.1 h.place.labels.2.1 (h.long hW).1 (h.long hW).2
  have f' := feas_full.1 f
  have six := six_le (12 * W.n)
  have p1 : 1 ≤ L (12 * W.n) ^ β := Nat.one_le_pow _ _ (by omega)
  have e : (s.src.getD (i - s.G.i₀).toNat (0, 0)) = source' G.src G.i₀ i := by rw [e1, e2]; unfold source'; simp
  have n : s.G.sd.n = W.n := by rw [e1, h.seed]; rfl
  have big : L (12 * W.n) ^ β + 1 ≤ L (12 * W.n) ^ (β + 1) := by rw [pow_succ]; nlinarith
  unfold BSt.steepRead legsAt legSecond
  rw [e, n]
  by_cases c : (source' G.src G.i₀ i).2 ≤ z
  · obtain ⟨r1, r2⟩ := rd i z f'.1.1 f'.1.2 c f'.2.2
    rw [← e3] at r1 r2
    simp only [val_bind, cost_bind, val_tick, cost_tick, if_pos c]
    rw [e1]
    exact ⟨r1, by unfold legsOf; omega⟩
  · simp only [val_bind, cost_bind, val_tick, cost_tick, if_neg c, val_pure, cost_pure]
    exact ⟨trivial, by omega⟩

end RangeLIS.Short.Bottom
