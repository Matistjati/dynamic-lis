import RangeLIS.Curve.KPickStand

/-!
# D4, one high cell: `HighTerm.stand` from the state of the cell

**Paper:** `lem:high-step`.

**`standOk : LegsOk B → ReadsOk B → StandOk B`.**
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Ind.Tall

open RangeLIS.PaperText.Below (bits)
open RangeLIS.Curve.Little (Lay)
open DynLIS.CubeOuter (lg)
open Comp

/-- **The number `bits n - 6`** of halvings is enough for `0 … n` and at most `lg n`. -/
theorem halvings (n : ℕ) : (∀ r : ℤ, r ≤ n → r < 2 ^ (bits n - 6)) ∧ bits n - 6 ≤ lg n + 1 := by
  have a : 64 * (n + 2) ≤ 2 ^ bits n := Nat.le_pow_clog (by norm_num) _
  have b : 6 ≤ bits n := by have := Logs.seven_le_bits n; omega
  have c : 2 ^ bits n = 64 * 2 ^ (bits n - 6) := by
    rw [show (64 : ℕ) = 2 ^ 6 by norm_num, ← pow_add]; congr 1; omega
  refine ⟨fun r hr => ?_, ?_⟩
  · have : n < 2 ^ (bits n - 6) := by omega
    exact lt_of_le_of_lt hr (by exact_mod_cast this)
  · have u : n + 2 < 2 ^ lg n := Nat.lt_pow_succ_log_self (by norm_num) _
    have v : bits n ≤ lg n + 6 := Nat.clog_le_of_le_pow (by rw [pow_add]; unfold RangeLIS.PaperText.Below.NN; omega)
    omega

/-- **`HighTerm.stand`**, from the two hypotheses on the legs. -/
theorem standOk (B : ℕ) (hL : LegsOk B) (hR : ReadsOk B) : StandOk B := by
  obtain ⟨e₁, f₁⟩ := hL
  obtain ⟨e₂, f₂⟩ := hR
  obtain ⟨e₃, f₃⟩ := deepOk B
  obtain ⟨b₄, g₄⟩ : Mild fun n _ => 2 * Little.Log.price.1.unit n 0 := (Mild.const 2).mul (Mild.unit _ (Mild.const 0))
  refine ⟨max e₁ (max e₂ e₃), fun e he => ?_⟩
  obtain ⟨b₁, g₁⟩ := f₁ e (by omega)
  obtain ⟨b₂, g₂⟩ := f₂ e (by omega)
  obtain ⟨b₃, g₃⟩ := f₃ e (by omega)
  refine ⟨max 7 (max b₁ (max b₂ (max b₃ b₄))), fun p st k κ₀ K K₁ K' A Z W I q now E c G C hC => ?_⟩
  have legs := g₁ p st k κ₀ K K₁ K' A Z W I q now (E.less (by omega))
  have reads := g₂ p st k κ₀ K K₁ K' A Z W I q now (E.less (by omega))
  have deep := g₃ p st k κ₀ K K₁ K' A Z W I q now (E.less (by omega)) c G C
  have tree := (E.less (b' := b₄) (by omega)).pays (f := fun n => 2 * Little.Log.price.1.unit n 0) (g₄ W.n 1 le_rfl |> fun h => by rwa [mul_one])
  have hW := E.truth.1
  have hs := E.site
  have hV := env_bins E (Nat.le_max_left 7 _)
  obtain ⟨⟨b1, b2, b3⟩, b4, b5⟩ := hs.box
  have lab := hs.place.labels
  have n1 : q.fx.sd.n = W.n := by rw [hs.fix]; rfl
  have fx : c.fx = q.fx := G.same.1
  -- a layer of the cell in the words of T2
  have mem : ∀ l ∈ (kit A).stand c, ∃ (γ : ℕ) (L : Layer A), c.lays[γ]? = some L ∧ l = L.stand q.fx γ := fun l hl => by
    obtain ⟨i, hi, e⟩ := List.mem_mapIdx.1 hl
    exact ⟨i, c.lays[i], List.getElem?_eq_getElem hi, by rw [← e, fx]⟩
  have len : ((kit A).stand c).length = c.lays.length := List.length_mapIdx
  have lenQ : c.lays.length = W.Q := by rw [← (picks_spec hW hs hV).1, ← G.lays, List.length_map]
  have good : ∀ {γ : ℕ} {L : Layer A}, c.lays[γ]? = some L → L.Good Z W p k κ₀ B (small W e) I q (tms W I q) now := fun h => G.each _ (List.mem_of_getElem? h)
  intro Y
  refine ⟨q.per, ?_⟩
  refine ⟨⟨?_, b1, b3, by omega, by omega⟩, fun l hl => ?_, fun l hl => ?_, fun l hl i hi => ?_, fun l hl s r a d => ?_, fun l hl s => ?_, fun l hl s i hi => ?_, fun l hl s x j r a d hx hr hr' => ?_,
    ⟨?_, fun l hl s x r a d _ _ _ _ => ?_⟩, ?_, fun s x j a d hx => ?_, fun u t a d _ => cell_masks hW hs d⟩
  · rw [len, lenQ]
    exact (Nat.zero_le _).trans_lt (site_dense hW hs hV le_rfl hs.dates.2.1 (x := q.dom.r₁) (j := q.dom.c₂) ⟨⟨le_rfl, b1⟩, b3, le_rfl⟩)
  · obtain ⟨γ, L, h, rfl⟩ := mem l hl
    have s := (good h).lay.sizes
    obtain ⟨d1, d2⟩ := halvings W.n
    have n2 : (L.stand q.fx γ).d = bits W.n - 6 := by rw [hs.fix]; rfl
    rw [n2]
    exact ⟨⟨s.1.1, s.1.2.1, d1 _ s.1.2.1⟩, d1 _ (by omega), d1 _ (by omega), d2⟩
  · obtain ⟨γ, L, h, rfl⟩ := mem l hl
    obtain ⟨d1, -, d3⟩ := deep γ L h
    have g := good h
    have t0 := (lay_log g false).2.1
    have le0 : tms W I q 0 ≤ now := t0 ▸ hs.dates.2.1
    have mono : StrictMono (Y.at_ C (L.stand q.fx γ)) := adopt_mono g q.fx γ
    refine ⟨((d3 0).2 le0).trans t0, ?_, ?_⟩
    · exact (legs L g false).redate mono d3 le0 fun s a d => (d1 s (t0 ▸ a) d).1
    · exact (legs L g true).redate mono d3 le0 fun s a d => (d1 s (t0 ▸ a) d).2
  · obtain ⟨γ, L, h, rfl⟩ := mem l hl
    obtain ⟨d1, -, d3⟩ := deep γ L h
    have g := good h
    have t0 := (lay_log g false).2.1
    have le := (d3 i).1.1 hi
    have lo : q.D ≤ tms W I q i := by
      obtain ⟨ver, l⟩ := (lay_log g false).1
      rw [← t0]; exact l.mono.monotone (Nat.zero_le i)
    have R := reads L g i le
    rw [(d3 i).2 le, (d1 _ lo le).1, (d1 _ lo le).2]
    have ab : q.fx.I.a = I.a ∧ q.fx.I.b = I.b := by rw [hs.fix]; exact ⟨rfl, rfl⟩
    have R1 := R.first; have R2 := R.last
    rw [ab.1] at R1; rw [ab.2] at R2
    exact ⟨R1, R2⟩
  · obtain ⟨γ, L, h, rfl⟩ := mem l hl
    rw [(deep γ L h).2.1]
    exact (good h).lay.first s r a d
  · obtain ⟨γ, L, h, rfl⟩ := mem l hl
    exact (good h).lay.bounds s
  · obtain ⟨γ, L, h, rfl⟩ := mem l hl
    have g := good h
    have d3 := (deep γ L h).2.2
    have le := (d3 i).1.1 hi
    have hd : ∀ i, tms W I q i ≤ now → i ≤ L.trees.size := fun i hi => by rw [← g.trees.size.1]; exact ((lay_log g false).2.2.2 i).1 hi
    intro v
    have ev : v = tms W I q i := (d3 i).2 le
    rw [ev]
    intro E' hE'
    obtain ⟨x1, x2⟩ := g.trees.standing hd γ i s le E' hE'
    rw [n1] at x2
    exact ⟨x1, x2.trans tree⟩
  · obtain ⟨γ, L, h, rfl⟩ := mem l hl
    obtain ⟨d1, d2, -⟩ := deep γ L h
    rw [(d1 s a d).1, (d1 s a d).2, d2]
    exact lay_offer hW hs (good h).lay hx ⟨hr, hr'⟩
  · show (1 : ℤ) ≤ 8 * W.n + 8; omega
  · obtain ⟨γ, L, h, rfl⟩ := mem l hl
    rw [((deep γ L h).1 s a d).1]
    obtain ⟨r1, r2, -⟩ := row_spec hW I q s
    refine leg_slope r1 r2 (by rw [slope_eq hs]; omega) ?_ x r
    show slope q.fx ≤ 8 * W.n + 8
    rw [slope_eq hs]; omega
  · exact le_trans (by norm_num) (Nat.pow_le_pow_left (Logs.seven_le_bits W.n) 3)
  · have C := cell_cover hW hs hV G.lays (fun L hL => (G.each L hL).lay) a d hx
    refine (Nat.mul_le_mul_left _ (Little.card_move ((kit A).stand c) c.lays len (fun l => ∃ r, (l.p₀ ≤ r ∧ r ≤ l.p₁) ∧ (x ≤ Y.ht _ l r ∧ Y.ht _ l r ≤ j) ∧ Y.A _ l s x r + Y.C _ l s r j = I.score W s x j)
      (fun L => ∃ r, (0 ≤ r ∧ r ≤ L.lay.last) ∧ (x ≤ L.lay.ht r ∧ L.lay.ht r ≤ j) ∧ L.true_ W I q false s x r + L.true_ W I q true s r j = I.score W s x j) fun i hi hi' h => ?_)).trans (C.trans len.ge)
    have el : ((kit A).stand c)[i] = c.lays[i].stand q.fx i := by rw [← fx]; exact List.getElem_mapIdx ..
    obtain ⟨d1, d2, -⟩ := deep i c.lays[i] (List.getElem?_eq_getElem hi')
    have d2' : ∀ x : ℤ, Y.ht _ (c.lays[i].stand q.fx i) x = c.lays[i].lay.ht x := d2
    rw [el, (d1 s a d).1, (d1 s a d).2]
    simp only [d2']
    exact h

end RangeLIS.Curve.Ind.Tall
