import RangeLIS.Short.ShortSizeCells
import RangeLIS.Short.BottomMain

/-!
# Short proof, sizes 8: the bottom unit

**Paper:** `lem:static-index` (b), `lem:signed`, with `sec:limits`.

**`bottom_in`**: in every life, if everything that was given is at most `C` and `C ≥ 12 n + 5`, all numbers of the state of `Bottom.bottom` are at most `20 C³`: the points and sources, the static scores (`Nums.snap`), the signed rectangles of present and saved legs, and the index of their difference.  Nothing of the state is left out but the names of the constructors.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Bottom

open RangeLIS.Steps
open RangeLIS.Curve hiding Place
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Short.LegRects (legRectsT scoresT srcsT srcsT_spec Proper)
open DynLIS.CubeBlock (snapOps Nums.pt Nums.snap)

variable {b : ℕ} {W : Truth} {r : Life}

/-- The four sides and the weight of a signed rectangle. -/
def rectIn (B : ℤ) (x : Rect) : Prop := (|x.1.r₁| ≤ B ∧ |x.1.r₂| ≤ B) ∧ (|x.1.c₁| ≤ B ∧ |x.1.c₂| ≤ B) ∧ |x.2| ≤ B

def legsIn (B : ℕ) (x : DynLIS.CubeBlock.K4.Snap × List Rect) : Prop := Nums.snap (B : ℤ) x.1 ∧ x.2.length ≤ B ∧ ∀ y ∈ x.2, rectIn B y

/-- **The state**, one conjunct for each field. -/
def bottomIn (B : ℕ) (s : BSt) : Prop :=
  givenIn B s.G ∧ (s.Z.length ≤ B ∧ ∀ c ∈ s.Z, pIn B c) ∧ (∀ c ∈ s.src, pIn B c) ∧ s.p ≤ B ∧ legsIn B s.cur ∧ legsIn B s.old ∧ ∀ I, s.idx = some I → Size.Sized (B : ℤ) (Size.indexN I)

theorem givenIn.mono {M M' : ℕ} (h : M ≤ M') {G : Given} (g : givenIn M G) : givenIn M' G := by
  have hz : (M : ℤ) ≤ M' := by exact_mod_cast h
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, ⟨⟨c1, c2⟩, ⟨c3, c4⟩, c5⟩, ⟨d1, d2⟩, ⟨e1, e2⟩, f, x, m⟩ := g
  exact ⟨⟨a1.trans h, a2.trans h, a3.trans h⟩, ⟨b1.trans h, b2.trans h, fun w hw => (b3 w hw).trans h⟩, ⟨⟨c1.trans hz, c2.trans hz⟩, ⟨c3.trans hz, c4.trans hz⟩, c5.trans h⟩,
    ⟨d1.trans h, fun c hc => ⟨(d2 c hc).1.trans hz, (d2 c hc).2.trans hz⟩⟩, ⟨e1.trans h, fun c hc => ⟨(e2 c hc).1.trans hz, (e2 c hc).2.trans hz⟩⟩, f.trans hz, x.trans h, m.trans hz⟩

/-- Points have different heights. -/
theorem pts_len {Z : List PaperText.Below.Pt} {a b d e : ℤ} (h : Pts Z a b d e) (hd : d ≤ e) : (Z.length : ℤ) ≤ e - d := by
  have c : (Z.map Prod.snd).toFinset ⊆ Finset.Ioc d e := fun x hx => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hx)
    exact Finset.mem_Ioc.2 (h.inside c hc).2
  have := Finset.card_le_card c
  rw [List.toFinset_card_of_nodup h.keys, List.length_map, Int.card_Ioc] at this
  omega

/-- **The static scores**: `C` bounds slab, heights, and the numbers of points and sources. -/
theorem scores_in {Z ps : List PaperText.Below.Pt} {a b c₀ c₁ : ℤ} {C : ℕ} (hZ : Pts Z a b c₀ c₁) (hp : LegRects.Sources ps a b c₀ c₁) (hC : 5 ≤ C) (hb : 0 ≤ a ∧ a ≤ b ∧ b ≤ C) (hc : 0 ≤ c₀ ∧ c₀ ≤ c₁ ∧ c₁ ≤ C)
    (h1 : Z.length ≤ C) (h2 : ps.length ≤ C) : Nums.snap ((20 * C ^ 3 : ℕ) : ℤ) (scoresT Z ps a b c₀ c₁).val := by
  obtain ⟨x, hx⟩ : ∃ x : ℤ, x = C := ⟨_, rfl⟩
  have x5 : 5 ≤ x := by omega
  have hl : (ps.length : ℤ) ≤ x := by omega
  have w0 : (0 : ℤ) ≤ (ps.length : ℤ) + 1 := by omega
  have pr : ∀ {u : ℤ}, 0 ≤ u → u ≤ x → 0 ≤ ((ps.length : ℤ) + 1) * u ∧ ((ps.length : ℤ) + 1) * u ≤ x ^ 2 + x := fun {u} h0 h => by
    refine ⟨mul_nonneg w0 h0, ?_⟩
    calc ((ps.length : ℤ) + 1) * u ≤ (x + 1) * x := mul_le_mul (by omega) h h0 (by omega)
      _ = _ := by ring
  have sq : 5 * x ≤ x ^ 2 := by rw [pow_two]; exact mul_le_mul_of_nonneg_right x5 (by omega)
  have cu : 5 * x ^ 2 ≤ x ^ 3 := by rw [pow_succ x 2, mul_comm]; exact mul_le_mul_of_nonneg_left x5 (by positivity)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = (((ps.length : ℤ) + 1) * (b - a) + ps.length + 2 * (c₁ - c₀) + 1).toNat := ⟨_, rfl⟩
  have p1 := pr (u := b - a) (by omega) (by omega)
  have Nx : (N : ℤ) ≤ 2 * x ^ 2 := by rw [hN]; omega
  obtain ⟨s1, s2, s3⟩ := srcsT_spec ((ps.length : ℤ) + 1) a c₀ ps ps.length
  have e : (scoresT Z ps a b c₀ c₁).val = (DynLIS.CubeBlock.K4.build N (srcsT ((ps.length : ℤ) + 1) a c₀ ps.length ps).val (Z.map fun c => (((ps.length : ℤ) + 1) * (c.1 - a), 2 * (c.2 - c₀)))).val := by
    unfold scoresT
    simp only [val_bind, val_lenL, val_mapL, hN]
    rfl
  have B2 : ((20 * C ^ 3 : ℕ) : ℤ) = 20 * x ^ 3 := by push_cast; rw [hx]
  rw [e, B2]
  refine DynLIS.CubeBlock.K4.build_nums (C := 2 * x ^ 2) Nx (fun p hp' => ?_) (by omega) ?_
  · rcases List.mem_append.1 hp' with h | h
    · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 h
      rw [s3 i] at hi
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 hi
      have il := (List.getElem?_eq_some_iff.1 hv).1
      have ins := hp.inside v (List.mem_of_getElem? hv)
      have q := pr (u := v.1 - a) (by omega) (by omega)
      constructor <;> (simp only; rw [abs_le]; omega)
    · obtain ⟨c, hc', rfl⟩ := List.mem_map.1 h
      have ins := hZ.inside c hc'
      have q := pr (u := c.1 - a) (by omega) (by omega)
      constructor <;> (simp only; rw [abs_le]; omega)
  · rw [s2, List.length_map]
    push_cast
    calc ((ps.length : ℤ) + 2 * Z.length) * (N + 2) ≤ (3 * x) * (3 * x ^ 2) := mul_le_mul (by omega) (by omega) (by positivity) (by omega)
      _ = 9 * x ^ 3 := by ring
      _ ≤ _ := by nlinarith [pow_pos (show (0 : ℤ) < x by omega) 3]

section
variable (hW : W.Ok b) (R : r.Right W) {C : ℕ} (hG : givenIn C r.G) (hC : 12 * W.n + 5 ≤ C)
include hW R hG hC

theorem points_in (D : ℕ) : (ptsOf W r.G.I D).length ≤ W.n ∧ ∀ c ∈ ptsOf W r.G.I D, pIn C c := by
  have P := pts_fit hW r.G.I D
  have h1 := R.place.slab; have h2 := R.place.labels; have h3 := hW.pos.2
  have := pts_len P h2.2.1
  refine ⟨by omega, fun c hc => ?_⟩
  have := P.inside c hc
  constructor <;> rw [abs_le] <;> omega

/-- **The legs at a date.** -/
theorem legs_in (D : ℕ) : legsIn (20 * C ^ 3) (legsOf W r.G D) ∧ (legsOf W r.G D).2.length ≤ 2 * W.n ∧ ∀ x ∈ (legsOf W r.G D).2, rectIn (2 * C : ℤ) x ∧ |x.2| ≤ 1 := by
  obtain ⟨p1, p2⟩ := points_in hW R hG hC D
  have P := pts_fit hW r.G.I D
  have h1 := R.place.slab; have h2 := R.place.labels; have h3 := hW.pos.2
  have S := Srcs.fit (I := r.G.I) (src := r.G.src) R.srcs
  obtain ⟨-, -, -, -, ⟨k1, -⟩, i₀, -, -⟩ := hG
  obtain ⟨β, hβ⟩ := LegRects.lem_static_index_b
  obtain ⟨-, -, a1, a2, -⟩ := hβ (12 * W.n) (ptsOf W r.G.I D) r.G.src r.G.I.a r.G.I.b r.G.I.d r.G.I.e r.G.i₀ P S h1.2.1 h2.2.1 (by push_cast; omega) (by push_cast; omega)
  have C5 : 5 ≤ C := by omega
  have C3 : 2 * C ≤ 20 * C ^ 3 := by have : C ≤ C ^ 3 := Nat.le_self_pow (by norm_num) C
                                     omega
  have rc : ∀ x ∈ (legsOf W r.G D).2, rectIn (2 * C : ℤ) x ∧ |x.2| ≤ 1 := fun x hx => by
    obtain ⟨⟨u1, u2, u3⟩, ⟨v1, v2, v3⟩, w⟩ := a2 x hx
    rw [abs_le] at i₀
    have w1 : |x.2| ≤ 1 := by rcases w with w | w <;> rw [w] <;> decide
    refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, by omega⟩, w1⟩ <;> rw [abs_le] <;> omega
  have len : (legsOf W r.G D).2.length ≤ 2 * W.n := a1.trans (by omega)
  refine ⟨⟨?_, by omega, fun x hx => ?_⟩, len, rc⟩
  · have := scores_in (C := C) P S C5 ⟨h1.1, h1.2.1, by omega⟩ ⟨h2.1, h2.2.1, by omega⟩ (by omega) k1
    exact this
  · have hz : (2 * C : ℤ) ≤ ((20 * C ^ 3 : ℕ) : ℤ) := by exact_mod_cast C3
    obtain ⟨⟨⟨q1, q2⟩, ⟨q3, q4⟩, q5⟩, -⟩ := rc x hx
    exact ⟨⟨q1.trans hz, q2.trans hz⟩, ⟨q3.trans hz, q4.trans hz⟩, q5.trans hz⟩

/-- The index of present minus saved. -/
theorem idx_in (u D : ℕ) : Size.Sized ((20 * C ^ 3 : ℕ) : ℤ) (Size.indexN (idxOf W r.G u D)) := by
  obtain ⟨-, a1, a2⟩ := legs_in hW R hG hC u
  obtain ⟨-, b1, b2⟩ := legs_in hW R hG hC D
  have len : (gapOf W r.G u D).length ≤ 4 * W.n := by unfold gapOf; rw [List.length_append, List.length_map]; omega
  have one : ∀ x ∈ gapOf W r.G u D, |x.2| ≤ 1 := fun x hx => by
    unfold gapOf at hx
    rcases List.mem_append.1 hx with h | h
    · exact (b2 x h).2
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
      rw [abs_neg]; exact (a2 y hy).2
  have wt := Size.weight_one _ one
  obtain ⟨-, -, ⟨⟨c1, c2⟩, ⟨c3, c4⟩, -⟩, -, ⟨k1, -⟩, i₀, -, -⟩ := hG
  have C5 : 5 ≤ C := by omega
  have s2 : 25 * C ≤ C ^ 3 := by
    calc 25 * C ≤ C ^ 2 * C := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left C5 2)
      _ = _ := by ring
  have hz : (25 * C : ℤ) ≤ ((C ^ 3 : ℕ) : ℤ) := by exact_mod_cast s2
  refine (Size.rects_in (H := (2 * C : ℤ)) ⟨⟨by omega, ?_⟩, by omega, by omega⟩ _).mono ?_
  · rw [abs_le] at i₀ ⊢; omega
  · push_cast at hz ⊢; omega

/-- **The bottom unit through its life.** -/
theorem bottom_in : ∀ k ≤ r.cs.length, ∀ s, r.splay bottom k = some s → bottomIn (20 * C ^ 3) s := by
  intro k hk s hs
  have hsrc : r.G.src ≠ [] := fun e => by rw [play_none e] at hs; cases hs
  have hs' : (some (stateAt W r.G (r.saved k) (r.date k)) : Option BSt) = some s := (play_state R hW hsrc k hk).symm.trans hs
  obtain rfl := Option.some.inj hs'
  have C3 : C ≤ 20 * C ^ 3 := (Nat.le_self_pow (by norm_num) C).trans (Nat.le_mul_of_pos_left _ (by norm_num))
  have hz : (C : ℤ) ≤ ((20 * C ^ 3 : ℕ) : ℤ) := by exact_mod_cast C3
  obtain ⟨p1, p2⟩ := points_in hW R hG hC (r.date k)
  obtain ⟨-, -, -, -, ⟨k1, k2⟩, -⟩ := id hG
  refine ⟨givenIn.mono C3 hG, ⟨by show (ptsOf W r.G.I (r.date k)).length ≤ _; omega, fun c hc => ⟨(p2 c hc).1.trans hz, (p2 c hc).2.trans hz⟩⟩, fun c hc => ?_, k1.trans C3, (legs_in hW R hG hC _).1, (legs_in hW R hG hC _).1, fun I hI => ?_⟩
  · have := k2 c (by simpa [stateAt] using hc)
    exact ⟨this.1.trans hz, this.2.trans hz⟩
  · simp only [stateAt] at hI
    split_ifs at hI
    cases hI
    exact idx_in hW R hG hC _ _
end

end RangeLIS.Short.Bottom
