import RangeLIS.PaperText.CBlock
import RangeLIS.PaperText.CSampling

/-! # §"Finding the interval of change": "By (F1) there are `O(S)` bands", and the number of columns to test

(F1) is about a data structure and belongs to another section. The number of the bands follows directly. -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText

variable {Q : ℕ} {C : View Q} {c : ℕ × ℕ}

/-- `gain_dir` for transfers: if the start `x` does not gain at `z`, then no `x' ≤ x` gains at a `z' ≤ z`, or no `x' ≥ x` gains at a `z' ≥ z`. -/
theorem IsPair.dir (h : IsPair C c) {x z : ℕ} (hx : x < c.2) (hcz : c.2 ≤ z) (hz : z ≤ C.Y) (e : ¬ T C.M C.P x z < T C.M (insert c C.P) x z) :
    (∀ x' z', x' ≤ x → z' ≤ z → ¬ T C.M C.P x' z' < T C.M (insert c C.P) x' z') ∨
    ∀ x' z', x ≤ x' → x' ≤ C.Y → z ≤ z' → z' ≤ C.Y → ¬ T C.M C.P x' z' < T C.M (insert c C.P) x' z' := by
  have hcp := h.uP.pos c (mem_insert_self _ _); have hck := h.uP.key c (mem_insert_self _ _)
  have e : T C.M (insert c C.P) x z = T C.M C.P x z := le_antisymm (not_lt.1 e) (T_insert x z).1
  rcases gain_dir h.new h.uP (u := (0, x)) (v := (C.M, z)) ⟨Nat.zero_le _, hx.le.trans hck.2⟩ ⟨le_rfl, hz⟩ ⟨hcp.1, hx⟩ ⟨hcp.2, hcz⟩ e with d | d
  · left; intro x' z' h1 h2 h3
    have := d (0, x') (C.M, z') ⟨Nat.zero_le _, h1.trans (hx.le.trans hck.2)⟩ ⟨le_rfl, h2.trans hz⟩ le_rfl h1 le_rfl h2
    unfold T at h3; omega
  · right; intro x' z' h1 h1' h2 h2' h3
    have := d (0, x') (C.M, z') ⟨Nat.zero_le _, h1'⟩ ⟨le_rfl, h2'⟩ le_rfl h1 le_rfl h2
    unfold T at h3; omega

/-- The least and the greatest start in `[α,k*)` that gain do not increase with the column (`lem:one-point`). -/
theorem IsPair.ends_anti (h : IsPair C c) {α z z' a b a' b' : ℕ} (hcz : c.2 ≤ z) (hzz : z ≤ z') (hz : z' ≤ C.Y)
    (ha : IsLeast (gain C.M (insert c C.P) C.P α c.2 z : Set ℕ) a) (hb : IsGreatest (gain C.M (insert c C.P) C.P α c.2 z : Set ℕ) b)
    (ha' : IsLeast (gain C.M (insert c C.P) C.P α c.2 z' : Set ℕ) a') (hb' : IsGreatest (gain C.M (insert c C.P) C.P α c.2 z' : Set ℕ) b') :
    a' ≤ a ∧ b' ≤ b := by
  have hck := h.uP.key c (mem_insert_self _ _)
  have A := mem_gain.1 ha.1; have B := mem_gain.1 hb.1; have A' := mem_gain.1 ha'.1; have B' := mem_gain.1 hb'.1
  constructor
  · by_contra h1; push Not at h1
    have h2 : ¬ T C.M C.P a z' < T C.M (insert c C.P) a z' := fun h3 => by
      have := ha'.2 (mem_gain.2 ⟨A.1, A.2.1, h3⟩); omega
    rcases h.dir A.2.1 (hcz.trans hzz) hz h2 with d | d
    · exact d a z le_rfl hzz A.2.2
    · exact d a' z' h1.le (by omega) le_rfl hz A'.2.2
  · by_contra h1; push Not at h1
    have h2 : ¬ T C.M C.P b' z < T C.M (insert c C.P) b' z := fun h3 => by
      have := hb.2 (mem_gain.2 ⟨B'.1, B'.2.1, h3⟩); omega
    rcases h.dir B'.2.1 hcz (hzz.trans hz) h2 with d | d
    · exact d b z h1.le le_rfl B.2.2
    · exact d b' z' le_rfl (by omega) hzz hz B'.2.2

open Classical in
/-- The first columns of the bands of a window. -/
noncomputable def bandStarts (C : View Q) (c : ℕ × ℕ) (W : ℕ × ℕ) : Finset ℕ :=
  (Icc c.2 W.2).filter fun s0 => ∃ s1, IsBand C.M (insert c C.P) C.P W c.2 s0 s1

/-- **The number of bands** of a window `(α,β]` that contains `k*` is at most `T↑(α,β) + T↓(α,β) + 1`. When a band begins, `T↑(r₀,z)` or `T↓(r₁,z)` has
grown since the band before it began, and both never decrease. -/
theorem card_bands (h : IsPair C c) {W : ℕ × ℕ} (hk : W.1 < c.2) (hk' : c.2 ≤ W.2) (hWY : W.2 ≤ C.Y) :
    (#(bandStarts C c W) : ℤ) ≤ T C.M (insert c C.P) W.1 W.2 + T C.M C.P W.1 W.2 + 1 := by
  classical
  let G := fun z => gain C.M (insert c C.P) C.P W.1 c.2 z
  let r0 := fun z => sInf (G z : Set ℕ)
  let r1 := fun z => (G z).sup id
  have hl : ∀ z, (G z).Nonempty → IsLeast (G z : Set ℕ) (r0 z) := fun z hn => ⟨Nat.sInf_mem (s := (G z : Set ℕ)) hn, fun x hx => Nat.sInf_le hx⟩
  have hg : ∀ z, (G z).Nonempty → IsGreatest (G z : Set ℕ) (r1 z) := fun z hn => by
    refine ⟨?_, fun x hx => Finset.le_sup (f := id) hx⟩
    obtain ⟨x, hx, e⟩ := Finset.exists_mem_eq_sup (G z) hn id
    change (G z).sup id ∈ (G z : Set ℕ); rw [e]; exact hx
  let Φ := fun z => T C.M (insert c C.P) (r0 z) z + T C.M C.P (r1 z) z
  have mem : ∀ z ∈ bandStarts C c W, c.2 ≤ z ∧ z ≤ W.2 ∧ (G z).Nonempty ∧ (c.2 < z → G (z-1) ≠ G z) := fun z hz => by
    obtain ⟨h1, s1, hb⟩ := mem_filter.1 hz
    have h1 := mem_Icc.1 h1
    exact ⟨h1.1, h1.2, hb.ne, fun h2 => hb.left.resolve_left (by omega)⟩
  -- both parts of `Φ` never decrease, and one of them grows when a band begins
  have mono : ∀ z ∈ bandStarts C c W, ∀ z' ∈ bandStarts C c W, z < z' → Φ z < Φ z' := by
    intro z hz z' hz' hlt
    obtain ⟨a1, a2, a3, -⟩ := mem z hz; obtain ⟨b1, b2, b3, b4⟩ := mem z' hz'
    have b4 := b4 (by omega)
    have e := h.ends_anti a1 hlt.le (b2.trans hWY) (hl z a3) (hg z a3) (hl z' b3) (hg z' b3)
    have lz := mem_gain.1 (hl z a3).1; have gz := mem_gain.1 (hg z a3).1
    have lz' := mem_gain.1 (hl z' b3).1; have gz' := mem_gain.1 (hg z' b3).1
    have m1 : T C.M (insert c C.P) (r0 z) z ≤ T C.M (insert c C.P) (r0 z') (z'-1) := T_mono e.1 (by omega) (by omega)
    have m2 : T C.M C.P (r1 z) z ≤ T C.M C.P (r1 z') (z'-1) := T_mono e.2 (by omega) (by omega)
    have m1' : T C.M (insert c C.P) (r0 z') (z'-1) ≤ T C.M (insert c C.P) (r0 z') z' := T_mono le_rfl (by omega) (by omega)
    have m2' : T C.M C.P (r1 z') (z'-1) ≤ T C.M C.P (r1 z') z' := T_mono le_rfl (by omega) (by omega)
    have i1 := T_insert (M := C.M) (P := C.P) (c := c) (r0 z') (z'-1)
    by_cases h0 : r0 z' ∈ G (z'-1)
    · -- `r₀` stays, so `r₁` moves
      have n1 : (G (z'-1)).Nonempty := ⟨_, h0⟩
      have e' := h.ends_anti (show c.2 ≤ z'-1 by omega) (Nat.sub_le _ _) (b2.trans hWY) (hl _ n1) (hg _ n1) (hl z' b3) (hg z' b3)
      have e'' := h.ends_anti a1 (show z ≤ z'-1 by omega) (by omega) (hl z a3) (hg z a3) (hl _ n1) (hg _ n1)
      have p1 : r1 z' ≠ r1 (z'-1) := fun h1 => b4 (by
        ext x; constructor
        · intro hx
          exact h.gain_interval (b2.trans hWY) (hl z' b3).1 (hg z' b3).1 (e'.1.trans ((hl _ n1).2 hx)) (by rw [h1]; exact (hg _ n1).2 hx)
        · intro hx
          exact h.gain_interval (by omega) h0 (hg _ n1).1 ((hl z' b3).2 hx) (by rw [← h1]; exact (hg z' b3).2 hx))
      have g1 := mem_gain.1 (hg _ n1).1
      have g2 : ¬ T C.M C.P (r1 (z'-1)) z' < T C.M (insert c C.P) (r1 (z'-1)) z' := fun h3 => by
        have := (hg z' b3).2 (mem_gain.2 ⟨g1.1, g1.2.1, h3⟩); omega
      have m3 : T C.M (insert c C.P) (r1 (z'-1)) (z'-1) ≤ T C.M (insert c C.P) (r1 (z'-1)) z' := T_mono le_rfl (by omega) (by omega)
      have m4 : T C.M C.P (r1 (z'-1)) z' ≤ T C.M C.P (r1 z') z' := T_mono e'.2 (by omega) le_rfl
      have m5 : T C.M C.P (r1 z) z ≤ T C.M C.P (r1 (z'-1)) (z'-1) := T_mono e''.2 (by omega) (by omega)
      have g3 := g1.2.2
      change _ + _ < _ + _; omega
    · -- the least gaining start is new
      have g2 : ¬ T C.M C.P (r0 z') (z'-1) < T C.M (insert c C.P) (r0 z') (z'-1) := fun h3 => h0 (mem_gain.2 ⟨lz'.1, lz'.2.1, h3⟩)
      have m3 : T C.M C.P (r0 z') (z'-1) ≤ T C.M C.P (r0 z') z' := T_mono le_rfl (by omega) (by omega)
      have g3 := lz'.2.2
      change _ + _ < _ + _; omega
  have rng : ∀ z ∈ bandStarts C c W, 0 ≤ Φ z ∧ Φ z ≤ T C.M (insert c C.P) W.1 W.2 + T C.M C.P W.1 W.2 := fun z hz => by
    obtain ⟨a1, a2, a3, -⟩ := mem z hz
    have lz := mem_gain.1 (hl z a3).1; have gz := mem_gain.1 (hg z a3).1
    exact ⟨add_nonneg (T_nonneg (by omega)) (T_nonneg (by omega)), add_le_add (T_mono lz.1 (by omega) a2) (T_mono gz.1 (by omega) a2)⟩
  have hc := card_le_card_of_injOn (s := bandStarts C c W) (t := Icc 0 (T C.M (insert c C.P) W.1 W.2 + T C.M C.P W.1 W.2)) Φ
    (fun z hz => mem_coe.2 (mem_Icc.2 (rng z hz))) fun z hz z' hz' e => by
      rcases lt_trichotomy z z' with h1 | h1 | h1
      · have := mono z hz z' hz' h1; omega
      · exact h1
      · have := mono z' hz' z hz h1; omega
  have hW : W.1 ≤ W.2 := by omega
  have n1 := T_nonneg (M := C.M) (P := insert c C.P) hW; have n2 := T_nonneg (M := C.M) (P := C.P) hW
  rw [Int.card_Icc] at hc; omega

/-- **"By (F1) there are `O(S)` bands"**: at most `1602 S + 1` in each short window that contains `k*`, if both states differ from the build by at most `S` points. -/
theorem card_bands_short (h : IsPair C c) {W : ℕ × ℕ} (hW : W ∈ windows C.M C.Y C.P0 C.S) (hk : W.1 < c.2) (hk' : c.2 ≤ W.2)
    (h1 : #(C.P \ C.P0) ≤ C.S) (h2 : #(insert c C.P \ C.P0) ≤ C.S) : #(bandStarts C c W) ≤ 1602 * C.S + 1 := by
  classical
  have hle : W.1 ≤ W.2 := by omega
  have h0 : T C.M C.P0 W.1 W.2 ≤ 800 * C.S := by
    have h3 := (lem_windows h.dn.hS h.dn.hY h.dn.P0 (D := C.S) ⟨0, by simp, h.dn.hSM⟩).1 W hW
    rw [T_eq_len hle]
    have h4 : len (box C.P0 (0, W.1) (C.M, W.2)) ≤ len (inWin C.P0 W) := len_mono fun p hp => by
      have := mem_box.1 hp; exact mem_filter.2 ⟨this.1, this.2.1.2, this.2.2.2⟩
    exact_mod_cast h4.trans h3
  have b1 := T_diff (M := C.M) h1 hle; have b2 := T_diff (M := C.M) h2 hle
  have := card_bands h hk hk' (windows_basic h.dn.P0 h.dn.hS h.dn.hY hW).2.1
  omega

/-- **"A set of `Õ(S+M/S)` columns that contains an element of `J` unless `J` is empty"**: the bands of all short windows with `k*` (one test for each) and the
rounds of the walk (at most three tests for each). -/
theorem local_count (h : IsPair C c) (h1 : #(C.P \ C.P0) ≤ C.S) (h2 : #(insert c C.P \ C.P0) ≤ C.S) (n : ℕ) :
    ∑ W ∈ (windows C.M C.Y C.P0 C.S).filter (fun W => W.1 < c.2 ∧ c.2 ≤ W.2), #(bandStarts C c W) ≤ 2 * (1602 * C.S + 1) ∧
    (walkLen (C.add c) C c.2 n c.2 : ℝ) ≤ 4 * C.M * Q / C.S + C.M / (400 * C.S) + 2 := by
  constructor
  · refine (sum_le_card_nsmul _ _ (1602 * C.S + 1) fun W hW => ?_).trans ?_
    · obtain ⟨a, b, d⟩ := mem_filter.1 hW; exact card_bands_short h a b d h1 h2
    · rw [smul_eq_mul]
      exact Nat.mul_le_mul_right _ ((lem_windows h.dn.hS h.dn.hY h.dn.P0 (D := C.S) ⟨0, by simp, h.dn.hSM⟩).2.1.2.1 c.2)
  · exact (Nat.cast_le.2 ((lem_walk h).2 n)).trans (cap_le h.dn)

/-- The last two point sets of a good sequence differ from the build by at most `S` points, as `local_count` asks. -/
theorem GoodHist.near {S M Y : ℕ} {χ : Fin Q → ℕ} {P' P : Finset (ℕ × ℕ)} {r : Hist} (h : GoodHist S M Y χ (P' :: P :: r)) :
    #(P' \ Hist.base (P' :: P :: r)) ≤ S ∧ #(P \ Hist.base (P' :: P :: r)) ≤ S := by
  have a := (card_sdiff_of_chain _ P' rfl h.ev).1
  have b := (card_sdiff_of_chain (P :: r) P rfl (List.isChain_cons_cons.1 h.ev).2).1
  have e : Hist.base (P' :: P :: r) = Hist.base (P :: r) := rfl
  have l := h.age; simp only [List.length_cons] at a b l
  exact ⟨by omega, by rw [e]; omega⟩

end RangeLIS.PaperText.Cube
