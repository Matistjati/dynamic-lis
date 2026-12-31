import RangeLIS.PaperText.CLocal

/-! # §"Finding the interval of change": equation (peak), and the columns where a pivot is best -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText

/-- **Equation (peak)**: for a vertex `p` that is on no axis let `d(y) = f̂(y) - ch(p,(M,y))`. Then `d(z) ≤ max(d(q), d(q'))` for `p₂ ≤ q ≤ z ≤ q'`. The proof is
that of the text: "take any staircase `Γ` through `p`", and compare a best vertex `u` of `Γ` with `p`. It holds in every state and for every profile. -/
theorem peak {M Y : ℕ} {P : Finset (ℕ × ℕ)} (hP : IsPts M Y P) {f : ℕ → ℕ} {p : ℕ × ℕ} (hp1 : 1 ≤ p.1) (hp1' : p.1 ≤ M) (hp2 : 1 ≤ p.2)
    (hp2' : p.2 ≤ Y) {q z q' : ℕ} (hq : p.2 ≤ q) (hqz : q ≤ z) (hzq : z ≤ q') (hq' : q' ≤ Y) :
    fo M P f z - ch P p (M, z) ≤ max (fo M P f q - ch P p (M, q)) (fo M P f q' - ch P p (M, q')) := by
  have hpv : IsVtx M Y p := ⟨hp1', hp2'⟩
  obtain ⟨Γ, hΓ, e1, -, hA⟩ := exists_lowest hpv hpv le_rfl le_rfl
  obtain ⟨x, hx, hxf⟩ := exists_fo (M := M) (P := P) (f := f) z
  have hv : IsVtx M Y (M, z) := ⟨le_rfl, hzq.trans hq'⟩
  have hpz : p ≤ (M, z) := ⟨hp1', hq.trans hqz⟩
  have hvp : ¬ Under M Γ (M, z) ∨ OnStair M Y Γ (M, z) := by
    by_cases h : Under M Γ (M, z)
    · right
      rcases (hA _ hv).1 h with h | h | h | h
      · exact ⟨_, dg_le hpv, e1.trans (le_antisymm hpz h)⟩
      · exact ⟨_, dg_le hpv, e1.trans (le_antisymm hpz h)⟩
      · dsimp at h; omega
      · dsimp at h; omega
    · exact Or.inl h
  obtain ⟨⟨u, ⟨s, hs, rfl⟩, hu1, hu2, hu3⟩, -⟩ := lem_cut_split hP hΓ (u := (0, x)) ⟨Nat.zero_le _, by dsimp; omega⟩ hv ⟨Nat.zero_le _, hx⟩
    ((hA _ ⟨Nat.zero_le _, by dsimp; omega⟩).2 (Or.inr (Or.inr (Or.inl rfl)))) hvp
  have huv := hΓ.vtx hs
  have hux := hu1.2; have huz := hu2.2; dsimp at hux huz
  change T M P x z = _ at hu3
  rcases le_total s (dg M p) with h5 | h5
  · -- `u = p`, or `u` comes before `p`: "we compare the columns `q ≤ z`"
    refine le_max_of_le_left ?_
    have h6 := hΓ.mono h5 (dg_le hpv)
    rw [e1] at h6
    have m := lem_cut_monge hP huv hpv (v := (M, q)) (v' := (M, z)) ⟨le_rfl, by dsimp; omega⟩ hv h6.1 h6.2 le_rfl hqz ⟨hp1', hq⟩ hu2
    have a1 := ch_add_le (P := P) hu1 m.1.1
    have a2 := le_fo (M := M) (P := P) (f := f) (show x ≤ q by omega)
    have a3 := m.2
    unfold T at a2; linarith
  · refine le_max_of_le_right ?_
    have h6 := hΓ.mono h5 hs
    rw [e1] at h6
    have m := lem_cut_monge hP hpv huv (v := (M, z)) (v' := (M, q')) hv ⟨le_rfl, hq'⟩ h6.1 h6.2 le_rfl hzq hu2 ⟨hp1', by dsimp; omega⟩
    have a1 := ch_add_le (P := P) hu1 m.1.2.2.2
    have a2 := le_fo (M := M) (P := P) (f := f) (show x ≤ q' by omega)
    have a3 := m.2
    unfold T at a2; linarith

variable {Q : ℕ} {C : View Q}

theorem snd_le_fo (hC : IsView C) {W p : ℕ × ℕ} {D x z : ℕ} (h : p ∈ layer C.P0 W D x) (hz : p.2 ≤ z) :
    sndVal C.M C.P C.K C.f W z p ≤ fo C.M C.P C.f z := by
  obtain ⟨y, hy⟩ := exists_bestIn (fstVal C.P C.f p) (legRows_nonempty hC h)
  have := snd_le hC h hz hy; exact this.1.trans this.2

/-- "So by `lem:winners` the columns `z ∈ [p₂,β]` at which `p` is a best pivot, that is, with `w + b↓(z) = f̂↓(z)`, form an interval." -/
theorem best_columns (hC : IsView C) {W p : ℕ × ℕ} {D x : ℕ} (h : p ∈ layer C.P0 W D x) {y1 y y2 : ℕ} (h0 : p.2 ≤ y1) (h1 : y1 ≤ y) (h2 : y ≤ y2)
    (h3 : y2 ≤ C.Y) (e1 : sndVal C.M C.P C.K C.f W y1 p = fo C.M C.P C.f y1) (e2 : sndVal C.M C.P C.K C.f W y2 p = fo C.M C.P C.f y2) :
    sndVal C.M C.P C.K C.f W y p = fo C.M C.P C.f y := by
  have a := hC.P0.pos p (layer_pts h).1; have b := hC.P0.key p (layer_pts h).1
  have m := peak hC.P (f := C.f) a.1 a.2 b.1 b.2 h0 h1 h2 h3
  have l := snd_le_fo hC h (h0.trans h1)
  unfold sndVal at *
  rcases le_max_iff.1 m with m | m <;> omega

/-- `q'` is the last column of `[q,β]` with `w + b↓(y) = f̂↓(y)`: "Hence `q'` can be found by binary search." -/
theorem walkEnd_spec (hC : IsView C) (hcov : Covered C.S C.M C.Y C.P0 C.χ C.P) {v : Piv Q} {q : ℕ}
    (hw : v.2.1.2 ≤ C.Y) (hq : q ≤ v.2.1.2) (hl : v.2.2.2 ∈ layer C.P0 v.2.1 v.1 (C.χ v.2.2.1)) (hp : v.2.2.2.2 ≤ q)
    (hb : sndVal C.M C.P C.K C.f v.2.1 q v.2.2.2 = fo C.M C.P C.f q) :
    q ≤ walkEnd C v q ∧ walkEnd C v q ≤ v.2.1.2 ∧
    (∀ y, q ≤ y → y ≤ walkEnd C v q → sndVal C.M C.P C.K C.f v.2.1 y v.2.2.2 = fo C.M C.P C.f y) ∧
    ∀ y, walkEnd C v q < y → y ≤ v.2.1.2 → sndVal C.M C.P C.K C.f v.2.1 y v.2.2.2 ≠ fo C.M C.P C.f y := by
  classical
  obtain ⟨a1, a2, a3, a4⟩ := bs_spec (fun y => ¬ sndVal C.M C.P C.K C.f v.2.1 y v.2.2.2 = (probe C y).val) (lgY C.Y) (q+1) (v.2.1.2 + 1) (by omega)
    (lgY_enough _ (by omega)) fun a b ha hab hbh h1 h2 => by
      rw [(probe_spec hC hcov (by omega)).1] at h1 h2
      exact h1 (best_columns hC hl hp (by omega) hab (by omega) hb h2)
  unfold walkEnd
  generalize hr : bs (fun y => ¬ sndVal C.M C.P C.K C.f v.2.1 y v.2.2.2 = (probe C y).val) (lgY C.Y) (q+1) (v.2.1.2 + 1) = r at *
  have h5 : ∀ y, r - 1 < y → y ≤ v.2.1.2 → sndVal C.M C.P C.K C.f v.2.1 y v.2.2.2 ≠ fo C.M C.P C.f y := fun y h1 h2 h3 => by
    have h4 := a4 (by omega)
    rw [(probe_spec hC hcov (by omega)).1] at h4
    exact h4 (best_columns hC hl hp (by omega) (by omega) (by omega) hb h3)
  refine ⟨by omega, by omega, fun y h1 h2 => ?_, h5⟩
  rcases h1.eq_or_lt with rfl | h3
  · exact hb
  · have := a3 y h3 (by omega)
    rw [(probe_spec hC hcov (by omega)).1] at this; exact not_not.1 this

/-- "A pivot `p` at `q`, and `q ≤ z ≤ q'`. We show that one of `q`, `q'`, `i` is in `J`." -/
theorem pivot_round {c : ℕ × ℕ} (h : IsPair C c) {v : Piv Q} {q z : ℕ} (hw : v.2.1.2 ≤ C.Y)
    (hl : v.2.2.2 ∈ layer C.P0 v.2.1 v.1 (C.χ v.2.2.1)) (hp : v.2.2.2.2 ≤ q) {q' : ℕ} (hq'β : q' ≤ v.2.1.2)
    (hb : ∀ y, q ≤ y → y ≤ q' → sndVal C.M C.P C.K C.f v.2.1 y v.2.2.2 = fo C.M C.P C.f y) (hqz : q ≤ z) (hzq : z ≤ q') (hJ : InJ C c z) :
    ∃ t ∈ ({q, q'} : Finset ℕ) ∪ walkI (C.add c) C v q q', InJ C c t := by
  classical
  obtain ⟨D, W, i, p⟩ := v
  dsimp only at *
  have a := h.dn.P0.pos p (layer_pts hl).1; have b := h.dn.P0.key p (layer_pts hl).1
  by_cases hi : ∃ y ∈ Icc q q', ch C.P p (C.M, y) < ch (insert c C.P) p (C.M, y)
  · -- "In particular `i ∈ J` if it exists."
    obtain ⟨y, hy, hmin⟩ := Finset.exists_min_image ((Icc q q').filter fun y => ch C.P p (C.M, y) < ch (insert c C.P) p (C.M, y)) id
      (by obtain ⟨y, h1, h2⟩ := hi; exact ⟨y, mem_filter.2 ⟨h1, h2⟩⟩)
    obtain ⟨hy1, hy2⟩ := mem_filter.1 hy
    have hy3 := mem_Icc.1 hy1
    refine ⟨y, mem_union_right _ (mem_filter.2 ⟨hy1, hy2, fun y' h1 h2 => hmin y' (mem_filter.2 ⟨h1, h2⟩)⟩), ?_⟩
    obtain ⟨x, hx⟩ := exists_bestIn (fstVal C.P C.f p) (legRows_nonempty h.dn hl)
    have hxp := (mem_legRows.1 hx.1).2.2.2
    have e := hb y hy3.1 hy3.2
    rw [sndVal, wt_eq hx, fstVal] at e
    have e2 := ch_add_le (P := insert c C.P) (u := (0, x)) (w := p) (v := (C.M, y)) ⟨Nat.zero_le _, hxp.le⟩ ⟨a.2, by dsimp; omega⟩
    have e3 := ch_mono_set (subset_insert c C.P) (0, x) p
    have e4 := le_fo (M := C.M) (P := insert c C.P) (f := C.f) (show x ≤ y by omega)
    unfold T at e4; unfold InJ; linarith
  · -- the second leg does not change on `[q,q']`
    push Not at hi
    have hs : ∀ y, q ≤ y → y ≤ q' → ch (insert c C.P) p (C.M, y) = ch C.P p (C.M, y) := fun y h1 h2 =>
      le_antisymm (hi y (mem_Icc.2 ⟨h1, h2⟩)) (ch_mono_set (subset_insert _ _) _ _)
    have m := peak h.uP (f := C.f) a.1 a.2 b.1 b.2 hp hqz hzq (hq'β.trans hw)
    have ez := hb z hqz hzq
    rw [hs z hqz hzq, hs q le_rfl (hqz.trans hzq), hs q' (hqz.trans hzq) le_rfl] at m
    unfold InJ at hJ ⊢
    unfold sndVal at hb ez
    rcases le_max_iff.1 m with m | m
    · have e := hb q le_rfl (hqz.trans hzq)
      exact ⟨q, by simp, by linarith⟩
    · have e := hb q' (hqz.trans hzq) le_rfl
      exact ⟨q', by simp, by linarith⟩

end RangeLIS.PaperText.Cube
