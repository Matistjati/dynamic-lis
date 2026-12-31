import RangeLIS.PaperText.SweepDoes

/-!
# A node becomes a target, the next target, and a record comes to the target

**Paper:** the proof of `lem:sweeps`: "the target is empty", "the order is kept", and "each record that the open node moves takes one from the debt".
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Sweep
open Steps Gap

variable {p : Par} {C τ : ℕ → ℕ}

theorem powS_val (x i : ℕ) : (powS x i).val = x ^ i := by induction i with
  | zero => rfl
  | succ i ih => simp [powS, ih, pow_succ]
theorem FS_val (i : ℕ) : (FS p i).val = p.F i := by simp [FS, Par.F, powS_val]
theorem szS_val (i : ℕ) : (szS p i).val = p.sz i := by simp [szS, Par.sz, powS_val]

theorem Num.zero {K F m g a b : ℕ} {c : ℕ → ℕ} (h : Num K F c m g a b) (h0 : S c K = S c (m + 1)) {t : ℕ} (h1 : m < t) (h2 : t < K) : c t = 0 := by
  have := S_mono c (Nat.succ_le_of_lt h1); have := S_lt (c := c) h2; simp only [Nat.succ_eq_add_one] at *; omega

theorem Inv.nil {i : ℕ} {q : Q} {x : T i} (h : Inv p C τ i q x) (h0 : cnt i x = 0) : recs i x = [] := List.length_eq_zero_iff.1 (h.length_recs.trans h0)

/-! ### `fresh` -/

theorem fresh_val (d : Bool) {i : ℕ} (x : T (i + 1)) {y : T i} (hy : (Nd.sl x)[ab d p.K 0]? = some y) :
    (fresh p d (i + 1) x).val = (⟨Nd.c x, d, false, 0, 0, 0, 0, (Nd.sl x).set (ab d p.K 0) (fresh p d i y).val⟩ : Nd (T i)) := by
  simp only [fresh, val_bind]
  rw [atL_val _ _ _ _ _ _ _ hy]; rfl

theorem fresh_spec (z : Sizes p C τ) (hK : 3 ≤ p.K) (d : Bool) : ∀ {i : ℕ} {x : T i}, i ≤ p.h → Inv p C τ i none x → cnt i x = 0 →
    Inv p C τ i (some (0, 0, d)) (fresh p d i x).val ∧ cnt i (fresh p d i x).val = 0 ∧ recs i (fresh p d i x).val = [] ∧ cells p i (fresh p d i x).val = cells p i x := by
  intro i
  induction i with
  | zero => intro x _ h h0; exact ⟨trivial, h0, h.nil h0, rfl⟩
  | succ i ih =>
    intro x hi h h0
    have N := (inv_succ none x).1 h
    have h0 : Nd.c x = 0 := h0
    have h3 : tot (Nd.sl x) = 0 := N.tot.symm.trans h0
    obtain ⟨y, hy⟩ := N.get (ab_lt (d := d) (show 0 < p.K by omega))
    have cy : cnt i y = 0 := by
      have e := S_tot N.len d
      rw [h3] at e
      have := S_lt (c := ch d (Nd.sl x)) (show 0 < p.K by omega)
      rw [ch_get N.len (by omega) hy] at this; omega
    obtain ⟨i1, i2, i3, i4⟩ := ih (by omega) (N.kid_open hy) cy
    rw [fresh_val d x hy]
    have t0 : tot ((Nd.sl x).set (ab d p.K 0) (fresh p d i y).val) = 0 := by
      have := tot_set N.len (ab_lt (d := d) (show 0 < p.K by omega)) (y' := (fresh p d i y).val) hy; omega
    have len : ((Nd.sl x).set (ab d p.K 0) (fresh p d i y).val).length = p.K := by rw [List.length_set, N.len]
    have s0 : S (ch d ((Nd.sl x).set (ab d p.K 0) (fresh p d i y).val)) p.K = 0 := (S_tot len d).trans t0
    have I : Inv p C τ (i + 1) (some (0, 0, d)) (⟨Nd.c x, d, false, 0, 0, 0, 0, (Nd.sl x).set (ab d p.K 0) (fresh p d i y).val⟩ : Nd (T i)) := by
      refine ⟨len, h0.trans t0.symm, Num.empty hK s0, Nat.zero_le _, Nat.zero_le _, ⟨rfl, rfl, rfl, ?_, by simp, by simp⟩, fun l w hw => ?_⟩
      · have := S_mono (ch d ((Nd.sl x).set (ab d p.K 0) (fresh p d i y).val)) (show 0 + 1 ≤ p.K by omega)
        simp only [s0] at this ⊢; omega
      · simp only [List.getElem?_set] at hw
        by_cases q : l = ab d p.K 0
        · subst q
          have e : kq (p.F i) p.K (some (0, d) : Option (ℕ × Bool)).isSome 0 (⟨Nd.c x, d, false, 0, 0, 0, 0, (Nd.sl x).set (ab d p.K 0) (fresh p d i y).val⟩ : Nd (T i)) (ab d p.K 0) = some (0, 0, d) := if_pos ⟨.inl rfl, rfl, z.pos (by omega)⟩
          rw [e]
          have : ab d p.K 0 < (Nd.sl x).length := by rw [N.len]; exact ab_lt (by omega)
          simp only [this, if_true, Option.some.injEq] at hw; subst hw; exact i1
        · rw [if_neg (Ne.symm q)] at hw
          have e : kq (p.F i) p.K (some (0, d) : Option (ℕ × Bool)).isSome 0 (⟨Nd.c x, d, false, 0, 0, 0, 0, (Nd.sl x).set (ab d p.K 0) (fresh p d i y).val⟩ : Nd (T i)) l = none := if_neg fun h => q h.2.1
          rw [e]; exact N.kid_open hw
    refine ⟨I, h0, I.nil h0, cells_same hy i4⟩

/-! ### `adv` -/

/-- What `adv` keeps. -/
structure Same {i : ℕ} (F K : ℕ) (x x' : Nd (T i)) (p : Par) : Prop where
  c : x'.c = x.c
  d : x'.d = x.d
  sw : x'.sw = x.sw
  a : x'.a = x.a
  b : x'.b = x.b
  got : x'.m * F + x'.g = x.m * F + x.g
  ch : ∀ d, ch d x'.sl = ch d x.sl
  sum : S (Sweep.ch x.d x.sl) (x'.m + 1) = S (Sweep.ch x.d x.sl) (x.m + 1)
  recs : x'.sl.flatMap (recs i) = x.sl.flatMap (recs i)
  cells : x'.sl.flatMap (cells p i) = x.sl.flatMap (cells p i)
  m : x.m ≤ x'.m

theorem Same.phase {i : ℕ} {F K r c' δ : ℕ} {x x' : Nd (T i)} {o : Option (ℕ × Bool)} (s : Same F K x x' p) (h : Phase r K F c' δ x o) : Phase r K F c' δ x' o := by
  rcases o with _ | ⟨f, d⟩
  · simpa only [Phase, s.d, s.sw, s.a, s.got, s.ch, s.sum] using h
  · simpa only [Phase, s.d, s.sw, s.a, s.b, s.got, s.ch, s.sum] using h

theorem adv_spec (z : Sizes p C τ) (hK : 3 ≤ p.K) {i : ℕ} (hi : i < p.h) {δ : ℕ} {o : Option (ℕ × Bool)} {x : Nd (T i)}
    (h : Node p.r p.K (p.F i) (C (i + 1)) (τ (i + 1)) (Inv p C τ i) δ o x) (hr : x.g = p.F i → x.m + 4 ≤ p.K) :
    Node p.r p.K (p.F i) (C (i + 1)) (τ (i + 1)) (Inv p C τ i) δ o (adv p x).val ∧ (adv p x).val.g < p.F i ∧ Same (p.F i) p.K x (adv p x).val p := by
  by_cases q : x.g = p.F i
  · have hr := hr q
    have hm : x.m + 1 < p.K := by omega
    obtain ⟨y, hy⟩ := h.get (ab_lt (d := x.d) hm)
    have ex : (adv p x).val = { x with m := x.m + 1, g := 0, sl := x.sl.set (ab x.d p.K (x.m + 1)) (fresh p x.d i y).val } := by
      simp only [adv, val_bind, FS_val, if_pos q]
      rw [atL_val _ _ _ _ _ _ _ hy]; rfl
    have hab : x.a + x.b ≤ p.F i := by have := h.ha; have := h.hb; have := z.two i hi; omega
    have N := h.num
    rw [q] at N
    have c0 : cnt i y = 0 := by rw [← ch_get h.len hm hy]; exact N.next_empty hab
    obtain ⟨i1, i2, i3, i4⟩ := fresh_spec z hK x.d (by omega) (h.kid_open hy) c0
    have hch : ∀ d, ch d (x.sl.set (ab x.d p.K (x.m + 1)) (fresh p x.d i y).val) = ch d x.sl := fun d => by
      have : ab x.d p.K (x.m + 1) = ab d p.K (ab d p.K (ab x.d p.K (x.m + 1))) := (ab_ab (ab_lt hm)).symm
      rw [this, ch_set h.len (ab_lt (ab_lt hm)), i2, ← c0, ← ch_get h.len (ab_lt (d := d) (ab_lt (d := x.d) hm)) (by rw [← this]; exact hy), Function.update_eq_self]
    have sm : Same (p.F i) p.K x (adv p x).val p := by
      rw [ex]
      exact ⟨rfl, rfl, rfl, rfl, rfl, by simp only [q]; ring, hch, by simp only [S, N.next_empty hab, Nat.add_zero], recs_same hy (i3.trans ((h.kid_open hy).nil c0).symm), cells_same hy i4, Nat.le_succ _⟩
    refine ⟨?_, by rw [ex]; exact z.pos hi, sm⟩
    have ph := sm.phase h.phase
    rw [ex] at ph ⊢
    refine ⟨by simp [h.len], ?_, by simp only [hch]; exact N.adv hab hr, h.ha, h.hb, ph, fun l w hw => ?_⟩
    · have := tot_set h.len (ab_lt (d := x.d) hm) (y' := (fresh p x.d i y).val) hy
      have := h.tot; simp only at *; omega
    · simp only [List.getElem?_set] at hw
      by_cases ql : ab x.d p.K (x.m + 1) = l
      · have hl : ab x.d p.K (x.m + 1) < x.sl.length := by rw [h.len]; exact ab_lt hm
        simp only [ql, ql ▸ hl, if_true, Option.some.injEq] at hw
        subst hw
        unfold kq; split_ifs
        · exact i1.mono (Nat.zero_le _)
        · exact i1.opened
      · rw [if_neg ql] at hw
        have e : ∀ s : List (T i), kq (p.F i) p.K o.isSome δ { x with m := x.m + 1, g := 0, sl := s } l = none := fun s => if_neg fun h => ql h.2.1.symm
        rw [e]; exact h.kid_open hw
  · have ex : (adv p x).val = x := by simp only [adv, val_bind, FS_val, if_neg q]; rfl
    rw [ex]
    exact ⟨h, lt_of_le_of_ne h.num.full q, ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl, rfl, rfl, le_rfl⟩⟩

end RangeLIS.PaperText.Sweep
