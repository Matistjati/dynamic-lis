import RangeLIS.PaperText.CCountLocalSeams

/-! # Counts, 6: the seams of all trees of a copy at one event, and the rows of the trees that are built again

`C` is the view in the lower state (local event) or in the higher state (external event). "Each of these trees gets a small companion, a second switch tree for
the rows that were added since the build": `K₁` are the keys at the build, the companions have the rows for `C.K \ K₁`. -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText

variable {Q : ℕ} {C : View Q} {c : ℕ × ℕ}

/-- A sum over windows of which at most `m` count, with at most `b` for each. -/
theorem sum_few {α : Type*} {s : Finset α} {p : α → Prop} [DecidablePred p] {g : α → ℕ} {m b : ℕ} (h1 : #(s.filter p) ≤ m) (h2 : ∀ a ∈ s, p a → g a ≤ b)
    (h3 : ∀ a ∈ s, ¬ p a → g a = 0) : ∑ a ∈ s, g a ≤ m * b := by
  rw [← sum_filter_add_sum_filter_not s p, sum_eq_zero (s := s.filter (¬ p ·)) fun a ha => h3 a (mem_filter.1 ha).1 (mem_filter.1 ha).2, add_zero]
  calc _ ≤ ∑ _a ∈ s.filter p, b := sum_le_sum fun a ha => h2 a (mem_filter.1 ha).1 (mem_filter.1 ha).2
    _ ≤ _ := by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ h1

/-- The scales with layers. -/
noncomputable def bigScales (S M : ℕ) : Finset ℕ := (scales S M).filter (2 * S ≤ ·)

theorem card_bigScales {S M : ℕ} (hS : 1 ≤ S) : #(bigScales S M) ≤ Nat.log 2 M + 1 := (card_filter_le _ _).trans (card_scales hS)

/-- All seams of the copy at an external event that changes the profile from `f` to `C.f`: the tree and the companion of each short window; the first tree, its
companion, and the second tree of each layer. -/
noncomputable def extSeams (C : View Q) (K1 : Finset ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ W ∈ windows C.M C.Y C.P0 C.S, (#(shortSeams C.M C.P C.P K1 f C.f W) + #(shortSeams C.M C.P C.P (C.K \ K1) f C.f W)) +
  ∑ D ∈ bigScales C.S C.M, ∑ W ∈ windows C.M C.Y C.P0 D, ∑ q : Fin Q,
    (#(firstSeams C.P C.P K1 f C.f W (layer C.P0 W D (C.χ q))) + #(firstSeams C.P C.P (C.K \ K1) f C.f W (layer C.P0 W D (C.χ q))) +
      #(secondSeams C.M C.P C.P C.K f C.f W (layer C.P0 W D (C.χ q))))

/-- **`External` repairs `Õ(1)` seams**: "at most four windows of each scale", "at most two seams" for each tree. -/
theorem extSeams_le (hC : IsView C) (K1 : Finset ℕ) {f : ℕ → ℕ} {x1 x2 : ℕ} (h : ∀ x ≤ C.Y, C.f x = f x + if x1 ≤ x ∧ x ≤ x2 then 1 else 0) :
    extSeams C K1 f ≤ 16 + 24 * Q * (Nat.log 2 C.M + 1) := by
  classical
  have hY : ∀ {D}, IsScale C.S C.M D → ∀ {W}, W ∈ windows C.M C.Y C.P0 D → W.2 ≤ C.Y := fun hD _ hW => (windows_basic hC.P0 (hD.pos hC.hS).1 hC.hY hW).2.1
  have h0 : IsScale C.S C.M C.S := ⟨0, by simp, hC.hSM⟩
  have a : ∑ W ∈ windows C.M C.Y C.P0 C.S, (#(shortSeams C.M C.P C.P K1 f C.f W) + #(shortSeams C.M C.P C.P (C.K \ K1) f C.f W)) ≤ 4 * 4 := by
    refine sum_few (p := Hit x1 x2) (by convert ext_window_count hC h0 x1 x2 using 3; rfl) (fun W hW _ => ?_) fun W hW hn => ?_
    · have := (ext_short (C := C) (K1 := K1) h (hY h0 hW)).1; have := (ext_short (C := C) (K1 := C.K \ K1) h (hY h0 hW)).1; omega
    · rw [(ext_short (C := C) (K1 := K1) h (hY h0 hW)).2 hn, (ext_short (C := C) (K1 := C.K \ K1) h (hY h0 hW)).2 hn]
  have b : ∀ D ∈ bigScales C.S C.M, ∑ W ∈ windows C.M C.Y C.P0 D, ∑ q : Fin Q,
      (#(firstSeams C.P C.P K1 f C.f W (layer C.P0 W D (C.χ q))) + #(firstSeams C.P C.P (C.K \ K1) f C.f W (layer C.P0 W D (C.χ q))) +
        #(secondSeams C.M C.P C.P C.K f C.f W (layer C.P0 W D (C.χ q)))) ≤ 4 * (Q * 6) := fun D hD => by
    have hD := mem_scales.1 (mem_filter.1 hD).1
    refine sum_few (p := Hit x1 x2) (by convert ext_window_count hC hD x1 x2 using 3; rfl) (fun W hW _ => ?_) fun W hW hn => ?_
    · refine (sum_le_sum (g := fun _ => 6) fun q _ => ?_).trans (by simp)
      have := (ext_first (C := C) (K1 := K1) h (hY hD hW) (layer C.P0 W D (C.χ q))).1
      have := (ext_first (C := C) (K1 := C.K \ K1) h (hY hD hW) (layer C.P0 W D (C.χ q))).1
      have := (ext_second hC h (D := D) (q := C.χ q) (hD.pos hC.hS).1 hW).1
      omega
    · exact sum_eq_zero fun q _ => by
        rw [(ext_first (C := C) (K1 := K1) h (hY hD hW) _).2 hn, (ext_first (C := C) (K1 := C.K \ K1) h (hY hD hW) _).2 hn,
          (ext_second hC h (D := D) (q := C.χ q) (hD.pos hC.hS).1 hW).2 hn]; rfl
  have d := sum_le_sum b
  rw [sum_const, smul_eq_mul] at d
  have e := Nat.mul_le_mul_right (4 * (Q * 6)) (card_bigScales (M := C.M) hC.hS)
  unfold extSeams
  calc _ ≤ 4 * 4 + (Nat.log 2 C.M + 1) * (4 * (Q * 6)) := Nat.add_le_add a (d.trans e)
    _ = _ := by ring

/-- All seams of the large trees at a local event at `c`: the trees of the short windows, and the first trees of the layers. -/
noncomputable def locSeams (C : View Q) (c : ℕ × ℕ) (K1 : Finset ℕ) : ℕ :=
  ∑ W ∈ windows C.M C.Y C.P0 C.S, #(shortSeams C.M C.P (insert c C.P) K1 C.f C.f W) +
  ∑ D ∈ bigScales C.S C.M, ∑ W ∈ windows C.M C.Y C.P0 D, ∑ q : Fin Q, #(firstSeams C.P (insert c C.P) K1 C.f C.f W (layer C.P0 W D (C.χ q)))

open Classical in
/-- The rows of the trees that are built again at a local event at `c`, in the windows with `k*`: the companions, "once with the new row and the old scores and once
with the new scores", and the second trees. -/
noncomputable def locRows (C : View Q) (c : ℕ × ℕ) (K1 : Finset ℕ) : ℕ :=
  ∑ W ∈ (windows C.M C.Y C.P0 C.S).filter (fun W => W.1 < c.2 ∧ c.2 ≤ W.2), 2 * #(winRows (C.K \ K1) W) +
  ∑ D ∈ bigScales C.S C.M, ∑ W ∈ (windows C.M C.Y C.P0 D).filter (fun W => W.1 < c.2 ∧ c.2 ≤ W.2), ∑ q : Fin Q,
    (2 * #(winRows (C.K \ K1) W) + #(layer C.P0 W D (C.χ q)))

/-- **`Local` repairs `Õ(S + M/S)` seams.** -/
theorem locSeams_le (h : IsPair C c) (h1 : #(C.P \ C.P0) ≤ C.S) (h2 : #(insert c C.P \ C.P0) ≤ C.S) (K1 : Finset ℕ) :
    (locSeams C c K1 : ℝ) ≤ 6408 * C.S + 4 + 8 * C.M * Q / C.S := by
  classical
  have h0 : IsScale C.S C.M C.S := ⟨0, by simp, h.dn.hSM⟩
  have a : ∑ W ∈ windows C.M C.Y C.P0 C.S, #(shortSeams C.M C.P (insert c C.P) K1 C.f C.f W) ≤ 2 * (2 * (1602 * C.S + 1)) :=
    sum_few (p := fun W => W.1 < c.2 ∧ c.2 ≤ W.2) ((lem_windows h.dn.hS h.dn.hY h.dn.P0 h0).2.1.2.1 c.2)
      (fun W hW hk => (loc_short h hW K1).1.trans (Nat.mul_le_mul_left _ (card_bands_short h hW hk.1 hk.2 h1 h2))) fun W hW hn => (loc_short h hW K1).2 hn
  have b : ∑ D ∈ bigScales C.S C.M, ∑ W ∈ windows C.M C.Y C.P0 D, ∑ q : Fin Q, #(firstSeams C.P (insert c C.P) K1 C.f C.f W (layer C.P0 W D (C.χ q))) ≤
      2 * ∑ D ∈ bigScales C.S C.M, ∑ W ∈ windows C.M C.Y C.P0 D, ∑ q : Fin Q, #(layer C.P0 W D (C.χ q)) := by
    simp only [mul_sum]
    exact sum_le_sum fun D _ => sum_le_sum fun W _ => sum_le_sum fun q _ => (loc_first h K1 D (C.χ q)).1
  have d := sum_layers h.dn.hS h.dn.hY h.dn.P0 C.χ
  have a' : ((∑ W ∈ windows C.M C.Y C.P0 C.S, #(shortSeams C.M C.P (insert c C.P) K1 C.f C.f W) : ℕ) : ℝ) ≤ 6408 * C.S + 4 := by exact_mod_cast a.trans (by omega)
  have b' : ((∑ D ∈ bigScales C.S C.M, ∑ W ∈ windows C.M C.Y C.P0 D, ∑ q : Fin Q, #(firstSeams C.P (insert c C.P) K1 C.f C.f W (layer C.P0 W D (C.χ q))) : ℕ) : ℝ) ≤
      2 * ((∑ D ∈ bigScales C.S C.M, ∑ W ∈ windows C.M C.Y C.P0 D, ∑ q : Fin Q, #(layer C.P0 W D (C.χ q)) : ℕ) : ℝ) := by exact_mod_cast b
  unfold locSeams; rw [Nat.cast_add]
  have e : (8 * C.M * Q / C.S : ℝ) = 2 * (4 * C.M * Q / C.S) := by ring
  rw [e]
  exact add_le_add a' (b'.trans (mul_le_mul_of_nonneg_left d (by norm_num)))

theorem card_winRows (K : Finset ℕ) (W : ℕ × ℕ) : #(winRows K W) ≤ #K :=
  card_le_card_of_injOn (· + 1) (fun x hx => (mem_filter.1 hx).2) fun x _ y _ e => by simpa using e

/-- **`Local` builds trees with `Õ(S + M/S)` rows again**: "There are at most `S` of them" in a companion, and `r` in a second tree. -/
theorem locRows_le (hC : IsView C) (c : ℕ × ℕ) {K1 : Finset ℕ} (hK : #(C.K \ K1) ≤ C.S) :
    (locRows C c K1 : ℝ) ≤ 4 * C.S + 4 * Q * C.S * (Nat.log 2 C.M + 1) + 4 * C.M * Q / C.S := by
  classical
  have h0 : IsScale C.S C.M C.S := ⟨0, by simp, hC.hSM⟩
  have rows : ∀ W, 2 * #(winRows (C.K \ K1) W) ≤ 2 * C.S := fun W => Nat.mul_le_mul_left _ ((card_winRows _ W).trans hK)
  have two : ∀ {D}, IsScale C.S C.M D → #((windows C.M C.Y C.P0 D).filter fun W => W.1 < c.2 ∧ c.2 ≤ W.2) ≤ 2 := fun hD => (lem_windows hC.hS hC.hY hC.P0 hD).2.1.2.1 c.2
  have a : ∑ W ∈ (windows C.M C.Y C.P0 C.S).filter (fun W => W.1 < c.2 ∧ c.2 ≤ W.2), 2 * #(winRows (C.K \ K1) W) ≤ 4 * C.S := by
    refine (sum_le_sum fun W _ => rows W).trans ?_
    rw [sum_const, smul_eq_mul]; have := Nat.mul_le_mul_right (2 * C.S) (two h0); linarith
  have b : ∑ D ∈ bigScales C.S C.M, ∑ W ∈ (windows C.M C.Y C.P0 D).filter (fun W => W.1 < c.2 ∧ c.2 ≤ W.2), ∑ q : Fin Q,
      (2 * #(winRows (C.K \ K1) W) + #(layer C.P0 W D (C.χ q))) ≤ (Nat.log 2 C.M + 1) * (4 * Q * C.S) +
        ∑ D ∈ bigScales C.S C.M, ∑ W ∈ windows C.M C.Y C.P0 D, ∑ q : Fin Q, #(layer C.P0 W D (C.χ q)) := by
    simp only [sum_add_distrib]
    refine Nat.add_le_add ?_ (sum_le_sum fun D _ => sum_le_sum_of_subset (filter_subset _ _))
    refine (sum_le_sum (g := fun _ => 4 * Q * C.S) fun D hD => ?_).trans ?_
    · refine (sum_le_sum (g := fun _ => Q * (2 * C.S)) fun W _ => (sum_le_sum fun q _ => rows W).trans (by simp)).trans ?_
      rw [sum_const, smul_eq_mul]
      have := Nat.mul_le_mul_right (Q * (2 * C.S)) (two (mem_scales.1 (mem_filter.1 hD).1))
      calc _ ≤ _ := this
        _ = _ := by ring
    · rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ (card_bigScales hC.hS)
  have d := sum_layers hC.hS hC.hY hC.P0 C.χ
  have a' : ((∑ W ∈ (windows C.M C.Y C.P0 C.S).filter (fun W => W.1 < c.2 ∧ c.2 ≤ W.2), 2 * #(winRows (C.K \ K1) W) : ℕ) : ℝ) ≤ 4 * C.S := by exact_mod_cast a
  have b' := (Nat.cast_le (α := ℝ)).2 b
  rw [Nat.cast_add (((Nat.log 2 C.M + 1) * (4 * Q * C.S)))] at b'
  have e : (((Nat.log 2 C.M + 1) * (4 * Q * C.S) : ℕ) : ℝ) = 4 * Q * C.S * (Nat.log 2 C.M + 1) := by push_cast; ring
  rw [e] at b'
  unfold locRows; rw [Nat.cast_add, add_assoc]
  exact add_le_add a' (b'.trans (add_le_add le_rfl d))

end RangeLIS.PaperText.Cube
