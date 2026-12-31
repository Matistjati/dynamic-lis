import RangeLIS.PaperText.CTimeBuild

/-! # Time, 36: the build of a copy: all trees of all windows, in `Õ(M)` steps

`Planner` is what is left of `Build` as a black box: the windows with their rows, the ranks and layers with their pivots, the structures for the scores of (F1) and (F2), and the search tree
of the keys. `Planner.builder` builds all trees from them: together they are a `Builder`, and the trees cost `O((Q+1) log M · λ²(λ+τ) · M)` steps. -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText Steps

variable {Q τ b1 lam : ℕ} {b2 : ℕ → ℕ → ℕ} {C : View Q} {W : ℕ × ℕ} {D q : ℕ} {Sc : Scores C.S C.M C.Y τ b1 b2} {rf : ℕ → Steps ℤ}

theorem layer_two_pow (hC : IsView C) (hlam : C.Y + 1 ≤ 2 ^ lam) : #(layer C.P0 W D q) ≤ 2 ^ lam := by
  refine (card_le_card_of_injOn (t := Finset.Icc 1 C.Y) Prod.snd (fun p hp => ?_) fun a ha b hb e => ?_).trans ((by rw [Nat.card_Icc]; omega : _ ≤ C.Y + 1).trans hlam)
  · exact mem_coe.2 (mem_Icc.2 (hC.P0.key p (layer_pts hp).1))
  · exact hC.P0.inj_key a (layer_pts ha).1 b (layer_pts hb).1 e

/-- **All trees of one window.** -/
theorem mkWin_spec (hC : IsView C) (hK : C.K = C.P0.image Prod.snd) (hD : IsScale C.S C.M D) {w : PWin Q Sc.σ1 Sc.σ2} (hW : w.W ∈ windows C.M C.Y C.P0 D) (h : IsPWin C Sc D w)
    (hrf : RdF C rf τ) (hl : 1 ≤ lam) (hlam : C.Y + 1 ≤ 2 ^ lam) :
    (mkWin Sc rf w).val.D = D ∧ (mkWin Sc rf w).val.W = w.W ∧ IsBody C Sc 0 C.K lam D w.W (mkWin Sc rf w).val.B ∧
    (mkWin Sc rf w).cost ≤ 2300 * ((Q + 1) * ((#(inWin C.P0 w.W) + 1) * (lam ^ 2 * (lam + 2 * τ)))) := by
  have hWY := (windows_basic hC.P0 (hD.pos hC.hS).1 hC.hY hW).2.1
  have sz := size_rows (K0 := C.K) (D := D) hC (lam := lam) hlam hWY
  obtain ⟨D', W, xs, B⟩ := w
  obtain ⟨h0, h1, h2, h3⟩ := h
  dsimp only at h0 h1 h2 h3 hW hWY sz ⊢
  subst h0
  have bs := fun q => build_sizes (W := W) (D := D') (q := q) hK (hD.pos hC.hS).1
  have ex : xs.length = #(winRows C.K W) := by rw [← h2]; exact (List.toFinset_card_of_nodup (h1.imp fun h => ne_of_lt h)).symm
  have p := (pow_facts (τ := τ) hl).1
  have m1 := (bs 0).1
  rcases B with s | l
  · obtain ⟨h4, h5⟩ := h3
    obtain ⟨a1, a2⟩ := mkShort_spec (rf := rf) (rt := Sc.rt s) hC hWY hrf (fun x z x1 x2 x3 => Sc.rt_ok h5 x z x1 x2 x3) h1 h2 hl (sz _).1 (sz C.K).2.1
    simp only [mkWin, val_bind, cost_bind, val_pure, cost_pure]
    refine ⟨trivial, trivial, ⟨h4, a1, h5⟩, ?_⟩
    have e1 : (xs.length + 1) * (lam ^ 2 * (lam + 2 * τ)) ≤ (#(inWin C.P0 W) + 1) * (lam ^ 2 * (lam + 2 * τ)) := Nat.mul_le_mul_right _ (by omega)
    have e2 : 1 * ((#(inWin C.P0 W) + 1) * (lam ^ 2 * (lam + 2 * τ))) ≤ (Q + 1) * ((#(inWin C.P0 W) + 1) * (lam ^ 2 * (lam + 2 * τ))) := Nat.mul_le_mul_right _ (by omega)
    omega
  · obtain ⟨h4, h5, h6⟩ := h3
    have lay : ∀ e ∈ l, IsLay C C.K W D' (C.χ e.1) lam (mkLay rf (Sc.ra e.2.2) (Sc.rb e.2.2) W.2 xs e.2.1).val ∧
        (mkLay rf (Sc.ra e.2.2) (Sc.rb e.2.2) W.2 xs e.2.1).val.second.R = e.2.1.toArray ∧
        (mkLay rf (Sc.ra e.2.2) (Sc.rb e.2.2) W.2 xs e.2.1).cost ≤ 2200 * ((#(inWin C.P0 W) + 1) * (lam ^ 2 * (lam + 2 * τ))) := fun e he => by
      obtain ⟨g1, g2, g3⟩ := h6 e he
      have er : e.2.1.length = #(layer C.P0 W D' (C.χ e.1)) := by rw [← g2]; exact (List.toFinset_card_of_nodup (g1.imp fun h h' => by rw [h'] at h; exact lt_irrefl _ h)).symm
      obtain ⟨u1, u2, u3⟩ := mkLay_spec (D := D') (q := C.χ e.1) hC hWY g1 g2 hrf (fun j hj x => Sc.ra_ok g3 j hj x) (fun i hi z => Sc.rb_ok g3 i hi z) h1 h2 hl (sz _).1
        (by rw [er]; exact layer_two_pow hC hlam) (sz C.K).2.1
      refine ⟨u1, u2, u3.trans ?_⟩
      have m2 := (bs (C.χ e.1)).2
      calc _ ≤ 1100 * ((2 * (#(inWin C.P0 W) + 1)) * (lam ^ 2 * (lam + 2 * τ))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
        _ = _ := by ring
    have hc := cost_traverseL_le (fun e : Fin Q × List (ℕ × ℕ) × Sc.σ2 => do
      let L ← mkLay rf (Sc.ra e.2.2) (Sc.rb e.2.2) W.2 xs e.2.1
      return (e.1, L, e.2.2, (#[] : Array (ℕ × ℕ)))) l (2200 * ((#(inWin C.P0 W) + 1) * (lam ^ 2 * (lam + 2 * τ)))) (fun e he => by
        simp only [cost_bind, cost_pure, add_zero]; exact (lay e he).2.2)
    have ql : l.length = Q := by have := congrArg List.length h5; simpa using this
    simp only [mkWin, val_bind, cost_bind, val_pure, cost_pure, val_traverseL, add_zero]
    refine ⟨trivial, trivial, ⟨h4, ?_, fun e he => ?_⟩, ?_⟩
    · rw [List.map_map, ← h5]; rfl
    · obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
      obtain ⟨u1, u2, -⟩ := lay e' he'
      refine ⟨u1, ?_⟩
      change Sc.is2 C.P W D' (mkLay rf (Sc.ra e'.2.2) (Sc.rb e'.2.2) W.2 xs e'.2.1).val.second.R 0 e'.2.2
      rw [u2]; exact (h6 e' he').2.2
    · refine hc.trans ?_
      rw [ql]
      have v : 1 * 1 ≤ (#(inWin C.P0 W) + 1) * (lam ^ 2 * (lam + 2 * τ)) := Nat.mul_le_mul (by omega) p
      generalize (#(inWin C.P0 W) + 1) * (lam ^ 2 * (lam + 2 * τ)) = Z at *
      have e1 : 2300 * ((Q + 1) * Z) = (2200 * Z + 1) * Q + 99 * (Q * Z) + 2300 * Z + (Q * Z - Q * 1) := by
        have : Q * 1 ≤ Q * Z := Nat.mul_le_mul_left _ (by omega)
        have e3 : (2200 * Z + 1) * Q = 2200 * (Q * Z) + Q * 1 := by ring
        have e4 : 2300 * ((Q + 1) * Z) = 2300 * (Q * Z) + 2300 * Z := by ring
        rw [e3, e4]; omega
      rw [e1]; omega

instance {Q : ℕ} {σ1 σ2 : Type} : Inhabited (PWin Q σ1 σ2) := ⟨⟨0, (0, 0), [], .inr []⟩⟩

/-- The windows of one scale, before their trees are built. -/
structure IsPRow (C : View Q) (Sc : Scores C.S C.M C.Y τ b1 b2) (D : ℕ) (l : List (PWin Q Sc.σ1 Sc.σ2)) : Prop where
  arr : WinArr PWin.W l.toArray
  set : ∀ W, W ∈ windows C.M C.Y C.P0 D ↔ ∃ w ∈ l, w.W = W
  ok : ∀ w ∈ l, IsPWin C Sc D w

/-- All windows of all scales, before their trees are built. -/
structure IsPlan (C : View Q) (Sc : Scores C.S C.M C.Y τ b1 b2) (G : List (List (PWin Q Sc.σ1 Sc.σ2))) : Prop where
  len : G.length ≤ Nat.log 2 C.M + 1
  sound : ∀ l ∈ G, ∃ D, IsScale C.S C.M D ∧ IsPRow C Sc D l
  full : ∀ D, IsScale C.S C.M D → ∃ l ∈ G, IsPRow C Sc D l

/-- All windows of one scale. -/
def mkRow {S M Y : ℕ} (Sc : Scores S M Y τ b1 b2) (rf : ℕ → Steps ℤ) (l : List (PWin Q Sc.σ1 Sc.σ2)) : Steps (Array (Win Q Sc.σ1 Sc.σ2)) := do
  let r ← traverseL (mkWin Sc rf) l
  toArrayL r

/-- **The trees of a copy.** -/
def mkCopy {S M Y : ℕ} (Sc : Scores S M Y τ b1 b2) (rf : ℕ → Steps ℤ) (G : List (List (PWin Q Sc.σ1 Sc.σ2))) : Steps (Cp Q Sc) := traverseL (mkRow Sc rf) G

theorem traverse_sum {α β : Type} (f : α → Steps β) (g : α → ℕ) : ∀ l : List α, (∀ x ∈ l, (f x).cost ≤ g x) → (traverseL f l).cost ≤ (l.map g).sum + l.length + 1 := by
  intro l; induction l with
  | nil => intro _; simp [traverseL]
  | cons x l ih =>
    intro h
    have h1 := h x (by simp); have h2 := ih fun y hy => h y (by simp [hy])
    simp only [traverseL, cost_bind, cost_tick, cost_pure, List.map_cons, List.sum_cons, List.length_cons]; omega

end RangeLIS.PaperText.Cube
