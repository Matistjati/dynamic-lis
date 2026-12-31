import RangeLIS.Short.AdvanceEdges

/-!
# Short proof: (D3) in all groups

`edgesAll_spec`: line "for each marked layer …" of lem:advance for all groups `1 … t`; the time is `≲ t k` and the number of terms and pivots of the marked terms (`layerSum`).
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Steps
open RangeLIS.Curve hiding Place
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L)

/-- Heights rise from pivot to pivot, so there are not more pivots than heights. -/
theorem few_pivots {W : Truth} {J : Place} {u D ω κ cφ cρ : ℕ} {fin : Prop} {l : LayerView} {t : Pass.Term} {k : ℕ} (g : l.Good W J u D ω κ cφ cρ fin t k) (ht : t.X₀ ≤ t.C₁) : (l.ps.size : ℤ) ≤ t.C₁ - t.X₀ := by
  have W1 : l.W = l.ps.size := rfl
  have key : ∀ p : ℕ, (p : ℤ) + 1 ≤ l.W → t.X₀ + p + 1 ≤ (l.mk' (p + 1)).2 := fun p => by
    induction p with
    | zero => intro h; have := (g.inside 1 le_rfl (by simpa using h)).1; simpa using this
    | succ p ih =>
      intro h
      push_cast at h ⊢
      have := ih (by omega)
      have := g.up (p + 1) (p + 1 + 1) (by omega) (by omega) h
      omega
  by_cases z : l.ps.size = 0
  · rw [z]; push_cast; omega
  · have := key (l.ps.size - 1) (by omega)
    have := (g.inside (((l.ps.size - 1 : ℕ) : ℤ) + 1) (by omega) (by omega)).2
    omega

/-- **All groups.** -/
theorem edgesAll_spec (e : ℕ) : ∃ q, ∀ (n a ω κ : ℕ) (s : ASt) (C : Calc) (W : Truth) (u D : ℕ) (X : Parts) (src : ℕ → List PaperText.Below.Pt) (dt : ℕ → ℤ → ℕ), Moves n ω κ s C W u D X src → ω ≤ L n ^ e → L n ^ q ≤ κ →
    ∀ (m f : ℕ) (T : Dic TRec), f + m = C.t + 1 → 1 ≤ f → Terms n κ a s T C W X.group (fun _ _ => True) (fun f' => if f' < f then D else u) dt →
    let r := s.edgesT X m f T
    Terms n κ a s r.val C W X.group (fun _ _ => True) (fun _ => D) dt ∧
      r.cost ≤ L n ^ q * (∑ f' ∈ Finset.Icc f C.t, ((X.group f').marked.val.map fun j => ((((X.group f').term j).val.map TermView.count).getD 0)).sum) + m * (6 * (κ + 1) ^ 3 * (C.I.own W u D).length) + 1 := by
  obtain ⟨q, h⟩ := edge_rec e
  refine ⟨q, fun n cl ω κ s C W u D X src dt mv hω hκ m => ?_⟩
  have k1 := mv.some_
  obtain ⟨o1, l, ld⟩ := mv.small
  set k := (C.I.own W u D).length with ek
  induction m with
  | zero =>
    intro f T hf f1 hT
    simp only [ASt.edgesT, val_bind, cost_bind, val_pure, cost_pure, cost_tick]
    refine ⟨⟨hT.1, fun f' a b c j x τ y => ?_⟩, by omega⟩
    obtain ⟨r, r1, r2⟩ := hT.2 f' a b c j x τ y
    exact ⟨r, r1, recOk_congr r2 (if_pos (by omega)).symm (fun _ _ _ => rfl) fun _ _ _ => rfl⟩
  | succ m ih =>
    intro f T hf f1 hT
    have f2 : f ≤ C.t := by omega
    have dcEq : ∀ f' : ℕ, f' ≠ f → (if f' < f + 1 then D else u) = if f' < f then D else u := fun f' w => by split_ifs <;> first | rfl | (exfalso; omega)
    have sp : Finset.Icc f C.t = insert f (Finset.Icc (f + 1) C.t) := by ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have ns : f ∉ Finset.Icc (f + 1) C.t := by simp
    have ex : (m + 1) * (6 * (κ + 1) ^ 3 * k) = m * (6 * (κ + 1) ^ 3 * k) + 6 * (κ + 1) ^ 3 * k := by ring
    have one : 1 ≤ (κ + 1) ^ 3 * k := Nat.mul_pos (Nat.pow_pos (by omega)) k1
    have ey : 6 * (κ + 1) ^ 3 * k = 6 * ((κ + 1) ^ 3 * k) := by ring
    rw [sp, Finset.sum_insert ns, Nat.mul_add, ex]
    set rest := ∑ f' ∈ Finset.Icc (f + 1) C.t, ((X.group f').marked.val.map fun j => ((((X.group f').term j).val.map TermView.count).getD 0)).sum
    by_cases c : C.i₁ < C.fst (f - 1)
    · simp only [ASt.edgesT, mv.size.same.1, if_pos c, val_bind, cost_bind, cost_tick]
      have a := ih (f + 1) T (by omega) (by omega) ⟨hT.1, fun f' a b c' j x τ y => by
        obtain ⟨r, r1, r2⟩ := hT.2 f' a b c' j x τ y
        have ne : f' ≠ f := fun w => by rw [w] at c'; omega
        exact ⟨r, r1, recOk_congr r2 (dcEq f' ne) (fun _ _ _ => rfl) fun _ _ _ => rfl⟩⟩
      dsimp only at a
      generalize s.edgesT X m (f + 1) T = R at a
      have a2 : R.cost ≤ L n ^ q * rest + m * (6 * (κ + 1) ^ 3 * k) + 1 := a.2
      exact ⟨a.1, by omega⟩
    · have hG := mv.parts.group f f1 f2
      have K := mv.size.keys (J := C.slab C.I f) ⟨rfl, rfl⟩ hG f2
      have kk := mv.evts ⟨f1, f2⟩
      simp only [ASt.edgesT, mv.size.same.1, if_neg c, val_bind, cost_bind, cost_tick]
      have E := each_spec K (fun j => (hG.term j).1) (Z := TRec.Sz cl C.i₁) (hZ := fun _ _ q => q.fits.sz) (m := ASt.edgeRecT) (c := fun τ => L n ^ q * τ.count) (Q := RecOk n κ cl W (C.slab C.I f) (C.fst (f - 1)) C.i₁ u (dt f) (C.norm dt f))
        (Q' := RecOk n κ cl W (C.slab C.I f) (C.fst (f - 1)) C.i₁ D (dt f) (C.norm dt f)) (X.group f).marked.val T hG.marked.2.1
        (fun j _ τ e r hr => by
          have g := (hG.term j).2.2 τ e
          have b1 := g.box.1.x₀; have b2 := g.box.1.c₁; have b3 := g.box.2; have b4 := g.kind; have b5 := g.box.1.x
          have rg := mv.range
          have b4 : τ.box.X₀ ≤ τ.box.C₁ := by split_ifs at b4 <;> omega
          exact h n κ cl W (C.slab C.I f) u D ω τ r _ _ (dt f) (C.norm dt f) g rg (fun ls b l hl => by
            have b1 : C.I.d ≤ τ.box.X₀ := b1
            have b2 : τ.box.C₁ ≤ C.I.e := b2
            have := few_pivots ((g.high ls b).2.2.2.1 l hl) b4; omega) hω hκ hr)
        (fun j τ e => by
          obtain ⟨r, r1, r2⟩ := hT.2 f f1 f2 (by omega) j trivial τ e
          have r2 := recOk_congr r2 (show u = _ from (if_neg (lt_irrefl f)).symm) (fun _ _ _ => rfl) fun _ _ _ => rfl
          refine ⟨r, r1, ?_⟩
          split_ifs with w
          · exact r2
          · have z : seen W (C.slab C.I f) u D τ.box.X₀ τ.box.C₁ = 0 := by
              by_contra q
              exact w ((hG.marked.2.2 j).2 ⟨τ, e, by omega⟩)
            exact ⟨r2.fits, r2.now, calm_cols ((hG.term j).2.2 τ e) z r2.cols⟩) hT.1
      dsimp only at E
      generalize s.eachT (X.group f) f ASt.edgeRecT (X.group f).marked.val T = T' at E
      obtain ⟨e1, e2, ez, e3⟩ := E
      have a := ih (f + 1) T'.val (by omega) (by omega) ⟨ez, fun f' a b c' j x τ y => by
        by_cases w : f' = f
        · subst w
          obtain ⟨r, r1, r2⟩ := e1 j τ y
          exact ⟨r, r1, recOk_congr r2 (if_pos (by omega)) (fun _ _ _ => rfl) fun _ _ _ => rfl⟩
        · have ne := w
          obtain ⟨r, r1, r2⟩ := hT.2 f' a b c' j x τ y
          have hG' := mv.parts.group f' a b
          have c'' := (box_corner (J := C.slab C.I f') ⟨rfl, rfl⟩ hG' y).1
          refine ⟨r, ?_, recOk_congr r2 (dcEq f' ne) (fun _ _ _ => rfl) fun _ _ _ => rfl⟩
          unfold ASt.Has at r1 ⊢
          rw [e2 _ (mv.size.term (J := C.slab C.I f') ⟨rfl, rfl⟩ hG' b y) fun j' _ τ' y' => mv.size.apart w c'' (box_corner (J := C.slab C.I f) ⟨rfl, rfl⟩ hG y').1]
          exact r1⟩
      dsimp only at a
      generalize s.edgesT X m (f + 1) T'.val = R at a
      refine ⟨a.1, ?_⟩
      have a2 : R.cost ≤ L n ^ q * rest + m * (6 * (κ + 1) ^ 3 * k) + 1 := a.2
      -- the time
      have mk := hG.marked.1
      have len : (X.group f).marked.val.length ≤ k * (ω * ω) := by
        have := List.card_nsmul_le_sum ((X.group f).marked.val.map (seenOf (X.group f) W (C.slab C.I f) u D)) 1 fun x hx => by
          obtain ⟨j, a, rfl⟩ := List.mem_map.1 hx
          obtain ⟨τ, a1, a2⟩ := (hG.marked.2.2 j).1 a
          unfold seenOf; rw [a1]; exact a2
        simp only [List.length_map, smul_eq_mul, mul_one] at this
        exact this.trans ((seen_sum hG).trans (Nat.mul_le_mul_right _ kk))
      have sm : ((X.group f).marked.val.map (costOf (X.group f) fun τ => L n ^ q * τ.count)).sum = L n ^ q * ((X.group f).marked.val.map fun j => ((((X.group f).term j).val.map TermView.count).getD 0)).sum := by
        rw [← List.sum_map_mul_left]
        refine congrArg List.sum (List.map_congr_left fun j _ => ?_)
        unfold costOf
        cases ((X.group f).term j).val <;> simp
      rw [sm] at e3
      have w1 : ω * ω ≤ (κ + 1) ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
      have t1 : (X.group f).marked.val.length * (ω + 6 * s.d + 3) ≤ 2 * ((κ + 1) ^ 3 * k) := by
        calc _ ≤ k * (κ + 1) ^ 2 * (2 * (κ + 1)) := Nat.mul_le_mul (len.trans (Nat.mul_le_mul_left _ w1)) (by omega)
          _ = _ := by ring
      have t2 : ω * (1 + ((C.slab C.I f).own W u D).length) ≤ 2 * ((κ + 1) ^ 3 * k) := by
        calc _ ≤ (κ + 1) ^ 3 * (2 * k) := Nat.mul_le_mul (l.trans ((Nat.le_succ κ).trans (Nat.le_self_pow (by omega) _))) (by omega)
          _ = _ := by ring
      omega

end RangeLIS.Short
