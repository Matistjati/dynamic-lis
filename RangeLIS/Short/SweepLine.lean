import RangeLIS.Short.SweepNums

/-!
# Short proof: line 1 of the sweep

**Paper:** `lem:sweep`: "This is `≲ ψ` in total".  `pre_one`: line 1 for one group, with everything that is known of its result.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Steps
open RangeLIS.Curve hiding Term Place
open RangeLIS.Curve.Low (Ver Block Stair divider Divider)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L)
open DynLIS.CubeOuter (Price lg)
open Pass (Term)

variable {b : ℕ} {W : Truth} {I J : Place} {u D ω κ cφ cρ : ℕ} {fin : Prop} {V : GView} {src : List PaperText.Below.Pt} {i₀ : ℤ}

/-! ### Line 1 -/

/-- **Line 1 for one group.** -/
theorem pre_one (a : ℕ) : ∃ e, ∀ (b : ℕ) (W : Truth) (J : Place) (u D κ cφ cρ : ℕ) (fin : Prop) (V : GView) (src : List PaperText.Below.Pt) (i₀ : ℤ), W.Ok b → J.Ok W → V.Good W J u D (L W.n ^ a) κ cφ cρ fin (Pairs J) src i₀ →
    let r := preOneT W.n V
    r.cost ≤ L W.n ^ e * (1 + V.psi) ∧ (∀ j τ, (V.term j).val = some τ → (Dic.getT (2 * L W.n) (corner W.n τ.box) r.val.terms).val = some (τ, (termColsT τ).val)) ∧
      ∃ s, Numbered W.n (2 * L W.n) (lg W.n) V V.all.val r.val.items s ∧
        r.val.block.Good (blockI W J u V s) (blockCand W J u V s) (transAt W J u) J.d J.e (L W.n ^ e) (L W.n ^ (3 * a)) (blockR W V s) W.n ∧
        (∀ k j τ q, IsItem W V s k j τ q → k < r.val.block.N ∧ (r.val.block.term k).x₀ = τ.box.X₀) ∧
        r.val.block.N ≤ many W.n a ∧ r.val.block.weight (blockR W V s) ≤ L W.n ^ e * V.psi := by
  obtain ⟨P, hP⟩ := block_good
  obtain ⟨e₂, hC⟩ := term_cols a
  refine ⟨(P.c + (2 * a + 5) * P.e + a + 1) + e₂ + 3 * a + 4, fun b W J u D κ cφ cρ fin V src i₀ hW hJ hV => ?_⟩
  have L6 := Text.six_le W.n
  have one := Text.one_le_pow W.n a
  set e₁ := P.c + (2 * a + 5) * P.e + a + 1 with he₁
  set ω := L W.n ^ a with eω
  have cor := view_corners hJ hV
  obtain ⟨b1, s, b2, b3, b4, b5, b6⟩ := hP b W J u D ω κ cφ cρ (many W.n a) fin V src i₀ hW hJ one (le_many _ _) hV
  obtain ⟨t1, t2⟩ := terms_spec (n := W.n) (m := 2 * L W.n) (V := V) cor (fun j => (hV.term j).1) (c := L W.n ^ e₂) (fun j τ h => (hC b W J u D κ cφ cρ fin τ hW hJ ((hV.term j).2.2 τ h)).1) V.all.val [] .nil (by simp)
  rw [List.nil_append] at t1
  have pu : P.unit (many W.n a) ω ≤ L W.n ^ e₁ := unit_pow P (lg_many _ _) le_rfl
  have few : V.all.val.length ≤ V.psi := by
    have := List.sum_le_sum (l := V.all.val) (f := fun _ => 1) (g := fun j => (((V.term j).val.map TermView.count).getD 0)) fun j hj => by
      obtain ⟨τ, h⟩ := Option.ne_none_iff_exists'.1 ((hV.term j).2.1.1 hj)
      rw [h]; exact count_pos τ
    simpa [GView.psi] using this
  -- powers
  have w3 : ω * ω * ω = L W.n ^ (3 * a) := by rw [eω, ← pow_add, ← pow_add]; congr 1; ring
  have p1 : ω ≤ L W.n ^ (3 * a) := pow_le_pow_right₀ (by omega) (by omega)
  have E : ∀ {x}, x ≤ L W.n ^ e₁ * L W.n ^ e₂ * L W.n ^ (3 * a) * L W.n ^ 4 → x ≤ L W.n ^ (e₁ + e₂ + 3 * a + 4) := fun h => by rw [pow_add, pow_add, pow_add]; exact h
  set A := L W.n ^ e₁ with eA
  set B := L W.n ^ e₂ with eB
  set Q := L W.n ^ (3 * a) with eQ
  have A1 : 1 ≤ A := Text.one_le_pow _ _
  have B1 : 1 ≤ B := Text.one_le_pow _ _
  have Q1 : 1 ≤ Q := Text.one_le_pow _ _
  set l := L W.n with el
  have l4 : 216 * l ≤ l ^ 4 := by
    calc 216 * l = 6 ^ 3 * l := by norm_num
      _ ≤ l ^ 3 * l := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left L6 3)
      _ = _ := by ring
  have X : ∀ x y z w : ℕ, x ≤ A → y ≤ B → z ≤ Q → w ≤ l ^ 4 → x * y * z * w ≤ A * B * Q * l ^ 4 := fun x y z w h1 h2 h3 h4 => Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4
  have hl : l ≤ l ^ 4 := by omega
  intro r
  refine ⟨?_, fun j τ h => t1 j ((hV.term j).2.1.2 (by rw [h]; simp)) τ h, s, b2, ?_, b4, ?_, ?_⟩
  · have rc : r.cost = (blockT W.n (2 * l) (lg W.n) V).cost + (V.all.cost + ((termsT W.n (2 * l) V V.all.val .nil).cost + 0)) := rfl
    have ps : (V.all.val.map fun j => (((V.term j).val.map TermView.count).getD 0)).sum = V.psi := rfl
    rw [ps] at t2
    have a2 := hV.all.2
    have c1 : r.cost ≤ (4 * ω + 2 * l + 7) * (1 + V.psi) + ω * (1 + V.psi) + (ω + 2 * l + 2) * V.psi + B * V.psi + 1 := by
      have m1 := Nat.mul_le_mul_left ω (show 1 + V.all.val.length ≤ 1 + V.psi by omega)
      have m2 := Nat.mul_le_mul_right (ω + 2 * l + 2) few
      rw [Nat.mul_comm V.psi] at m2
      rw [rc]; omega
    refine c1.trans (le_trans (b := (6 * ω + 4 * l + 10 + B) * (1 + V.psi)) ?_ (Nat.mul_le_mul_right _ (E ?_)))
    · generalize V.psi = p
      have : (6 * ω + 4 * l + 10 + B) * (1 + p) = (4 * ω + 2 * l + 7) * (1 + p) + ω * (1 + p) + (ω + 2 * l + 2) * p + B * p + 1 + (ω + 2 * l + B + 2 + p) := by ring
      omega
    · have x4 := X 1 B ω (30 * l) A1 le_rfl p1 (by omega)
      have g0 : 1 ≤ B * ω := Nat.mul_pos (by omega) (by omega)
      have g1 : ω ≤ B * ω := Nat.le_mul_of_pos_left _ (by omega)
      have g2 : B ≤ B * ω := Nat.le_mul_of_pos_right _ (by omega)
      have g3 : B * ω ≤ B * ω * l := Nat.le_mul_of_pos_right _ (by omega)
      have g4 : l ≤ B * ω * l := Nat.le_mul_of_pos_left _ (by omega)
      have g5 : 1 * B * ω * (30 * l) = 30 * (B * ω * l) := by ring
      omega
  · have lp : P.unit (many W.n a) ω + listPrice ω (2 * l) ≤ L W.n ^ (e₁ + e₂ + 3 * a + 4) := E (by
      have x1 := X A 1 Q (60 * l) le_rfl B1 le_rfl (by omega)
      have w2 : ω * ω ≤ Q := by rw [← w3]; exact Nat.le_mul_of_pos_right _ (by omega)
      have h0 : listPrice ω (2 * l) = ω + (2 * Q + ω * ω * (2 * l + 3) + 1) := by
        unfold listPrice; rw [← w3]; ring
      have h1 := Nat.mul_le_mul_right (2 * l + 3) w2
      have h2 : Q * (2 * l + 3) = 2 * (Q * l) + 3 * Q := by ring
      have h3 : Q ≤ Q * l := Nat.le_mul_of_pos_right _ (by omega)
      have h4 : Q * l ≤ A * (Q * l) := Nat.le_mul_of_pos_left _ (by omega)
      have h5 : A ≤ A * (Q * l) := Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by omega))
      have h6 : A * 1 * Q * (60 * l) = 60 * (A * (Q * l)) := by ring
      omega)
    have g := b3.dearer lp
    rw [w3] at g
    exact g
  · exact b5.trans (psi_many hW hJ hV)
  · refine b6.trans (Nat.mul_le_mul_right _ (E ?_))
    have x1 := X 1 1 ω 2 A1 B1 p1 (by omega)
    omega

end RangeLIS.Short
