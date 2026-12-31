import RangeLIS.Short.AdvanceInv
import RangeLIS.Short.ShortSizeKitScore

/-!
# Short proof: the cold start of one term, as a record

**Paper:** `lem:cold-desk`: "after `≲ 1 + m_*` time" for an ordinary term, "`≲ 1 + m_* + W`" for a layer; for all layers of the term together `≲ 1 + size + points`.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Steps
open RangeLIS.Curve hiding Term Place wide
open RangeLIS.BelowHalf.Meet (Mat)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L)
open DynLIS.CubeOuter (Price lg)

/-- One program for each layer. -/
theorem layers_all {P : LayerView → LRec → Prop} {g : LayerView → Steps LRec} {c m : ℕ} : ∀ ls : List LayerView, (∀ l ∈ ls, P l (g l).val ∧ (g l).cost ≤ c * (1 + m + l.ps.size)) →
    List.Forall₂ P ls (traverseL g ls).val ∧ (traverseL g ls).cost ≤ c * (ls.length * (1 + m) + (ls.map fun l => l.ps.size).sum) + 2 * ls.length + 1
  | [], _ => ⟨by simp [traverseL], by simp [traverseL]⟩
  | l :: ls, h => by
    obtain ⟨a, b⟩ := h l List.mem_cons_self
    obtain ⟨i1, i2⟩ := layers_all ls fun l' hl => h l' (List.mem_cons_of_mem _ hl)
    simp only [traverseL, val_bind, cost_bind, val_pure, cost_pure, cost_tick, List.length_cons, List.map_cons, List.sum_cons]
    refine ⟨.cons a i1, ?_⟩
    have : c * ((ls.length + 1) * (1 + m) + (l.ps.size + (ls.map fun l => l.ps.size).sum)) = c * (1 + m + l.ps.size) + c * (ls.length * (1 + m) + (ls.map fun l => l.ps.size).sum) := by ring
    omega

/-- The cells of a new layer are empty, also without pivots. -/
theorem coldL_sz (d : ℕ) (t : Pass.Term) (i₀ i₁ : ℤ) (es : List ℤ) (f : Entry) (l : LayerView) : let R := (coldLRecT d t i₀ i₁ es f l).val
    (R.one.i₀ = i₀ ∧ R.one.d = d ∧ R.one.got = .nil) ∧ (R.two.i₀ = i₀ ∧ R.two.d = d ∧ R.two.got = .nil) := by
  unfold coldLRecT
  simp only [val_bind, val_ite]
  split_ifs <;> exact ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

set_option maxHeartbeats 1000000 in
/-- **The record of a new term.**  `a`: the exponent of the reads of the view, `γ` that of the profiles. -/
theorem rec_cold (a γ : ℕ) : ∃ e', ∀ (b : ℕ) (W : Truth) (J : Place) (s : ASt) (f u D κ cφ cρ K cl : ℕ) (fin : Prop) (τ : TermView) (F : Mat), W.Ok b → J.Ok W → τ.Good W J u D (L W.n ^ a) κ cφ cρ fin → Fresh W J u τ →
    s.C.i₁ - s.C.fst (f - 1) ≤ W.n → s.C.i₁ - s.C.fst (f - 1) < 2 ^ s.d → s.d ≤ 2 * L W.n →
    Profiles (s.C.fst (f - 1)) s.C.i₁ τ.box.X₀ τ.box.X₁ (Om W.n) F → (s.norm (f - 1) τ.box.X₀).Reads (full (s.C.fst (f - 1)) s.C.i₁ τ.box.X₀ τ.box.X₁) F (L W.n ^ γ) → e' ≤ K →
    8 ≤ W.n → (∀ i, F i τ.box.X₀ = 0) → s.C.fst (f - 1) ≤ s.C.i₁ → 8 * big4 W.n + W.n + 2 * L W.n + 2 ≤ cl →
    let r := coldRecT s f τ
    RecOk W.n (L W.n ^ K) cl W J (s.C.fst (f - 1)) s.C.i₁ u (fun _ => u) (fun _ => F) τ r.val ∧ r.cost ≤ L W.n ^ e' * (1 + τ.size + τ.points) := by
  obtain ⟨P, h₁⟩ := cel_ord
  obtain ⟨E, hE⟩ : ∃ E, E = a + γ := ⟨_, rfl⟩
  obtain ⟨e₂, h₂⟩ := layer_cold E
  set x := P.c + P.e + E + 1 with ex
  refine ⟨x + e₂ + a + 3, fun b W J s f u D κ cφ cρ K cl fin τ F hW hJ h hf hi hd hD hF hr' hK n8 F0 h01' hcl => ?_⟩
  have L6 := Text.six_le W.n
  have up₁ : L W.n ^ a ≤ L W.n ^ E := Text.pow_mono _ (by omega)
  have hr := hr'.mono (show L W.n ^ γ ≤ L W.n ^ E from Text.pow_mono _ (by omega))
  obtain ⟨hS, hm⟩ := span_ok hW hJ h hf
  obtain ⟨z1, z2⟩ := pts_ok (I := J) (u := u) hW
  obtain ⟨r1, r2, r3⟩ := place_range hJ
  have hΩ : 1 ≤ Om W.n := by have := Om_wide W.n; omega
  have hs := h.size.1
  have pu : P.unit W.n (L W.n ^ E) ≤ L W.n ^ x := Text.unit_le P (Text.lg_le_L W.n) le_rfl
  have A1 : 1 ≤ L W.n ^ x := Nat.one_le_pow _ _ (by omega)
  have B1 : 1 ≤ L W.n ^ e₂ := Nat.one_le_pow _ _ (by omega)
  have C1 : 1 ≤ L W.n ^ a := Nat.one_le_pow _ _ (by omega)
  have eK : L W.n ^ (x + e₂ + a + 3) = L W.n ^ x * L W.n ^ e₂ * L W.n ^ a * (L W.n * L W.n * L W.n) := by rw [pow_add, pow_add, pow_add]; ring
  have uK : L W.n ^ (x + e₂ + a + 3) ≤ L W.n ^ K := Text.pow_mono _ hK
  have L3 : 36 * L W.n ≤ L W.n * L W.n * L W.n := by nlinarith
  set A := L W.n ^ x
  set B := L W.n ^ e₂
  set C' := L W.n ^ a
  have ab : A ≤ A * B * C' ∧ B * C' ≤ A * B * C' ∧ B ≤ B * C' ∧ 1 ≤ A * B * C' := by
    have p1 : 1 ≤ B * C' := Nat.mul_pos B1 C1
    refine ⟨by rw [mul_assoc]; exact Nat.le_mul_of_pos_right _ p1, by rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ A1, Nat.le_mul_of_pos_right _ C1, by rw [mul_assoc]; exact Nat.mul_pos A1 p1⟩
  have big : ∀ q, q ≤ 36 * L W.n → A * B * C' * q ≤ L W.n ^ (x + e₂ + a + 3) := fun q hq => by rw [eK]; exact Nat.mul_le_mul_left _ (hq.trans L3)
  have big6 := big (6 * L W.n) (by omega)
  have sum6 : A * B * C' + 5 * L W.n ≤ A * B * C' * (6 * L W.n) := by nlinarith [ab.2.2.2]
  obtain ⟨w1, w2, w3, w4, w5, -, w6⟩ := hS
  -- the sizes
  obtain ⟨y1, y2, -⟩ := big4_ge n8
  have few := few_pts hW hJ u
  have bx := h.box
  have h01 := bx.1.x₀
  have h02 := bx.1.c₀
  have h03 := bx.1.c₁
  have ends : (|τ.box.X₀| ≤ (big4 W.n : ℤ) ∧ |τ.box.X₁| ≤ (big4 W.n : ℤ)) ∧ |τ.box.C₀| ≤ (big4 W.n : ℤ) ∧ |τ.box.C₁| ≤ (big4 W.n : ℤ) := ⟨⟨by rw [abs_le]; omega, by rw [abs_le]; omega⟩, by rw [abs_le]; omega, by rw [abs_le]; omega⟩
  have bF : ∀ i p, s.C.fst (f - 1) ≤ i → i ≤ s.C.i₁ → τ.box.X₀ ≤ p → p ≤ τ.box.X₁ → |F i p| ≤ (big4 W.n : ℤ) := fun i p a b c d => norm_abs n8 hF F0 (by omega) a b c d
  intro r
  cases eb : τ.body with
  | ord m =>
    obtain ⟨⟨k1, k2⟩, k3, k4⟩ := h₁ W.n (L W.n ^ E) s.d (big4 W.n) (ptsOf W J u) J.a J.b (Om W.n) τ.box (s.C.fst (f - 1)) s.C.i₁ τ.rows F (s.norm (f - 1) τ.box.X₀) m.old z1 z2 r1 hΩ w1 w3 w2 w4 w5 hd hi w6 hF hr ((h.ord m eb).old.mono up₁) y1 ends bF fun x z f => by
      obtain ⟨⟨a, b⟩, c, d⟩ := feas_full.1 f
      exact transfer_abs n8 few (by omega) (by omega)
    have er : r = (do let K ← coldCelT s.d τ.box (s.C.fst (f - 1)) s.C.i₁ τ.rows (s.norm (f - 1) τ.box.X₀) m.old
                      return .ord K) := by simp only [r, coldRecT, eb]
    rw [er]
    simp only [val_bind, val_pure, cost_bind, cost_pure, add_zero]
    obtain ⟨g1, g2⟩ := k3 (L W.n ^ K) (by omega)
    refine ⟨⟨?_, fun i i1 i2 => ?_, ?_⟩, ?_⟩
    · unfold TRec.Fits; rw [eb]; exact ⟨⟨g1.later (by omega), k1⟩, by rw [k1, abs_le]; omega, by rw [k2]; omega, (g1.later (by omega)).small⟩
    · unfold TRec.At; rw [eb]; exact (g2 i i1 i2).later (by omega)
    · unfold TRec.Cols; rw [eb]; trivial
    · exact k4.trans (Nat.mul_le_mul (by omega) (by omega))
  | high ls =>
    obtain ⟨-, l1, l2, good, -, -⟩ := h.high ls eb
    obtain ⟨⟨x0, x', x1, c0, c1⟩, cc⟩ := h.box
    set m := (coldSpan (ptsOf W J u) τ.box).length
    obtain ⟨e1, e2⟩ := edgesOf_spec (Z := ptsOf W J u) (t := τ.box) z1 z2 (span_few z2 w5) w1 w4 w6
    have step : ∀ l ∈ ls, (LRec.Sz (coldLRecT s.d τ.box (s.C.fst (f - 1)) s.C.i₁ (edgesOf τ.rows).val (s.norm (f - 1) τ.box.X₀) l).val cl s.C.i₁ ∧ (1 ≤ l.ps.size → LRec.Fits (coldLRecT s.d τ.box (s.C.fst (f - 1)) s.C.i₁ (edgesOf τ.rows).val (s.norm (f - 1) τ.box.X₀) l).val W.n (L W.n ^ K) cl τ.box l.W (s.C.fst (f - 1)) s.C.i₁ ∧
          (∀ i, s.C.fst (f - 1) ≤ i → i ≤ s.C.i₁ → LRec.At (coldLRecT s.d τ.box (s.C.fst (f - 1)) s.C.i₁ (edgesOf τ.rows).val (s.norm (f - 1) τ.box.X₀) l).val (L W.n ^ K) cl τ.box l.W i (F i) (l.at_ W J u).fl (l.at_ W J u).sl) ∧
          LRec.Cols (coldLRecT s.d τ.box (s.C.fst (f - 1)) s.C.i₁ (edgesOf τ.rows).val (s.norm (f - 1) τ.box.X₀) l).val (L W.n ^ K) τ.box l.W (l.at_ W J u).fl (l.at_ W J u).sl)) ∧
        (coldLRecT s.d τ.box (s.C.fst (f - 1)) s.C.i₁ (edgesOf τ.rows).val (s.norm (f - 1) τ.box.X₀) l).cost ≤ B * (1 + m + l.ps.size) := fun l hl => by
      have g := good l hl
      have sm := layer_small g (by omega) (by omega) (by omega)
      obtain ⟨n1, n2⟩ := h₂ W.n s.d (big4 W.n) (ptsOf W J u) J.a J.b (Om W.n) τ.box (s.C.fst (f - 1)) s.C.i₁ τ.rows F (s.norm (f - 1) τ.box.X₀) l z1 z2 r1 hΩ w1 w3 w2 w4 w5 hd hi w6 hF hr (by unfold LayerView.W; omega) g.marks
        (fun p p1 p2 => by have := g.inside p p1 p2; omega) (g.fst.old.mono up₁) (g.snd.old.mono up₁) y1 y2 ends bF
        (fun x p f => by obtain ⟨⟨a, b⟩, c, d⟩ := feas_full.1 f; have := g.inside p c d; exact first_abs n8 few (by omega) (by omega))
        (fun p z f => by obtain ⟨⟨a, b⟩, c, d⟩ := feas_full.1 f; have := g.inside p a b; exact second_abs n8 few (by omega) (by omega))
      refine ⟨⟨(coldL_sz _ _ _ _ _ _ _).imp (fun q => ⟨by rw [q.1, abs_le]; omega, by rw [q.2.1]; omega, by rw [q.2.2]; trivial⟩) fun q => ⟨by rw [q.1, abs_le]; omega, by rw [q.2.1]; omega, by rw [q.2.2]; trivial⟩, fun w => ?_⟩, n2⟩
      obtain ⟨n3, n4⟩ := n1 w
      obtain ⟨n5, n6⟩ := n3 (L W.n ^ K) (by omega)
      have le : L W.n ^ e₂ ≤ L W.n ^ K := Text.pow_mono _ (by omega)
      have up : 4 * (2 * big4 W.n) ≤ cl := by omega
      exact ⟨⟨⟨n5.one.1.later up, n5.one.2⟩, n5.two.1.later up, n5.two.2⟩, fun i i1 i2 => ⟨(n6 i i1 i2).1.later up, (n6 i i1 i2).2.later up⟩, fun x hx => ⟨(n4 x hx).1.dear le, (n4 x hx).2.dear le⟩⟩
    obtain ⟨t1, t2⟩ := layers_all (P := fun l R => LRec.Sz R cl s.C.i₁ ∧ (1 ≤ l.ps.size → LRec.Fits R W.n (L W.n ^ K) cl τ.box l.W (s.C.fst (f - 1)) s.C.i₁ ∧ (∀ i, s.C.fst (f - 1) ≤ i → i ≤ s.C.i₁ → LRec.At R (L W.n ^ K) cl τ.box l.W i (F i) (l.at_ W J u).fl (l.at_ W J u).sl) ∧
        LRec.Cols R (L W.n ^ K) τ.box l.W (l.at_ W J u).fl (l.at_ W J u).sl)) (g := coldLRecT s.d τ.box (s.C.fst (f - 1)) s.C.i₁ (edgesOf τ.rows).val (s.norm (f - 1) τ.box.X₀)) ls step
    have er : r = (do let es ← edgesOf τ.rows
                      let Rs ← traverseL (coldLRecT s.d τ.box (s.C.fst (f - 1)) s.C.i₁ es (s.norm (f - 1) τ.box.X₀)) ls
                      return .high Rs) := by simp only [r, coldRecT, eb]
    rw [er]
    simp only [val_bind, val_pure, cost_bind, cost_pure, add_zero]
    refine ⟨⟨?_, fun i i1 i2 => ?_, ?_⟩, ?_⟩
    · unfold TRec.Fits; rw [eb]; exact t1.imp fun _ _ q => ⟨q.1, fun w => (q.2 w).1⟩
    · unfold TRec.At; rw [eb]; exact t1.imp fun _ _ q w => (q.2 w).2.1 i i1 i2
    · unfold TRec.Cols; rw [eb]; exact t1.imp fun _ _ q w => (q.2 w).2.2
    · have hc : 1 + (ls.map fun l => l.ps.size).sum ≤ τ.size := by unfold TermView.count at hs; rw [eb] at hs; exact hs
      set Y := (ls.map fun l => l.ps.size).sum
      set N := 1 + τ.size + τ.points
      have q1 : ls.length * (1 + m) + Y ≤ C' * N := by
        calc ls.length * (1 + m) + Y ≤ C' * (1 + m) + C' * Y := Nat.add_le_add (Nat.mul_le_mul_right _ l2) (Nat.le_mul_of_pos_left _ C1)
          _ = C' * (1 + m + Y) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
      have q2 : B * (ls.length * (1 + m) + Y) ≤ B * C' * N := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ q1
      have q3 : B * C' * N ≤ A * B * C' * N := Nat.mul_le_mul_right _ ab.2.1
      have q4 : N ≤ A * B * C' * N := Nat.le_mul_of_pos_left _ ab.2.2.2
      have q5 : ls.length ≤ A * B * C' * N := by
        calc ls.length ≤ C' * 1 := by omega
          _ ≤ (A * B * C') * N := Nat.mul_le_mul (by have := ab.2.1; have := Nat.le_mul_of_pos_left C' B1; omega) (by omega)
      calc _ ≤ 6 * (A * B * C' * N) := by omega
        _ = A * B * C' * 6 * N := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (big 6 (by omega))

end RangeLIS.Short
