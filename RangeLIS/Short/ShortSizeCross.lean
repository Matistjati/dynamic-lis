import RangeLIS.Short.ShortSizeCalc
import RangeLIS.Short.CrossMain

/-!
# Short proof, sizes 17: the crossing unit

**Paper:** `sec:limits`, with `sec:sizes`.

**`cross_num`**: the cells with their boxes, pivots, rows and sizes, and in each cell the low calculation, or for each layer the two leg calculations with their numbers of events.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L)

variable {W : Truth} {E : Env} {r : Life} {k h e M b : ℕ} {B Lw : SMaker}

def layerNum (NumB : ℕ → B.State → Prop) (M : ℕ) (l : LayerSt B) : Prop := (l.ps.size ≤ M ∧ ∀ p ∈ l.ps, pIn M p) ∧ chairIn NumB M l.fst ∧ chairIn NumB M l.snd

/-- **The state of a crossing unit.** -/
def crossNum (NumB : ℕ → B.State → Prop) (NumL : ℕ → Lw.State → Prop) (M : ℕ) (s : CrossState B Lw) : Prop :=
  crossIn M s ∧ ∀ y ∈ s.cells, (∀ x, y.body = .inl x → chairIn NumL M x) ∧ ∀ ls, y.body = .inr ls → ls.length ≤ M ∧ ∀ l ∈ ls, layerNum NumB M l

/-- The lives of a crossing unit, as in `CrossClaims`. -/
def InCross (h : ℕ) (W : Truth) (r : Life) : Prop := r.G.src = [] ∧ (r.G.I.d < r.G.mid ∧ r.G.mid ≤ r.G.I.e) ∧ r.G.x = sizeOf r.G.N.S r.G.Z.length ∧ InUnit h W r

theorem count_small {C : ℕ} {c : Cell} (hc : cellIn C c) : c.count ≤ 1 + C * C := by
  unfold Cell.count
  cases q : c.layers with
  | none => simp only; omega
  | some ls =>
    obtain ⟨h1, h2⟩ := hc.2.1 ls q
    have s := List.sum_le_card_nsmul (ls.map List.length) C fun x hx => by
      obtain ⟨ps, hp, rfl⟩ := List.mem_map.1 hx
      exact (h2 ps hp).1
    rw [List.length_map, smul_eq_mul] at s
    have := Nat.mul_le_mul_right C h1
    simp only; omega

/-- **Crossing units.** -/
theorem cross_num {cells : Given → Steps (List Cell)} (H : CellsOk cells) (b : ℕ) : ∃ e₀, (∀ n H' h (B Lw : SMaker), 2 ≤ n → GNew (crossOf cells B Lw) ⟨b, n, H'⟩ (InCross h) e₀) ∧ ∀ n H' h a K e (B Lw : SMaker) (NumB : ℕ → B.State → Prop) (NumL : ℕ → Lw.State → Prop), 2 ≤ n → 1 ≤ K → e₀ ≤ e →
    LegClaims ⟨b, n, H'⟩ (L n ^ a) K h B → LowClaims ⟨b, n, H'⟩ (L n ^ a) K h Lw → SNum B ⟨b, n, H'⟩ (InUnit h) e NumB → SNum Lw ⟨b, n, H'⟩ (InLow h) e NumL →
      GNum (crossOf cells B Lw) ⟨b, n, H'⟩ (InCross h) e (crossNum NumB NumL) := by
  obtain ⟨c, c4, hc⟩ := given_poly b
  obtain ⟨a₁, h1⟩ := H b
  obtain ⟨c', -, hc'⟩ := nums_poly b
  -- the cells, with the smaller bound `C`
  have cellsAt : ∀ n H' h e, 2 ≤ n → 2 * (c + 3 * a₁) + 1 ≤ e → ∀ W r, r.Ok W ⟨b, n, H'⟩ → Drawn W → InCross h W r → Tame W r.G → ∀ M, base W ⟨b, n, H'⟩ r ^ e ≤ M →
      (∀ q ∈ (cells r.G).val, q.Ok W r (L W.n ^ a₁) ∧ cellIn M q ∧ q.count ≤ M) ∧ (cells r.G).val.length ≤ M := fun n H' h e n2 he W r ok dr U T M hM => by
    have en : W.n = n := ok.size
    subst en
    obtain ⟨d1, -, d3, -⟩ := h1 _ W r ok n2 ⟨U.1, U.2.1, U.2.2.1, U.2.2.2.1⟩
    obtain ⟨y, hy⟩ : ∃ y, y = base W ⟨b, W.n, H'⟩ r := ⟨_, rfl⟩
    have y2 : 2 ≤ y := by rw [hy]; exact two_base
    obtain ⟨C, hC⟩ : ∃ C, C = y ^ (c + 3 * a₁) := ⟨_, rfl⟩
    obtain ⟨⟨g, g5, -⟩, -⟩ := hc _ W r rfl ok dr T C (by rw [hC, ← hy]; exact Nat.pow_le_pow_right (by omega) (by omega))
    have lb : L W.n ^ a₁ ≤ C := by
      have := (hc' W.n y (by omega) (by rw [hy]; unfold base; omega)).2.2.2.2.2.2
      rw [hC, pow_add]
      calc L W.n ^ a₁ ≤ (y ^ 3) ^ a₁ := Nat.pow_le_pow_left this _
        _ = y ^ (3 * a₁) := (pow_mul _ _ _).symm
        _ ≤ _ := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
    have CM : 2 * (C * C) ≤ M := by
      refine le_trans ?_ (base_up he hM)
      rw [← hy, pow_succ, Nat.mul_comm (y ^ _), two_mul (c + 3 * a₁), pow_add, ← hC]
      exact Nat.mul_le_mul_right _ y2
    have C1 : C ≤ C * C := Nat.le_mul_self C
    have g1 : 1 ≤ r.G.N.g := by have := ok.nums.2.g16; omega
    refine ⟨fun q hq => ⟨d1 q hq, cell_in ok.truth ok.right.place (g.1.1.trans (by omega)) g1 (by omega) (by omega) (d1 q hq), ?_⟩, by omega⟩
    have := count_small (cell_in ok.truth ok.right.place g.1.1 g1 g5 lb (d1 q hq))
    omega
  refine ⟨2 * (c + 3 * a₁) + 1, fun n H' h B Lw n2 W r ok dr U T M hM => ⟨fun k hk j hj => ?_, fun k c hc j hj => ?_⟩, fun n H' h a K e B Lw NumB NumL n2 K1 he hB hL nB nL W r ok dr U T M hM k hk => ?_⟩
  · rw [cross_play ok.right] at hj
    have hj : j ∈ ((stAt B Lw cells W r k).named fun _ => true).val := hj
    rw [named_val] at hj
    have := List.mem_range.1 (List.mem_filter.1 hj).1
    rw [st_size] at this
    have := (cellsAt _ _ h _ n2 le_rfl W r ok dr U T M hM).2
    omega
  · have : ((crossOf cells B Lw).act (r.gplay (crossOf cells B Lw) k) c.1 c.2).val.2 = [] := rfl
    rw [this] at hj; exact absurd hj List.not_mem_nil
  · have Z := cellsAt _ _ h _ n2 he W r ok dr U T M hM
    have en : W.n = n := ok.size
    subst en
    rw [cross_play ok.right]
    have St : Station' W ⟨b, W.n, H'⟩ h (L W.n ^ a) (L W.n ^ a) K B Lw r := ⟨ok, U.1, U.2.1, U.2.2.1, U.2.2.2, hB, hL, L_pos _ _, L_pos _ _, K1⟩
    obtain ⟨⟨g, -, -⟩, -⟩ := hc _ W r rfl ok dr T M (base_up (by omega) hM)
    have lab := ok.right.place.labels
    have mem : ∀ y ∈ ((cells r.G).val.map (cellAt B Lw W r k)).toArray, ∃ q ∈ (cells r.G).val, y = cellAt B Lw W r k q := fun y hy => by
      rw [List.mem_toArray] at hy
      obtain ⟨q, hq, e⟩ := List.mem_map.1 hy
      exact ⟨q, hq, e.symm⟩
    refine ⟨⟨g, by simpa using Z.2, fun y hy => ?_⟩, fun y hy => ?_⟩
    · obtain ⟨q, hq, rfl⟩ := mem y hy
      exact ⟨(Z.1 q hq).2.1, (Z.1 q hq).2.2⟩
    · obtain ⟨q, hq, rfl⟩ := mem y hy
      obtain ⟨qo, qi, -⟩ := Z.1 q hq
      have bx := qo.inBox
      have b2 := bx.lo; have b3 := bx.x; have b4 := bx.mid; have b5 := bx.c; have b6 := bx.hi
      have mid : 0 ≤ q.box.C₀ ∧ q.box.C₀ ≤ (W.n : ℤ) := by omega
      cases ly : q.layers with
      | none =>
        have eb : (cellAt B Lw W r k q).body = .inl (chairAt Lw W r (lowG r.G q.box) k) := by unfold cellAt; rw [ly]
        refine ⟨fun x hx => ?_, fun ls hx => by rw [eb] at hx; cases hx⟩
        rw [eb] at hx; cases hx
        exact chair_in hc rfl nL (by omega) c4 (sits_low St bx (qo.low ly).2) dr ⟨le_rfl, by show (0 : ℤ) + ((0 : ℕ) : ℤ) ≤ _; omega, T.size, mid⟩ hM hk
      | some ls =>
        have eb : (cellAt B Lw W r k q).body = .inr (ls.map (layerAt' B W r q.box k)) := by unfold cellAt; rw [ly]
        refine ⟨fun x hx => (by rw [eb] at hx; cases hx), fun ls' hx => ?_⟩
        rw [eb] at hx
        obtain rfl := Sum.inr.inj hx
        obtain ⟨i1, i2⟩ := qi.2.1 ls ly
        refine ⟨by rw [List.length_map]; exact i1, fun l hl => ?_⟩
        obtain ⟨ps, hp, rfl⟩ := List.mem_map.1 hl
        obtain ⟨p1, p2, p3, p4⟩ := qo.pivots ls ly ps hp
        have s1 := sits_fst St bx p1 p2 p3 p4
        have s2 := sits_snd St bx p1 p2 p3 p4
        have l1 := src_small (s1.life 0).right
        have l2 := src_small (s2.life 0).right
        refine ⟨⟨by simpa [layerAt'] using (i2 ps hp).1, fun p h => (i2 ps hp).2 p (by simpa [layerAt'] using h)⟩, ?_, ?_⟩
        · exact chair_in hc rfl nB (by omega) c4 s1 dr ⟨by show (0 : ℤ) ≤ 1; omega, by show (1 : ℤ) + _ ≤ _; have : ((fstG r.G q.box ps).src.length : ℤ) ≤ W.n + 1 := l1; omega, T.size, mid⟩ hM hk
        · exact chair_in hc rfl nB (by omega) c4 s2 dr ⟨by show (0 : ℤ) ≤ 1; omega, by show (1 : ℤ) + _ ≤ _; have : ((sndG r.G q.box ps).src.length : ℤ) ≤ W.n + 1 := l2; omega, T.size, mid⟩ hM hk

end RangeLIS.Short
