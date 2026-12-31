import RangeLIS.Short.CrossRun
import RangeLIS.Short.CellsCost

/-!
# Short proof: a crossing unit satisfies its contract

**Paper:** lem:units (d): "The birth of a crossing unit costs `≲ m + S²`", `sec:sizes`.

`cross_birth`: the birth with the weights of all terms; **`cross_ok'`**: `CrossOk (crossOf cells)` from `CellsOk cells`; **`cross_done`**: `CrossOk (crossOf cells)` for the program `cells`.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open Steps
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L six_le one_le_pow pow_mono const_le)
open Pass (Term)

variable {W : Truth} {r : Life} {E : Env} {B Lw : SMaker} {cells : Given → Steps (List Cell)} {h k ω₁ ω₂ K ω ωc K' : ℕ} {c : Cell} {ps : List PaperText.Below.Pt}

/-- `1 + m + S²`. -/
def born (r : Life) : ℕ := 1 + r.G.Z.length + r.G.N.S ^ 2

theorem layerT_cost (B : SMaker) (G : Given) (t : Term) (ps : List PaperText.Below.Pt) :
    (layerT B (lowG G t) ps).cost = (B.birth (sndG G t ps)).cost + (B.birth (fstG G t ps)).cost + ((lowG G t).Z.length + 3 * ps.length + 4) := by
  unfold layerT fstG sndG chairT
  simp only [cost_bind, cost_pure, val_bind, val_pure, val_mapL, cost_mapL, cost_toArrayL, (Curve.revT_spec _ _).1, (Curve.revT_spec _ _).2, (Curve.Low.turnPts_spec _ _ _ _).1, (Curve.Low.turnPts_spec _ _ _ _).2, List.append_nil, List.length_reverse]
  have e : ∀ a b z p : ℕ, a = b → a + 0 + (z + 1 + (p + 1 + (p + 1 + (b + 0 + (p + 1 + 0))))) = a + b + (z + 3 * p + 4) := fun a b z p _ => by omega
  generalize (B.birth _).cost = x
  generalize hy : (B.birth _).cost = y
  have hy' := hy
  show _ = x + (B.birth ({ lowG G t with
    I := ⟨!G.I.g, G.sd.X - G.I.b, G.sd.X - G.I.a, G.sd.n - t.C₁, G.sd.n - t.X₀, G.I.D₀⟩
    Z := ((lowG G t).Z.map (PaperText.Below.turnPt G.sd.X G.sd.n)).reverse
    src := ps.reverse.map fun p => ((G.sd.X : ℤ) - p.1, (G.sd.n : ℤ) - p.2)
    i₀ := 1 } : Given)).cost + _
  rw [← hy]
  have : ∀ y x z p : ℕ, x + 0 + (z + 1 + (p + 1 + (p + 1 + (y + 0 + (p + 1 + 0))))) = x + y + (z + 3 * p + 4) := fun y x z p => by omega
  first | exact this _ _ _ _ | omega

section
variable (H : Station' W E h ω₁ ω₂ K B Lw r) (hc : c.Ok W r ωc)
include H

theorem born_facts : r.G.N.S ≤ r.G.N.S ^ 2 ∧ 1 ≤ r.G.N.S ∧ r.G.N.g ^ 2 ≤ r.G.N.S ∧ r.G.N.g ≤ r.G.N.S ∧ r.G.N.S ^ 2 * r.G.x ≤ 2 * born r := by
  have U := unit_of H.ok H.size H.unit.1
  have z := H.ok.nums.2
  have g2 : r.G.N.g ^ 2 ≤ r.G.N.S := (Nat.le_mul_of_pos_left _ (Curve.Sample.bins_pos E.n)).trans z.bins
  have S2 : 0 < r.G.N.S ^ 2 := Nat.pow_pos U.S1
  refine ⟨by rw [pow_two]; exact Nat.le_mul_of_pos_left _ U.S1, U.S1, g2, le_trans (by rw [pow_two]; exact Nat.le_mul_of_pos_left _ U.g1) g2, ?_⟩
  rw [H.size]
  unfold sizeOf born
  rcases le_total 1 ((r.G.Z.length + r.G.N.S ^ 2 - 1) / r.G.N.S ^ 2) with q | q
  · rw [max_eq_right q]; have := Nat.mul_div_le (r.G.Z.length + r.G.N.S ^ 2 - 1) (r.G.N.S ^ 2); omega
  · rw [max_eq_left q]; omega

/-- The birth of a leg calculation. -/
theorem leg_birth {G : Given} (S : Sits W E (InUnit h) r G) (z : G.Z.length ≤ r.G.Z.length) : (B.birth G).cost ≤ K * (3 * born r) := by
  obtain ⟨s1, s2, s3, s4, s5⟩ := born_facts H
  have b := H.legs.birth W _ (S.life 0) (S.cond 0 (Nat.zero_le _))
  refine b.trans (Nat.mul_le_mul_left _ ?_)
  show 1 + G.Z.length + G.N.g * (G.src.length + 1) ≤ _
  have f := S.fits.few
  rw [S.fits.nums] at f ⊢
  have e : r.G.N.g * (G.src.length + 1) = r.G.N.g * G.src.length + r.G.N.g := by ring
  have e2 : 2 * r.G.N.g * G.src.length = 2 * (r.G.N.g * G.src.length) := by ring
  unfold born; omega

include hc

/-- The birth of one rectangle. -/
theorem cell_birth : (cellT B Lw r.G c).cost ≤ 20 * K * (ωc + 1) * born r := by
  have hb := hc.inBox
  obtain ⟨s1, s2, s3, s4, s5⟩ := born_facts H
  have K1 := H.one.2.2
  have z := low_len H hb
  have zb : r.G.Z.length + 1 ≤ born r := by unfold born; omega
  have Kb : born r ≤ K * born r := Nat.le_mul_of_pos_left _ K1
  have g0 : (cellGivenT r.G c.box).cost = r.G.Z.length + 1 := by simp [cellGivenT]
  unfold cellT
  cases l : c.layers with
  | none =>
    simp only [cost_bind, cellGivenT_val, g0, chairT, cost_pure]
    have S := sits_low H hb (hc.low l).2
    have b : (Lw.birth (lowG r.G c.box)).cost ≤ K * (3 * born r) := by
      refine (H.lows.birth W _ (S.life 0) (S.cond 0 (Nat.zero_le _))).trans (Nat.mul_le_mul_left _ ?_)
      show 1 + (lowG r.G c.box).Z.length + r.G.N.g ^ 2 * r.G.N.S * r.G.x ≤ _
      have : r.G.N.g ^ 2 * r.G.N.S * r.G.x ≤ r.G.N.S ^ 2 * r.G.x := Nat.mul_le_mul_right _ (by rw [pow_two r.G.N.S]; exact Nat.mul_le_mul_right _ s3)
      omega
    have e1 : K * (3 * born r) = 3 * (K * born r) := by ring
    calc _ ≤ 4 * (K * born r) := by omega
      _ ≤ 20 * (K * born r) * (ωc + 1) := by nlinarith [Nat.zero_le (K * born r * ωc)]
      _ = _ := by ring
  | some ls =>
    simp only [cost_bind, val_bind, cellGivenT_val, g0, cost_pure, mapS_cost, mapS_val, cost_tick, List.map_map]
    have one : ∀ x ∈ ls.map (fun ps => (layerT B (lowG r.G c.box) ps).cost), x ≤ 12 * (K * born r) := fun x hx => by
      obtain ⟨ps, hp, rfl⟩ := List.mem_map.1 hx
      obtain ⟨p1, p2, p3, p4⟩ := hc.pivots ls l ps hp
      have b1 := leg_birth H (sits_snd H hb p1 p2 p3 p4) z
      have b2 := leg_birth H (sits_fst H hb p1 p2 p3 p4) (by
        show ((lowG r.G c.box).Z.map _).reverse.length ≤ _
        rw [List.length_reverse, List.length_map]; exact z)
      rw [layerT_cost]
      have p5 : ps.length ≤ r.G.N.S := by
        have g1 := (unit_of H.ok H.size H.unit.1).g1
        calc ps.length = 1 * ps.length := (Nat.one_mul _).symm
          _ ≤ 2 * r.G.N.g * ps.length := Nat.mul_le_mul_right _ (by omega)
          _ ≤ _ := p1
      have e1 : K * (3 * born r) = 3 * (K * born r) := by ring
      have : (lowG r.G c.box).Z.length + 3 * ps.length + 4 ≤ 4 * born r := by unfold born; omega
      omega
    have s := List.sum_le_card_nsmul _ _ one
    rw [List.length_map, smul_eq_mul] at s
    have s := s.trans (Nat.mul_le_mul_right _ (hc.many ls l).2)
    have s6 : (ls.map ((fun x : LayerSt B => 1 + 0) ∘ fun ps => (layerT B (lowG r.G c.box) ps).val)).sum ≤ ωc := by
      have := (hc.many ls l).2
      simp [Function.comp_def]; omega
    have s7 : ωc ≤ ωc * (K * born r) := Nat.le_mul_of_pos_right _ (by omega)
    calc _ ≤ 13 * (ωc * (K * born r)) + 3 * (K * born r) := by
          have : ωc * (12 * (K * born r)) = 12 * (ωc * (K * born r)) := by ring
          simp only [Function.comp_def] at s6 ⊢
          omega
      _ ≤ 20 * (ωc * (K * born r)) + 20 * (K * born r) := by omega
      _ = _ := by ring
end

/-- The weight of a term (`Life.weight` as a function of the term). -/
def weightOf : Option TermView → ℕ
  | some τ => τ.size + τ.points
  | none => 1

/-- **The birth of a crossing unit**, with the weights of its terms. -/
theorem cross_birth (H : Station' W E h ω₁ ω₂ K B Lw r) (F : CrossFound cells W r ωc) : r.gbirth (crossOf cells B Lw) ≤ 40 * K * (ωc + 1) ^ 4 * born r := by
  have R := H.ok.right
  have K1 := H.one.2.2
  obtain ⟨s1, s2, -, -, -⟩ := born_facts H
  have b1 : ((crossOf cells B Lw).birth r.G).cost = (cells r.G).cost + (((cells r.G).val.map fun c => (cellT B Lw r.G c).cost).sum + 1 + ((cells r.G).val.length + 1)) := by
    simp only [crossOf, cost_bind, cost_pure, mapS_cost, mapS_val, cost_toArrayL, List.length_map]
    try omega
  have b2 := List.sum_le_card_nsmul ((cells r.G).val.map fun c => (cellT B Lw r.G c).cost) (20 * K * (ωc + 1) * born r) fun x hx => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
    exact cell_birth H (F.ok c hc)
  rw [List.length_map, smul_eq_mul] at b2
  have b2 := b2.trans (Nat.mul_le_mul_right _ F.len)
  have w : (((crossOf cells B Lw).view (r.gplay (crossOf cells B Lw) 0)).all.val.map (Life.weight ((crossOf cells B Lw).view (r.gplay (crossOf cells B Lw) 0)))).sum ≤ 4 * (ωc + 1) ^ 4 * born r + ωc * born r := by
    rw [cross_play R]
    show ((stAt B Lw cells W r 0).view.all.val.map fun j => weightOf ((stAt B Lw cells W r 0).view.term j).val).sum ≤ _
    rw [sum_names R weightOf]
    have s := cross_size H F (k := 0) r.G.Z.length le_rfl
    rw [sum_names R fun o => (o.map TermView.size).getD 0] at s
    have e : ((cells r.G).val.map fun c => (termAt B Lw W r 0 c).size + (termAt B Lw W r 0 c).points).sum = ((cells r.G).val.map fun c => (termAt B Lw W r 0 c).size).sum + ((cells r.G).val.map fun c => c.points).sum := List.sum_map_add
    refine (le_of_eq e).trans (Nat.add_le_add (le_trans s (Nat.mul_le_mul_left _ ?_)) (F.points.trans (Nat.mul_le_mul_left _ (by unfold born; omega))))
    have := Nat.div_le_self r.G.Z.length r.G.N.S
    unfold born; omega
  unfold Life.gbirth
  rw [b1]
  have b3 : (cells r.G).cost ≤ ωc * born r := F.cost.trans (Nat.mul_le_mul_left _ (by unfold born; omega))
  have b4 := F.len
  have b5 : 1 ≤ born r := by unfold born; omega
  set P := born r
  clear_value P
  set v := ωc + 1 with hv
  have v1 : 1 ≤ v := by omega
  have q1 : ωc * P ≤ K * v ^ 4 * P := by
    refine Nat.mul_le_mul_right _ ?_
    calc ωc ≤ 1 * v ^ 1 := by rw [pow_one]; omega
      _ ≤ _ := Nat.mul_le_mul K1 (Nat.pow_le_pow_right v1 (by omega))
  have q2 : v ≤ K * v ^ 4 * P := by
    calc v = 1 * v ^ 1 * 1 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul K1 (Nat.pow_le_pow_right v1 (by omega))) b5
  have q3 : ωc * (20 * K * v * P) ≤ 20 * (K * v ^ 4 * P) := by
    calc _ ≤ v * (20 * K * v * P) := Nat.mul_le_mul_right _ (by omega)
      _ = 20 * (K * v ^ 2 * P) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right v1 (by omega))))
  have q4 : 4 * v ^ 4 * P ≤ 4 * (K * v ^ 4 * P) := by
    calc _ = 4 * (1 * v ^ 4 * P) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ K1))
  calc _ ≤ 30 * (K * v ^ 4 * P) := by omega
    _ ≤ 40 * (K * v ^ 4 * P) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

/-- **A crossing unit from its parts.** -/
theorem cross_ok' (cells : Given → Steps (List Cell)) (h : CellsOk cells) : CrossOk (crossOf cells) := fun b a₁ a₂ => by
  obtain ⟨a, ha⟩ := h b
  refine ⟨a + a₁ + a₂ + 1, 4 * a + 44, fun n Hh h K K' hn hK hK' B Lw legs lows => ?_⟩
  have l6 := six_le n
  have p1 := one_le_pow n a
  have big : ∀ x : ℕ, x ≤ a + a₁ + a₂ → L n ^ x + 3 ≤ L n ^ (a + a₁ + a₂ + 1) := fun x hx => by
    have h1 := pow_mono n hx
    have h2 := one_le_pow n (a + a₁ + a₂)
    have h3 : L n ^ (a + a₁ + a₂ + 1) = L n ^ (a + a₁ + a₂) * L n := pow_succ _ _
    nlinarith
  -- the factor
  have fac : 40 * K * (L n ^ a + 1) ^ 4 ≤ K' := by
    refine le_trans ?_ hK'
    have h1 : L n ^ a + 1 ≤ L n ^ (a + 1) := by
      have : L n ^ (a + 1) = L n ^ a * L n := pow_succ _ _
      nlinarith
    calc 40 * K * (L n ^ a + 1) ^ 4 ≤ L n ^ 40 * K * (L n ^ (a + 1)) ^ 4 := Nat.mul_le_mul (Nat.mul_le_mul_right _ (const_le n 40)) (Nat.pow_le_pow_left h1 4)
      _ = K * L n ^ (4 * a + 44) := by rw [← pow_mul]; ring
  have v4 : 1 ≤ (L n ^ a + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
  have K40 : 40 * K ≤ K' := (Nat.le_mul_of_pos_right _ v4).trans fac
  have hK3 : K + 3 ≤ K' := by omega
  have facr : 30 * K * (L n ^ a + 1) ^ 2 ≤ K' := le_trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (Nat.pow_le_pow_right (by omega) (by omega))) fac
  have facs : 4 * (L n ^ a + 1) ^ 4 ≤ K' := le_trans (Nat.mul_le_mul_right _ (by omega)) fac
  -- what is given for one life
  have giv : ∀ (W : Truth) (r : Life), r.Ok W ⟨b, n, Hh⟩ → (r.G.src = [] ∧ (r.G.I.d < r.G.mid ∧ r.G.mid ≤ r.G.I.e) ∧ r.G.x = sizeOf r.G.N.S r.G.Z.length ∧ InUnit h W r) →
      Station' W ⟨b, n, Hh⟩ h (L n ^ a₁) (L n ^ a₂) K B Lw r ∧ CrossFound cells W r (L n ^ a) := fun W r hr hp => by
    obtain ⟨g1, g2, g3, g4⟩ := hp
    have en : W.n = n := hr.size
    refine ⟨⟨hr, g1, g2, g3, g4, legs, lows, one_le_pow _ _, one_le_pow _ _, hK⟩, ?_⟩
    have hr' : r.Ok W ⟨b, W.n, Hh⟩ := by rw [en]; exact hr
    obtain ⟨c1, -, c3, c4, c5, c6⟩ := ha Hh W r hr' (by rw [en]; exact hn) ⟨g1, g2, g3, g4.1⟩
    rw [en] at c1 c3 c5 c6
    exact ⟨c1, c3, c4, c5, c6⟩
  have o1 : L n ^ a₁ + 3 ≤ L n ^ (a + a₁ + a₂ + 1) := big _ (by omega)
  have o2 : L n ^ a₂ + 3 ≤ L n ^ (a + a₁ + a₂ + 1) := big _ (by omega)
  have o3 : 2 * L n ^ a + 3 ≤ L n ^ (a + a₁ + a₂ + 1) := by
    refine le_trans ?_ (Curve.Text.pow_mono n (show a + 1 ≤ a + a₁ + a₂ + 1 by omega))
    have := Nat.mul_le_mul_left (L n ^ a) (six_le n)
    have := one_le_pow n a
    rw [pow_succ]; omega
  constructor
  · intro W r hr hp
    obtain ⟨S, F⟩ := giv W r hr hp
    exact (cross_birth S F).trans (Nat.mul_le_mul_right _ fac)
  · intro W r hr hp k hk
    obtain ⟨S, F⟩ := giv W r hr hp
    exact (cross_run S F hk).trans (Nat.mul_le_mul_right _ facr)
  · intro W r hr hp k hk
    obtain ⟨S, F⟩ := giv W r hr hp
    rw [cross_play hr.right]
    exact cross_view S F o1 o2 o3 hK3 hk
  · intro W r hr hp j τ e
    obtain ⟨S, F⟩ := giv W r hr hp
    rw [cross_play hr.right] at e
    exact cross_first S F e
  · intro W r hr hp k c hc
    obtain ⟨S, F⟩ := giv W r hr hp
    refine ⟨List.nodup_nil, fun j τ e => ?_⟩
    rw [cross_play hr.right] at e
    have old := cross_fresh S e
    split_ifs with q
    · exact absurd q List.not_mem_nil
    · rw [cross_play hr.right]; exact old
  · intro W r hr hp k D v hc j hj
    exact absurd hj List.not_mem_nil
  · intro W r hr hp k hk j τ ls e hl
    obtain ⟨S, F⟩ := giv W r hr hp
    rw [cross_play hr.right] at e
    exact cross_narrow S F (one_le_pow _ _) e hl
  · intro W r hr hp k hk
    obtain ⟨S, F⟩ := giv W r hr hp
    rw [cross_play hr.right]
    exact (cross_size S F _ (Nat.le_add_right _ _)).trans (Nat.mul_le_mul_right _ facs)

/-- **Track G**: the crossing units of the structure. -/
theorem cross_done : CrossOk (crossOf Short.cells) := cross_ok' Short.cells cells_ok

end RangeLIS.Short
