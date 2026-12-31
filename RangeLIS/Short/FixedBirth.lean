import RangeLIS.Short.FixedScreen
import RangeLIS.Short.LegAll

/-!
# lem:fixed, part 19: many points, the price of the birth

**Paper:** `lem:fixed`, "Many points": the cuts, the structures of the groups, and the live maxima "for `≲ 1 + m_f`" by lem:cold-desk.

**`many_birth`**: at most `(4 K + L^κ) (1 + m + p)` steps for `m` points and `p` sources.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Fixed

open RangeLIS.Steps
open RangeLIS.Curve hiding Place
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L pow_mono six_le)

variable {leg l : Bool} {W : Truth} {E : Env} {h : ℕ} {r : Life} {C : CalcData} {Zs : List (List PaperText.Below.Pt)} {k f ω K : ℕ} {T G A : SMaker}

/-- The birth of the structure of one part. -/
theorem part_birth (H : Setup leg W E h r C Zs) (hA : FC E ω K l A (Lv h l)) (hl : l = true → leg = true) (hf : f < C.t) :
    (A.birth (partG W r C l f)).cost ≤ K * (1 + (ptsOf W (C.slab r.G.I (f + 1)) r.G.I.D₀).length + (partG W r C l f).src.length) := by
  have S := grp_sits H hl hf
  have q := hA.birth W _ (S.life 0) (S.cond 0 (Nat.zero_le _))
  have e : massOf (partLife W r (partG W r C l f) 0) = 1 + (partG W r C l f).Z.length + (partG W r C l f).src.length := rfl
  rw [e] at q
  rw [show (partG W r C l f).Z = ptsOf W (C.slab r.G.I (f + 1)) r.G.I.D₀ by rw [partG_eq]] at q
  exact q

theorem many_birth (a : ℕ) : ∃ κ, ∀ {b n Hh h K : ℕ} {leg : Bool} {W : Truth} {r : Life} {C : CalcData} {Zs : List (List PaperText.Below.Pt)} {T G : SMaker} (V : Solvers), Setup leg W ⟨b, n, Hh⟩ h r C Zs →
    (cutT r.G.N.g r.G.I r.G.Z leg r.G.src (r₀Of leg r.G) (r₁Of leg r.G)).val = (C, Zs) → (cutT r.G.N.g r.G.I r.G.Z leg r.G.src (r₀Of leg r.G) (r₁Of leg r.G)).cost ≤ 20 * (1 + r.G.Z.length + r.G.N.g * (r.G.src.length + 1)) →
    FC ⟨b, n, Hh⟩ (L n ^ a) K false T (Lv h false) → FC ⟨b, n, Hh⟩ (L n ^ a) K true G (Lv h true) → 1 ≤ K →
    ((many V leg T G).birth (baseOf leg W r.G)).cost ≤ (4 * K + L n ^ κ) * massOf r := by
  obtain ⟨a', -, h₁⟩ := cold_all a
  refine ⟨a' + 3, fun {b n Hh h K leg W r C Zs T G} V H hc cc hT hG hK => ?_⟩
  have R := H.ok.right
  obtain ⟨s1, s2, -⟩ := small_nums R H.ok.nums.2
  have big := H.big
  have few := R.few
  have tg := H.cut.few
  have g16 := H.g16
  have six := six_le n
  obtain ⟨m, hm⟩ : ∃ m, m = r.G.Z.length := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = r.G.src.length := ⟨_, rfl⟩
  obtain ⟨mf, hmf⟩ : ∃ mf : ℕ → ℕ, mf = fun f => (ptsOf W (C.slab r.G.I (f + 1)) r.G.I.D₀).length := ⟨_, rfl⟩
  obtain ⟨pf, hpf⟩ : ∃ pf : ℕ → ℕ, pf = fun f => if leg then (partG W r C true f).src.length else 0 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = L n ^ a' := ⟨_, rfl⟩
  have Q1 : 1 ≤ Q := by rw [hQ]; exact L_one n a'
  have summ : ∑ f ∈ Finset.range C.t, mf f ≤ m := by rw [hmf, hm]; exact points_le H
  have sump : ∑ f ∈ Finset.range C.t, pf f ≤ p := by
    rw [hpf]
    cases leg with
    | false => simp
    | true =>
      have x := sources_le H C.t le_rfl
      have so := H.cut.sorts rfl
      have x0 : C.fst 0 = r.G.i₀ + r.G.src.length - 1 + 1 := so.1
      have xt : r.G.i₀ ≤ C.fst C.t := (so.2 C.t H.cut.cuts.1.1 le_rfl).1.1
      refine le_trans x ?_
      rw [hp]; omega
  -- one group
  have one : ∀ f ∈ Finset.range C.t, (grpT T G leg (baseOf leg W r.G) C f (ptsOf W (C.slab r.G.I (f + 1)) r.G.I.D₀)).cost ≤ (4 * p + 6 + 2 * K + Q) + (2 * K + Q + 1) * mf f + K * pf f := fun f hf => by
    have hf := Finset.mem_range.1 hf
    have b1 := part_birth H hT (fun q => by cases q) hf
    have b1' : (partG W r C false f).src.length = 0 := by rw [partG_eq]; rfl
    have c1 := (h₁ (G := G) H hT hK f hf).2
    have z1 : (seatGivenT r.G C f (ptsOf W (C.slab r.G.I (f + 1)) r.G.I.D₀) false).cost ≤ 2 * p + 2 := by show 1 + 0 + 0 ≤ _; omega
    rw [b1'] at b1
    rw [← hQ] at c1
    have m1 : mf f = (ptsOf W (C.slab r.G.I (f + 1)) r.G.I.D₀).length := by rw [hmf]
    rw [← m1] at b1 c1
    cases leg with
    | false =>
      have e : (grpT T G false (baseOf false W r.G) C f (ptsOf W (C.slab r.G.I (f + 1)) r.G.I.D₀)).cost = (seatGivenT r.G C f (ptsOf W (C.slab r.G.I (f + 1)) r.G.I.D₀) false).cost + ((T.birth (partG W r C false f)).cost + (1 + ((coldAt T false W r C f).cost + (mf f + 1)))) := by
        rw [m1]; simp [grpT, chairT, partG, coldAt, baseOf]
      rw [e]
      have : (2 * K + Q + 1) * mf f = 2 * (K * mf f) + Q * mf f + mf f := by ring
      have b2 : K * (1 + mf f + 0) = K + K * mf f := by ring
      have c2 : Q * (mf f + 1) = Q * mf f + Q := by ring
      omega
    | true =>
      have z2 : (seatGivenT r.G C f (ptsOf W (C.slab r.G.I (f + 1)) r.G.I.D₀) true).cost ≤ 2 * p + 2 := by rw [hp]; exact given_cost H.cut (fun _ => rfl) hf _
      have b3 := part_birth H hG (fun _ => rfl) hf
      have e : (grpT T G true (baseOf true W r.G) C f (ptsOf W (C.slab r.G.I (f + 1)) r.G.I.D₀)).cost = (seatGivenT r.G C f (ptsOf W (C.slab r.G.I (f + 1)) r.G.I.D₀) false).cost + ((T.birth (partG W r C false f)).cost + (((seatGivenT r.G C f (ptsOf W (C.slab r.G.I (f + 1)) r.G.I.D₀) true).cost + (G.birth (partG W r C true f)).cost) + ((coldAt T true W r C f).cost + (mf f + 1)))) := by
        rw [m1]; simp [grpT, chairT, partG, coldAt, baseOf]
      rw [e]
      have p1 : pf f = (partG W r C true f).src.length := by rw [hpf]; rfl
      rw [← m1, ← p1] at b3
      have : (2 * K + Q + 1) * mf f = 2 * (K * mf f) + Q * mf f + mf f := by ring
      have b2 : K * (1 + mf f + 0) = K + K * mf f := by ring
      have b4 : K * (1 + mf f + pf f) = K + K * mf f + K * pf f := by ring
      have c2 : Q * (mf f + 1) = Q * mf f + Q := by ring
      omega
  have all := Finset.sum_le_sum one
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum] at all
  have sp := (grpsT_spec (T := T) (G := G) (leg := leg) (W := W) (r := r) (C := C) Zs 0 fun j q e => by rw [H.cut.pieces j q e]; simp)
  simp only [Nat.zero_add] at sp
  have cost : ((many V leg T G).birth (baseOf leg W r.G)).cost = (cutT r.G.N.g r.G.I r.G.Z leg r.G.src (r₀Of leg r.G) (r₁Of leg r.G)).cost + ((grpsT T G leg (baseOf leg W r.G) C 0 Zs).cost + ((grpsT T G leg (baseOf leg W r.G) C 0 Zs).val.length + 1)) := by
    have c : (cutT (baseOf leg W r.G).G.N.g (baseOf leg W r.G).G.I (baseOf leg W r.G).G.Z leg (baseOf leg W r.G).G.src (baseOf leg W r.G).r₀ (baseOf leg W r.G).r₁) = cutT r.G.N.g r.G.I r.G.Z leg r.G.src (r₀Of leg r.G) (r₁Of leg r.G) := rfl
    simp only [many, cost_bind, val_bind, cost_pure, cost_toArrayL, Nat.add_zero, c, hc]
  rw [cost, sp.1, sp.2, List.length_map, List.length_range, H.cut.len]
  rw [← hm, ← hp] at cc
  have e3 : (4 * K + L n ^ (a' + 3)) = 4 * K + Q * L n ^ 3 := by rw [hQ, pow_add]
  have L3 : 216 ≤ L n ^ 3 := Nat.pow_le_pow_left six 3
  have M : massOf r = 1 + m + p := by rw [hm, hp]; rfl
  rw [e3, M]
  have gp : 2 * (r.G.N.g * p) ≤ m := by rw [hp, ← Nat.mul_assoc]; omega
  have tp := Nat.mul_le_mul_right p tg
  have tm : C.t ≤ m := by omega
  have tK := Nat.mul_le_mul_right K tm
  have tQ := Nat.mul_le_mul_right Q tm
  have x1 := Nat.mul_le_mul_left (2 * K + Q + 1) summ
  have x2 := Nat.mul_le_mul_left K sump
  have x3 : Q * 216 * (1 + m + p) ≤ Q * L n ^ 3 * (1 + m + p) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ L3)
  have x4 : m ≤ Q * m := Nat.le_mul_of_pos_left _ Q1
  have y1 : C.t * (4 * p + 6 + 2 * K + Q) = 4 * (C.t * p) + 6 * C.t + 2 * (C.t * K) + C.t * Q := by ring
  have y2 : (2 * K + Q + 1) * m = 2 * (m * K) + m * Q + m := by ring
  have y3 : 20 * (1 + m + r.G.N.g * (p + 1)) = 20 + 20 * m + 20 * (r.G.N.g * p) + 20 * r.G.N.g := by ring
  have y4 : (4 * K + Q * L n ^ 3) * (1 + m + p) = 4 * K + 4 * (m * K) + 4 * (K * p) + Q * L n ^ 3 * (1 + m + p) := by ring
  have y5 : Q * 216 * (1 + m + p) = 216 * Q + 216 * (Q * m) + 216 * (Q * p) := by ring
  have y6 : m * Q = Q * m := Nat.mul_comm _ _
  rw [y4]; rw [y1] at all; rw [y2] at x1; rw [y3] at cc; rw [y5] at x3
  omega

end RangeLIS.Short.Fixed
