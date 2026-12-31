import RangeLIS.Curve.WDBase
import RangeLIS.Curve.WCPart

/-!
# `DeskPart`: P2 and P3 for a group of the induction

**Paper:** `lem:group-points`, `lem:frozen`, `lem:group-line`.

From the desk of one group (`One.deskGood`, `GDesk.lean`) and the facts of the interface (`Body`, `TestGoal`, `SearchGoal`).

* `Desks`: the step uses that desk.  Equalities only.
* `Desk.Good.up`: a part of the allowance that is a multiple of `1 + c` goes into the price of a call.
* `ready_of`: at any two dates `π ≤ t` of a period all hypotheses of the desk hold.
* **`desk_part_of`**: every step with this desk has `DeskPart`, from the statement `One.DeskGood`; `WDFinal.lean` puts in its proof.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve

open RangeLIS.BelowHalf.Meet (Shape Mat)

namespace Pass

/-- Greater prices; `X (c + 1)` of the allowance is paid by the calls. -/
theorem Desk.Good.up {ν : Type} {Q : Desk ν} {R : Row} {Note : ℤ → ℤ → ν → Prop} {k κ κ' f f' D c P P' X : ℕ} (h : Q.Good R Note k κ f D c P) (h1 : κ + X ≤ κ') (h2 : f ≤ f') (h3 : P ≤ X * (c + 1) + P') : Q.Good R Note k κ' f' D c P' := by
  have key : ∀ m, c + 1 ≤ m → κ * m + P ≤ κ' * m + P' := fun m hm => by
    have a := Nat.mul_le_mul_left X hm
    have b := Nat.mul_le_mul_right m h1
    rw [Nat.add_mul] at b
    omega
  have key' : ∀ m, κ * (m + 1) + (κ * c + P) ≤ κ' * (m + 1) + (κ' * c + P') := fun m => by
    have a := Nat.mul_le_mul_right (m + 1 + c) h1
    have b : X * (c + 1) ≤ X * (m + 1 + c) := Nat.mul_le_mul_left X (by omega)
    rw [Nat.add_mul, Nat.mul_add κ, Nat.mul_add κ'] at a
    omega
  have k1 : κ ≤ κ' := (Nat.le_add_right _ _).trans h1
  exact {
    points := fun L o a => ⟨(h.points L o a).1, (h.points L o a).2.trans (key _ (by omega))⟩
    frozen := fun L o a => ⟨(h.frozen L o a).1, (h.frozen L o a).2.trans (key _ (by omega))⟩
    before := fun i j a => ⟨(h.before i j a).1, (h.before i j a).2.trans k1⟩
    screen := ⟨fun L a o => ⟨(h.screen.points L a o).1, (h.screen.points L a o).2.trans (key' _)⟩,
      fun L a o => ⟨(h.screen.test L a o).1, (h.screen.test L a o).2.1.trans (Nat.mul_le_mul_right _ h2), (h.screen.test L a o).2.2.trans (key' _)⟩⟩ }

end Pass

namespace Ind

open RangeLIS.PaperText.Below (bits)
open DynLIS.CubeOuter (lg Price)

variable {B : ℕ} {Φ : Step} {Ψ : Sense Φ} {N : Num} {K : ℕ} {A A' : Maker} {Z : Spec A} {Z' : Spec A'} {W : Truth} {r : Script (Φ.make N A A')} {k D π π' t : ℕ}

/-- The desk of one group, made of the searches of its terms at the two dates, of what the parent lends, and of the raw tests of the group. -/
def Step.kitOf (Φ : Step) {N : Num} {A A' : Maker} (q : Lent) (s : (Φ.make N A A').State) (π t : ℕ) : One.Kit (Φ.terms s).σ (Φ.terms s).τ :=
  ⟨(Φ.terms s).b, (Φ.terms s).view q π π, (Φ.terms s).view q π t, q.low, q.out π, (Φ.make N A A').test s π t⟩

/-- **The step uses the desk of `GDesk.lean`**, for at most `n ^ B` events. -/
structure Desks (B : ℕ) (Φ : Step) : Prop where
  desk : ∀ {N : Num} {A A' : Maker} (q : Lent) (s : (Φ.make N A A').State) (π t : ℕ), (Φ.make N A A').desk q s π t = (Φ.kitOf q s π t).desk B

/-! ### The dates of a period -/

/-- The start of a period: a date of the past at which a right family has come. -/
theorem start_of {S κ₀ : ℕ} {Z₀ : Spec (Φ.make N A A')} (hr : r.Right Z₀ W S κ₀) (hk : r.Upto k D) (h : π ∈ r.starts k) : (r.I.D₀ ≤ π ∧ π ≤ D) ∧ r.φ.Ok r.I W.n S π := by
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h
  obtain ⟨h1, h2⟩ := List.mem_filter.1 hc
  have h3 := List.mem_of_mem_take h1
  exact ⟨⟨(hr.inside c h3).1, hk.past c h1⟩, hr.fam c h3 h2⟩

theorem period_of {S κ₀ : ℕ} {Z₀ : Spec (Φ.make N A A')} (hr : r.Right Z₀ W S κ₀) (hk : r.Upto k D) (h : r.Period k D π π') : π ∈ r.starts k ∧ π' ≤ D := by
  obtain ⟨m, h1, h2⟩ := h
  refine ⟨List.mem_of_getElem? h1, ?_⟩
  cases e : (r.starts k)[m + 1]? with
  | none => rw [h2, e]; exact le_rfl
  | some x => rw [h2, e]; exact (start_of hr hk (List.mem_of_getElem? e)).1.2

/-! ### All hypotheses of the desk -/

theorem ready_of {S κ₀ j m : ℕ} {Z₀ : Spec (Φ.make N A A')} {R : Pass.Row} (hW : W.Ok B) (hr : r.Right Z₀ W S κ₀) (hκ : κ₀ ≤ K) (hK : (B + 3) * bits W.n + 13 ≤ K) (hT : TestGoal Ψ N K Z Z' W r) (hS : SearchGoal Ψ N K Z Z' W r)
    (hk : r.Upto k D) (hp : r.Period k D π π') (h1 : π ≤ t) (h2 : t ≤ π') (hf : Fits R j W r.I r.φ π t m) : let M := Ψ.m N Z Z' W r
    ∃ (Fa : One.Family) (G₀ G : One.Stand (r.kit W k).σ (r.kit W k).τ), (Φ.kitOf (r.Q k) (r.play W.seed k) π t).Ready B R j Fa Fa G₀ G (r.I.raw W π t) (fun b => M.note (if b then t else π)) m (r.I.own W π t).length K K
      (K * (M.load W r.I π + M.load W r.I π + (r.I.own W π π).length)) (K * (M.load W r.I π + M.load W r.I t + (r.I.own W π t).length)) K
      (K * ((r.I.own W π t).length + 1) + K * (M.load W r.I π + M.load W r.I t)) := by
  intro M
  obtain ⟨p1, p2⟩ := period_of hr hk hp
  obtain ⟨⟨p3, p4⟩, hF⟩ := start_of hr hk p1
  have hI := hr.place
  have hL := hr.lent k π p1
  obtain ⟨⟨n1, n2, n3⟩, ⟨g1, g2, g3⟩⟩ := And.intro hf.names hf.place
  have ep : R.pairs = One.pairs r.I.d r.I.e := by unfold Pass.Row.pairs One.pairs; rw [g2, g3]
  have fp : ∀ {x y : ℤ}, R.pairs.Feas x y ↔ r.I.d ≤ x ∧ x ≤ y ∧ y ≤ r.I.e := fun {x y} => by rw [ep]; unfold Shape.Feas Shape.Row One.pairs; dsimp only; omega
  have row : ∀ i, (r.φ.shape r.I.e).Row i → (R.shape j).Row i ∧ (r.φ.shape r.I.e).adm i = (R.shape j).adm i := fun i hi => by
    unfold Shape.Row Fam.shape at hi
    unfold Shape.Row Pass.Row.shape Fam.shape
    dsimp only at hi ⊢
    exact ⟨by omega, (n3 i hi.1 (by omega)).symm⟩
  have st : (r.φ.shape r.I.e).stop = (R.shape j).stop := by unfold Pass.Row.shape Fam.shape; dsimp only; rw [g3]
  have there := fun {i x : ℤ} (h : (r.φ.shape r.I.e).Feas i x) => High.feas_part row st h
  have back : ∀ {i x : ℤ}, (R.shape j).Feas i x → (r.φ.shape r.I.e).Feas i x := fun {i x} h => by
    obtain ⟨⟨a, b⟩, c, d⟩ := h
    unfold Pass.Row.shape at a b c d
    dsimp only at a b c d
    have := n3 i (by omega) (by omega)
    exact fam_feas.2 ⟨by omega, by omega, by omega⟩
  obtain ⟨f₁, way, e₁⟩ := hf.way.part row st (fam_up hF _) (N := r.φ.f π) fun i x h => (hf.frozen i x (there h)).symm
  obtain ⟨G₀, q₀, m₀, b₀, o₀⟩ := base_of (k := 0) (f₁ := r.φ.f π) hW hI hF (hS k D hk π π' hp π le_rfl (h1.trans h2)) hK (Nat.zero_le _) (.refl hF.rises) fun i x a b => (hF.steps i x a b).2
  obtain ⟨G, q, m', b, o⟩ := base_of hW hI hF (hS k D hk π π' hp t h1 h2) hK hf.size way fun i x a b => by rw [e₁ _ _ a, e₁ _ _ b]; exact hf.steps i x (there a) (there b)
  have su : One.Suits (famOf r.φ r.I (Ψ.depth N Z Z' W r k).steep π f₁) R j := ⟨⟨n1.symm, n2.symm, g2.symm, g3.symm⟩, fun i hi => (n3 i hi.1 hi.2).symm, fun i x h => (hf.frozen i x h).symm, fun i x h => e₁ i x (back h)⟩
  refine ⟨_, G₀, G, ⟨hf.good, g1⟩, ⟨su, su⟩, fun x y => ⟨fp.symm, fun h d => ?_⟩, ?_, ⟨q₀, m₀, b₀, fun x y a h => o₀ x y a (fp.1 h).1 (fp.1 h).2.1 (fp.1 h).2.2⟩, ⟨q, m', b, fun x y a h => o x y a (fp.1 h).1 (fp.1 h).2.1 (fp.1 h).2.2⟩,
    fun i hi => ⟨(hL.low i hi.1 hi.2).1, (hL.low i hi.1 hi.2).2.trans hκ⟩, fun i y h => ?_, hT k D hk π t p3 h1 (h2.trans p2)⟩
  · cases d
    · exact (hf.group x y h).1.symm
    · exact (hf.group x y h).2.symm
  · rw [ep]; exact Place.raw_near hW hI h1
  · obtain ⟨u1, u2⟩ := hL.out i y (back h)
    refine ⟨u1.trans ?_, u2.trans hκ⟩
    have hy := fam_feas.1 (back h)
    rw [hf.good.next j g1 false i y h, n3 i hy.1.1 hy.1.2]
    refine High.mx_congr fun x x1 x2 => ?_
    have := (hF.clip i i hy.1.1 le_rfl hy.1.2).1
    unfold Pass.Row.goal
    rw [hf.frozen i x (there (fam_feas.2 ⟨hy.1, x1, x2.trans hy.2.2⟩)), (hf.group x y (fp.2 ⟨by omega, x2, hy.2.2⟩)).1]

/-! ### The numbers -/

/-- `lg` of the power of two that a program knows. -/
theorem lg_two_pow_le (b : ℕ) : lg (2 ^ b) ≤ b + 2 := DynLIS.CubeBlock.K3.lg_le_of_lt (k := b + 2) (by
  have h : 1 ≤ 2 ^ b := Nat.one_le_pow _ _ (by norm_num)
  have e : 2 ^ (b + 2) = 4 * 2 ^ b := by ring
  rw [e]; generalize 2 ^ b = z at *; omega)

/-- The constants of the desk are powers of the logarithm and of `K`. -/
theorem desk_const (Q : Price) (E B : ℕ) {n b K K' : ℕ} (hb : 8 * Q.c * 3 ^ E + Q.e + (E + 2) + (B + 17) ≤ b) (read : (2 * bits n) ^ b ≤ K) (up : (2 * bits n) ^ b * K ^ b ≤ K') :
    1 ≤ K ∧ (B + 3) * bits n + 13 ≤ K ∧ 4 * K * (Q.unit (2 ^ bits n) K * (K + K + 1) ^ E) ≤ K' ∧ K + 2 ≤ K' := by
  have n7 := (le_two_bits n).2
  have l := lg_two_pow_le (bits n)
  unfold Price.unit
  generalize lg (2 ^ bits n) = lz at *
  generalize bits n = a at *
  have hβ : 2 ≤ 2 * a := by omega
  have hK : 1 ≤ K := (Nat.one_le_pow _ _ (by omega)).trans read
  refine ⟨hK, ?_, ?_, ?_⟩
  · have h := fits_in (β := 2 * a) (K := 1) (K' := (2 * a) ^ b) (b := b) (a := B + 16) (i := B + 16) (e := 1) (f := 0) hβ le_rfl Nat.lt_two_pow_self.le (by omega) (by omega) (by simp)
    rw [pow_one, pow_zero, mul_one] at h
    have e : (B + 16) * (2 * a) = (B + 3) * a + (B + 29) * a := by ring
    have : 29 * a ≤ (B + 29) * a := Nat.mul_le_mul_right _ (by omega)
    omega
  · refine le_trans ?_ (fits_in (a := 8 * Q.c * 3 ^ E) (i := 8 * Q.c * 3 ^ E) (e := Q.e) (f := E + 2) hβ hK Nat.lt_two_pow_self.le (by omega) (by omega) up)
    calc 4 * K * (Q.c * lz ^ Q.e * (K + 1) * (K + K + 1) ^ E) ≤ 4 * K * (Q.c * (2 * a) ^ Q.e * (2 * K) * (3 * K) ^ E) := by gcongr <;> omega
      _ = _ := by rw [mul_pow]; ring
  · have := fits_in (a := 3) (i := 2) (e := 0) (f := 1) hβ hK (by norm_num) (by omega) (by omega) up
    rw [pow_zero, pow_one, mul_one] at this
    omega

/-- The allowances of the two dates, of the tests, and the events between. -/
theorem desk_sum {K K' U x y c : ℕ} (hK : 1 ≤ K) (h : 4 * K * U ≤ K') : U * (K * (x + x + 0) + K * (x + y + c) + (K * (c + 1) + K * (x + y)) + 1) ≤ 2 * K * U * (c + 1) + K' * (x + y) := by
  refine le_trans ?_ (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _)
  calc _ ≤ U * (2 * K * (c + 1) + 4 * K * (x + y)) := Nat.mul_le_mul_left _ (by nlinarith)
    _ = _ := by ring

/-- **`DeskPart` from the desk of one group.** -/
theorem desk_part_of (hG : ∃ (Q : Price) (E : ℕ), One.DeskGood B Q E) (Φ : Step) (Ψ : Sense Φ) (hd : Desks B Φ) : DeskPart B Φ Ψ := by
  obtain ⟨Q, E, hg⟩ := hG
  refine ⟨8 * Q.c * 3 ^ E + Q.e + (E + 2) + (B + 17), fun p st κ₀ K K' A A' Z Z' W r hB hs h => ?_⟩
  obtain ⟨-, hT, hS⟩ := h
  intro k D hk π π' hp t h1 h2 R j m hf
  obtain ⟨hW, hn⟩ := hs.truth
  have read := hB.read
  have up := hB.up
  rw [← hn] at read up
  obtain ⟨hK, hL, u1, u2⟩ := desk_const Q E B le_rfl (read.1.trans read.2) up
  obtain ⟨Fa, G₀, G, R'⟩ := ready_of hW hs.right read.2 hL hT hS hk hp h1 h2 hf
  have hb : (Φ.kitOf (r.Q k) (r.play W.seed k) π t).b = bits W.n := by
    obtain ⟨-, -, -, ⟨-, -, -, a⟩, -⟩ := hS k D hk π π' hp t h1 h2
    exact a
  have g := hg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R'
  dsimp only at g
  rw [hb, Place.own_self, List.length_nil] at g
  rw [hd.desk]
  generalize Q.unit (2 ^ bits W.n) K * (K + K + 1) ^ E = U at g u1
  have u3 : U ≤ 2 * K * U := Nat.le_mul_of_pos_left _ (by omega)
  have u4 : 4 * K * U = 2 * K * U + 2 * K * U := by ring
  exact g.up (X := 2 * K * U) (by omega) u2 (desk_sum hK u1)

end RangeLIS.Curve.Ind
