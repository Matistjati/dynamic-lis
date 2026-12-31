import RangeLIS.Curve.UFAnswerDates
import RangeLIS.Curve.UFAnswerStand
import RangeLIS.Curve.UFPower
import RangeLIS.Curve.UFFrDefs
import RangeLIS.Curve.USStepped

/-!
# All searches for the incoming family: `answers_from`

**Paper:** `lem:regions`.

`search_one`: one question, from `Asked` and the two cases of the versions of an opening.  `sizes`: all prices are below one power of `2 bits n` and `K`.  **`answers_from`**: `AnswersPart` for the composition with the searches.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Quest

open Steps
open RangeLIS.PaperText.Below (bits)
open RangeLIS.Curve.Little (Log)
open RangeLIS.Curve.Ind
open RangeLIS.Curve.Ind.Comp (compose sense composeMake meaning two_le_bits two_bits)
open DynLIS.CubeOuter (Price lg)

variable {T₀ : Tools} {B : ℕ} {N : Ind.Num} {A A' : Maker} {Z : Spec A} {Z' : Spec A'} {W : Ind.Truth} {r : Script (composeMake (withNames T₀ B) B N A A')} {κ₀ K k D π t κ κ' : ℕ}

/-! ### The view reads only the programs of the terms -/

section
variable (T : TermKit) (σ : Type) [i : Inhabited σ] (τ : Type) (v : Lent → ℕ → ℕ → One.View σ τ) (Bk : Bank) (q : Lent) (Λ : ℤ) (L : LogKit) (d e : ℤ)

/-- The same programs with another view. -/
abbrev seen (T : TermKit) (σ : Type) [i : Inhabited σ] (τ : Type) (v : Lent → ℕ → ℕ → One.View σ τ) : TermKit := { T with σ := σ, inhσ := i, τ := τ, view := v }

theorem seen_layers (ln : Option Loan) (g : Gen) (C : Term) : ∀ (E : List StandLayer) (γ : ℕ), layersT (seen T σ τ v) Bk q Λ π t ln g C γ E = layersT T Bk q Λ π t ln g C γ E
  | [], _ => rfl
  | l :: E, γ => by
    have e : layerT (seen T σ τ v) Bk q Λ π t ln g C γ l = layerT T Bk q Λ π t ln g C γ l := rfl
    simp only [layersT, seen_layers ln g C E (γ + 1), e]

theorem seen_cells (ln : Option Loan) : ∀ Xs : List (Gen × Term), cellsT (seen T σ τ v) Bk q Λ π t L ln Xs = cellsT T Bk q Λ π t L ln Xs
  | [] => rfl
  | x :: Xs => by simp only [cellsT, seen_cells ln Xs, seen_layers]

theorem seen_flats (ln : Option Loan) : ∀ Xs : List (Gen × Term), flatsT (seen T σ τ v) Bk q Λ π t L ln Xs = flatsT T Bk q Λ π t L ln Xs
  | [] => rfl
  | x :: Xs => by
    have e : ∀ u, flatT (seen T σ τ v) Bk q Λ π t u x.1 x.2 = flatT T Bk q Λ π t u x.1 x.2 := fun _ => rfl
    simp only [flatsT, seen_flats ln Xs, e]

theorem seen_view : viewT (seen T σ τ v) Bk q Λ π t L d e = viewT T Bk q Λ π t L d e := by
  unfold viewT
  simp only [seen_cells, seen_flats]
end

/-- The part of the layers that a pair may miss is small enough for H. -/
theorem miss_small (B n : ℕ) : 20 * ((bits n + 3) * (Sample.draws B n / bits n ^ 3)) ≤ Sample.draws B n - 1 ∧ 1 ≤ Sample.draws B n := by
  have h7 := Ind.Logs.seven_le_bits n
  unfold Sample.draws
  generalize bits n = b at *
  obtain ⟨c, hc⟩ : ∃ c, 16 * (3 * B + 20) = c + 1 := ⟨16 * (3 * B + 20) - 1, by omega⟩
  rw [hc]
  have e : (c + 1) * b ^ 5 = (c + 1) * b ^ 2 * b ^ 3 := by ring
  have hb : 0 < b := by omega
  rw [e, Nat.mul_div_cancel _ (Nat.pow_pos hb)]
  have p : 0 < (c + 1) * b ^ 2 := Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos hb)
  have q : 20 * (b + 3) + 1 ≤ b ^ 3 := by nlinarith [Nat.mul_le_mul h7 h7]
  generalize (c + 1) * b ^ 2 = x at *
  have : x * (20 * (b + 3) + 1) ≤ x * b ^ 3 := Nat.mul_le_mul_left _ q
  have e2 : x * (20 * (b + 3) + 1) = 20 * ((b + 3) * x) + x := by ring
  omega

/-- **One question.** -/
theorem search_one (a : Asked Z Z' W r κ₀ K k D π t) (hκ : Room B W.n K κ₀ κ) (cheap : (Comp.GroupSt.opened (r.play W.seed k) π).cost ≤ κ) (hQ : W.Q ≤ K)
    (hl : LentLayerIs Z Z' W r K k π t κ κ') (hf : LentFlatIs Z Z' W r K k π t κ κ') (h : κ ≤ κ') (big : κ + K + K * (K + 1) * (κ * K + κ + K + 2) + 1 ≤ κ')
    (big' : K * (K + 1) ≤ κ' ∧ κ * (K + 3) ≤ κ' ∧ K * (κ * (K + 3)) * (K * K + 1) ≤ κ') :
    Searches κ' W r.I (mg Z Z' W r) (dp Z Z' W r k) (kt W r k) (r.Q k) r.φ π t := by
  have F := a.body.frame
  obtain ⟨s1, s2, -, s4⟩ := F.slopes k D a.upto
  have eQ : W.Q = Sample.draws B W.n := a.truth.layers
  obtain ⟨m1, m2⟩ := miss_small B W.n
  rw [← eQ] at m1 m2
  have sc : Scene B N K W r.I (mg Z Z' W r) (dp Z Z' W r k) (lg_ W r k) (kt W r k) D r.now K :=
    ⟨a.truth, a.right.place, F.shows, a.upto.le.2, F.good, F.log k D a.upto, fun s hs g hg C hC => a.body.term a.upto hs hg hC⟩
  obtain ⟨ln, S⟩ := asked_shown a hκ h cheap hl hf big
  obtain ⟨G, g1, g2, g3⟩ := S.stand sc F.levels (F.kinds k D a.upto) a.dates.1 a.dates.2 big' ⟨m2, hQ⟩
  have ev : (kt W r k).view (r.Q k) π t = vw W r k π t := by
    show viewT _ _ _ _ _ _ _ (r.play W.seed k).fx.I.d (r.play W.seed k).fx.I.e = _
    rw [a.calls.fx k]; exact (seen_view _ _ _ _ _ _ _ _ _ _).symm
  refine ⟨G, W.Q - 1, W.Q / bits W.n ^ 3, ⟨m1, g1.le, ?_, s1⟩, ?_, ?_, fun x j b m h1 h2 h3 h4 h5 => ?_⟩
  · have := a.slope.2; show 2 ≤ (dp Z Z' W r k).steep; omega
  · rw [ev]
    exact { g2 with load := g2.load.trans (Nat.mul_le_mul_left _ (by omega)) }
  · rw [ev]; exact ⟨rfl, rfl⟩
  · exact (F.note k D a.upto t (a.dates.1.trans a.dates.2.1) a.dates.2.2 x j b).2 (g3 x j b m h1 h2 h3 h4 h5)

/-! ### All prices below one power -/

/-- The allowance of one term, and the price of a question to the loans. -/
noncomputable def oneK (B n K : ℕ) : ℕ := ansP.1.unit n (readK n K K) + 2 * Log.price.1.unit (2 * n ^ B + 2) 0 + 2 * K + 4 + 2 * lg (2 * n ^ B + 2)

/-- What a question may cost. -/
noncomputable def allK (B n K : ℕ) : ℕ := oneK B n K + K + K * (K + 1) * (oneK B n K * K + oneK B n K + K + 2) + 1 + K * (K + 1) + oneK B n K * (K + 3) + K * (oneK B n K * (K + 3)) * (K * K + 1)

theorem mild_all (B : ℕ) : Comp.Mild (allK B) := by
  have s1 : Comp.Mild fun n _ => lg n := .log 1 1 0 0 fun n K _ => by simp
  have s2 : Comp.Mild fun n _ => lg (2 * n ^ B + 2) := .log 2 B 2 0 fun n K _ => by simp
  have k5 : Comp.Mild fun _ K => K + 4 * K := Comp.Mild.self.add ((Comp.Mild.const 4).mul .self)
  have r1 : Comp.Mild fun n K => readK n K K := k5.add (.unit birthP.1 s1 k5)
  have o : Comp.Mild (oneK B) := ((((Comp.Mild.unit ansP.1 s1 r1).add ((Comp.Mild.const 2).mul (.unit Log.price.1 s2 (.const 0)))).add ((Comp.Mild.const 2).mul .self)).add (.const 4)).add ((Comp.Mild.const 2).mul s2)
  have p : ∀ c, Comp.Mild fun _ K => K + c := fun c => Comp.Mild.self.add (.const c)
  exact ((((((o.add .self).add ((Comp.Mild.self.mul (p 1)).mul (((o.mul .self).add o).add .self |>.add (.const 2)))).add (.const 1)).add (Comp.Mild.self.mul (p 1))).add (o.mul (p 3))).add
    ((Comp.Mild.self.mul (o.mul (p 3))).mul ((Comp.Mild.self.mul .self).add (.const 1))))

theorem mild_draws (B : ℕ) : Comp.Mild fun n _ => Sample.draws B n := by
  have b1 : Comp.Mild fun n _ => bits n := ⟨1, fun n K hK => by
    rw [pow_one, pow_one]; exact (Nat.le_mul_of_pos_left _ (by norm_num)).trans (Nat.le_mul_of_pos_right _ hK)⟩
  exact (Comp.Mild.const (16 * (3 * B + 20))).mul (b1.pow 5)

/-- **R2, R5, B5, O4: all searches for the incoming family**, from the calls of the composition and the two cases of the versions of an opening. -/
theorem answers_of (hc : FromFacts B (compose (withNames T₀ B) B) (sense (withNames T₀ B) B) (fun N K _ _ Z Z' W r => Frame (sense (withNames T₀ B) B) N K Z Z' W r) fun _ _ _ _ _ _ W r => Calls W r)
    (hl : ∀ {N : Ind.Num} {A A' : Maker} {Z : Spec A} {Z' : Spec A'} {W : Ind.Truth} {r : Script (composeMake (withNames T₀ B) B N A A')} {κ₀ K k D π t κ κ' : ℕ}, Asked Z Z' W r κ₀ K k D π t → Room B W.n K κ₀ κ → κ ≤ κ' → LentLayerIs Z Z' W r K k π t κ κ')
    (hf : ∀ {N : Ind.Num} {A A' : Maker} {Z : Spec A} {Z' : Spec A'} {W : Ind.Truth} {r : Script (composeMake (withNames T₀ B) B N A A')} {κ₀ K k D π t κ κ' : ℕ}, Asked Z Z' W r κ₀ K k D π t → Room B W.n K κ₀ κ → κ ≤ κ' → LentFlatIs Z Z' W r K k π t κ κ') :
    FromFacts B (compose (withNames T₀ B) B) (sense (withNames T₀ B) B) (fun N K _ _ Z Z' W r => Body (sense (withNames T₀ B) B) N K Z Z' W r ∧ CaptureGoal (sense (withNames T₀ B) B) N K Z Z' W r)
      fun N K _ _ Z Z' W r => SearchGoal (sense (withNames T₀ B) B) N K Z Z' W r := by
  obtain ⟨b₁, h1⟩ := hc
  obtain ⟨a, ha⟩ := mild_all B
  obtain ⟨d, hd⟩ := mild_draws B
  refine ⟨b₁ + a + d, fun p st κ₀ K K' A A' Z Z' W r hB hs h k D hk π π' hp t t1 t2 => ?_⟩
  have en := hs.truth.2
  have hW := hs.truth.1
  have hr := hs.right
  rw [← hB.place.num.same.1] at hr
  have hK : 1 ≤ K := (Nat.one_le_pow _ _ (two_bits p.n)).trans (hB.read.1.trans hB.read.2)
  have hc : Calls W r := h1 p st κ₀ K K' A A' Z Z' W r (hB.lower (by omega)) hs h.1.frame
  obtain ⟨⟨m1, m2, m3⟩, m4⟩ := period_key hr hk hp t1 t2
  have asked : Asked Z Z' W r κ₀ K k D π t := ⟨h.1, h.2, hr, hW, hc, hk, m1, ⟨m2, t1, m3⟩, m4, searched_of h.1 hr hW hc birthP.2 hk k le_rfl D le_rfl hk⟩
  have up : allK B W.n K ≤ K' := by
    rw [en]; exact (ha p.n K hK).trans ((Comp.Mild.raise hK (by omega)).trans hB.up)
  have hQ : W.Q ≤ K := by
    rw [hW.layers, en]
    refine (hd p.n 1 le_rfl).trans ?_
    rw [one_pow, Nat.mul_one]
    exact (Nat.pow_le_pow_right (two_bits p.n) (by omega)).trans (hB.read.1.trans hB.read.2)
  have room : Room B W.n K κ₀ (oneK B W.n K) := by
    have e : readK W.n K κ₀ ≤ readK W.n K K := by
      have := hB.read.2
      exact Nat.add_le_add (by omega) (DynLIS.CubeBlock.K3.unit_mono_right _ _ (by omega))
    have := DynLIS.CubeBlock.K3.unit_mono_right ansP.1 W.n e
    unfold Room oneK; omega
  have cheap : (Comp.GroupSt.opened (r.play W.seed k) π).cost ≤ oneK B W.n K := by
    have L := hc.loan k D hk π m1
    by_cases c : r.φ.real = true
    · rw [if_pos c] at L
      refine L.2.trans ?_; unfold oneK; omega
    · rw [if_neg c] at L
      obtain ⟨m, -, E, V, -, -, l⟩ := L
      have f := hk.le.1.trans (few_cmds hr)
      have := hW.short
      have g : Nat.log 2 (k + 1) ≤ lg (2 * W.n ^ B + 2) := by unfold lg; exact (Nat.log_mono_right (by omega)).trans (Nat.le_succ _)
      refine l.trans ?_; unfold oneK; omega
  unfold allK at up
  exact search_one asked room cheap hQ (hl asked room (by omega)) (hf asked room (by omega)) (by omega) (by omega) ⟨by omega, by omega, by omega⟩

end RangeLIS.Curve.Quest
