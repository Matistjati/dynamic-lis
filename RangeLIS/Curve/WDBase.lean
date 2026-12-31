import RangeLIS.Curve.WDRaw
import RangeLIS.Curve.WDWay
import RangeLIS.Curve.GDesk

/-!
# What the desk of a group assumes at one date: `One.Base` from `Searches`

**Paper:** `lem:group-points`, `lem:frozen`, `lem:group-line`.

`famOf`: the family of the group as the desk sees it.  `nums_good`: the numbers that a program computes from the logarithm `b`, for at most `n ^ B` events.  **`base_of`**: all terms in use at the date `t` of the period `π`, with their searches, are right for the desk.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Ind

open RangeLIS.BelowHalf.Meet (Shape Mat Rising)
open RangeLIS.PaperText.Below (bits NN)
open RangeLIS.Curve.High (Way)
open DynLIS.CubeOuter (lg)

variable {B : ℕ} {K : ℕ} {W : Truth} {I : Place} {M : Meaning} {Y : Depth} {T : TermKit} {φ : Fam} {π t : ℕ}

/-- The frozen inputs of the period `π`, and the inputs `f₁` at the date in question. -/
def famOf (φ : Fam) (I : Place) (Λ : ℤ) (π : ℕ) (f₁ : Mat) : One.Family := ⟨φ.n₀, φ.n₁, I.d, I.e, φ.lo, φ.f π, f₁, Λ⟩

theorem fam_feas {e i x : ℤ} : (φ.shape e).Feas i x ↔ (φ.n₀ ≤ i ∧ i ≤ φ.n₁) ∧ φ.lo i ≤ x ∧ x ≤ e := by
  unfold Shape.Feas Shape.Row Fam.shape; dsimp only; omega

theorem fam_up {n S : ℕ} (h : φ.Ok I n S π) (e : ℤ) : ∀ i i', (φ.shape e).Row i → (φ.shape e).Row i' → i ≤ i' → (φ.shape e).adm i ≤ (φ.shape e).adm i' := fun i i' h1 h2 h3 =>
  (h.clip i i' h1.1 h3 (by have := h2.2; unfold Fam.shape at this; dsimp only at this; omega)).2.1

theorem fam_good {n S m k : ℕ} {Λ : ℤ} {f₁ : Mat} (h : φ.Ok I n S π) (hI : 0 ≤ I.d ∧ I.d ≤ I.e ∧ I.e ≤ n) (hΛ : 2 ≤ Λ) (hn : n ≤ m) (way : Way (φ.shape I.e) k (φ.f π) f₁)
    (st : ∀ i x, (φ.shape I.e).Feas i x → (φ.shape I.e).Feas i (x + 1) → f₁ i (x + 1) ≤ f₁ i x + 1) : (famOf φ I Λ π f₁).Good m k where
  small := by have := h.names; unfold famOf; dsimp only; omega
  steep := hΛ
  clip := h.clip
  way := way
  steps i x h1 h2 h3 := by
    have a : (φ.shape I.e).Feas i x := fam_feas.2 ⟨h1, h2, h3.le⟩
    have b : (φ.shape I.e).Feas i (x + 1) := fam_feas.2 ⟨h1, h2.trans (by omega), h3⟩
    have := (h.steps i x a b).2
    have := st i x a b
    unfold famOf; dsimp only; omega

/-! ### The numbers -/

theorem le_two_bits (n : ℕ) : n ≤ 2 ^ bits n ∧ 7 ≤ bits n := by
  have h : NN n ≤ 2 ^ bits n := Nat.le_pow_clog (by norm_num) _
  have e : NN n = 64 * (n + 2) := rfl
  refine ⟨by omega, ?_⟩
  by_contra c
  have : 2 ^ bits n ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

theorem lg_two_pow_ge (b : ℕ) : b + 1 ≤ lg (2 ^ b) := Nat.succ_le_succ (Nat.le_log_of_pow_le (by norm_num) (by omega))

theorem nums_good {σ τ : Type} {G : One.Stand σ τ} {n b k r q miss E : ℕ} (hb : 1 ≤ b) (hn : n ≤ 2 ^ b) (hE : E ≤ n ^ B) (hk : k ≤ n ^ 2 + E) (ha : G.age ≤ E) (hq : 20 * ((b + 3) * miss) ≤ q) (hr : (B + 3) * b + 13 ≤ r) :
    (⟨b + 2, b + 2, (B + 3) * b + 13⟩ : One.Nums).Good G (2 ^ b) k r q miss := by
  have p1 : 2 ^ (b + 2) = 4 * 2 ^ b := by ring
  have p2 : 2 ≤ 2 ^ b := by calc 2 = 2 ^ 1 := rfl
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hb
  have p3 : 2 ^ ((B + 3) * b + 13) = 8192 * (2 ^ b * (2 ^ b) ^ (B + 2)) := by rw [pow_add, mul_comm (B + 3) b, pow_mul]; ring
  have p4 : b < 2 ^ b := Nat.lt_two_pow_self
  have p5 : b ≤ (B + 3) * b := Nat.le_mul_of_pos_left _ (by omega)
  have l := lg_two_pow_ge b
  generalize 2 ^ b = z at *
  have z1 : n ^ B ≤ z ^ (B + 2) := (Nat.pow_le_pow_left hn B).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have z2 : n ^ 2 ≤ z ^ (B + 2) := (Nat.pow_le_pow_left hn 2).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have z3 : 1 ≤ z ^ (B + 2) := Nat.one_le_pow _ _ (by omega)
  generalize z ^ (B + 2) = u at *
  refine ⟨⟨by dsimp only; omega, by dsimp only; omega⟩, by dsimp only; omega, ⟨?_, ?_⟩, ?_, by dsimp only; omega, by dsimp only; omega⟩
  · dsimp only; rw [p3]; have : z ≤ z * u := Nat.le_mul_of_pos_right _ z3; omega
  · dsimp only; rw [p3]
    calc 100 * (b + 2 + 1) * (2 * k + 4 * G.age + 1) ≤ 100 * (3 * z) * (11 * u) := by gcongr <;> omega
      _ = 3300 * (z * u) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by norm_num)
  · change (b + 3) * miss ≤ q; omega

/-! ### One date -/

theorem _root_.RangeLIS.Curve.One.View.Good.wider {σ τ : Type} {V : One.View σ τ} {G : One.Stand σ τ} {Name : ℤ → Prop} {f A : Mat} {Λ : ℤ} {n n' r q miss κ P : ℕ} (h : V.Good G Name f A Λ n r q miss κ P) (hn : n ≤ n') : V.Good G Name f A Λ n' r q miss κ P :=
  { h with pivots := fun C hC Z hZ => (h.pivots C hC Z hZ).trans (by exact_mod_cast hn) }

/-- **The hypotheses of the desk at one date.** -/
theorem base_of {q₀ : Lent} {S k : ℕ} {f₁ : Mat} (hW : W.Ok B) (hI : I.Ok W) (hF : φ.Ok I W.n S π) (h : Searches K W I M Y T q₀ φ π t) (hK : (B + 3) * bits W.n + 13 ≤ K) (hk : k ≤ W.n ^ 2 + W.es.length)
    (way : Way (φ.shape I.e) k (φ.f π) f₁) (st : ∀ i x, (φ.shape I.e).Feas i x → (φ.shape I.e).Feas i (x + 1) → f₁ i (x + 1) ≤ f₁ i x + 1) :
    ∃ (G : One.Stand T.σ T.τ) (q miss : ℕ), One.Base ⟨T.b + 2, T.b + 2, (B + 3) * T.b + 13⟩ (T.view q₀ π t) G (famOf φ I Y.steep π f₁) (I.score W t) (2 ^ T.b) k K q miss K (K * (M.load W I π + M.load W I t + (I.own W π t).length)) ∧
      ∀ x y a, I.d ≤ x → x ≤ y → y ≤ I.e → One.Noted G (I.score W t) ((T.b + 3) * miss) x y a → M.note t x y a := by
  obtain ⟨G, q, miss, ⟨a1, a2, a3, a4⟩, v, en, no⟩ := h
  obtain ⟨n1, n2⟩ := le_two_bits W.n
  rw [a4]
  exact ⟨G, q, miss, ⟨fam_good hF hI.labels a3 n1 way st, en, Place.pairs_rising hW hI t, fun x j _ _ _ => Place.score_unit hW t x j, v.wider n1, nums_good (by omega) n1 hW.short hk a2 a1 hK⟩, fun x y a h1 h2 h3 => no x y a _ a1 h1 h2 h3⟩

end RangeLIS.Curve.Ind
