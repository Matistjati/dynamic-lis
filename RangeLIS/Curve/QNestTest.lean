import RangeLIS.Curve.QNest
import RangeLIS.Curve.QRawFinal

/-!
# The raw test of a touched role, from T5

**Paper:** `lem:row-screen`, `cor:row-long`, `lem:dates`.

`roleTest`: `GroupTestGood` (T5, the screens and the layers of the touched terms) in the form that `NestScreenGood` asks for.  `c` are the events of this role between the two dates; the load of the group at the two dates enters once.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Pass

open RangeLIS.Curve.Net (Role)
open DynLIS.CubeOuter (Price lg)

theorem test_looser {ν : Type} {f : ℕ → Factor} {Note : ℕ → Bool → ℤ → ℤ → ν → Prop} {k : ℕ} {test : List (Case ν) → Steps (List Bool)} {N N' κ κ' τ τ' : ℕ} (h : TestGood f Note k test N κ τ) (h1 : N ≤ N') (h2 : κ ≤ κ') (h3 : τ ≤ τ') : TestGood f Note k test N' κ' τ' :=
  fun L hL o => ⟨(h L hL o).1, (h L hL o).2.1.trans h1, (h L hL o).2.2.trans (Nat.add_le_add (Nat.mul_le_mul_right _ h2) h3)⟩

/-- **The raw test of a touched role.**  `u ≤ t`: the numbers of the two dates in the history of the group; `c ≥ t - u` its events between them. -/
theorem roleTest {P : Price} (hP : GroupTestGood P) {ι : Type} [DecidableEq ι] {f : Factor} {G : History} {w κ φ q n u t c K X : ℕ} {PC : Term → ℕ} {Q : Services} {serve : Term → Steps (TermS ι)} {lay : ι → Layer}
    (hG : G.Good w) (hQ : Q.Good G n κ φ PC) (hut : u ≤ t) (hf : Between f G u t) (ht : ∀ C, Lasting G u t C → (serve C).cost ≤ κ ∧ TermOk f lay κ φ q C (PC C) (G.count C.dom u t) (serve C).val) (h1 : 4 * (G.e - G.d) + 1 ≤ n) (h2 : seen G w u t ≤ n)
    (hc : t - u ≤ c) (hK : P.unit n κ ≤ K + 1) (hX : 40 * (q + 1) ^ 2 * (φ + 1) * (G.levels * (w + 1)) + (q + 1) ^ 2 ≤ X) :
    TestGood (fun _ => f) (fun _ => GroupNote Q serve G.y u t f lay q) 0 (gapT Q serve G.y u t) (X * c) ((K + 1) * X) ((K + 1) * (X * (c + 1) + (q + 1) ^ 2 * (G.used PC u t u + G.used PC u t t))) := by
  have s : seen G w u t ≤ c * (G.levels * (w + 1)) := by unfold seen; rw [Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hc
  have sq : q + 1 ≤ (q + 1) ^ 2 := by rw [pow_two]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos q)
  have a1 : (q + 1) ^ 2 * seen G w u t ≤ 40 * (q + 1) ^ 2 * (φ + 1) * (G.levels * (w + 1)) * c := by
    calc _ ≤ (q + 1) ^ 2 * (c * (G.levels * (w + 1))) := Nat.mul_le_mul_left _ s
      _ = 1 * (q + 1) ^ 2 * 1 * (G.levels * (w + 1)) * c := by ring
      _ ≤ _ := by gcongr <;> omega
  refine test_looser (hP ι (fun _ => f) 0 G w κ φ q n u t PC Q serve lay hG hQ hut hf ht h1 h2) ?_ ?_ ?_
  · calc _ ≤ 40 * (q + 1) * (φ + 1) * (c * (G.levels * (w + 1))) := Nat.mul_le_mul_left _ s
      _ = 40 * (q + 1) * (φ + 1) * (G.levels * (w + 1)) * c := by ring
      _ ≤ 40 * (q + 1) ^ 2 * (φ + 1) * (G.levels * (w + 1)) * c := by gcongr
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  · exact Nat.mul_le_mul hK (by omega)
  · rw [Nat.mul_assoc]
    refine Nat.mul_le_mul hK ?_
    calc _ = (q + 1) ^ 2 * seen G w u t + (q + 1) ^ 2 + (q + 1) ^ 2 * (G.used PC u t u + G.used PC u t t) := by ring
      _ ≤ _ := Nat.add_le_add_right ?_ _
    have e : X * (c + 1) = X * c + X := by ring
    have b1 : 40 * (q + 1) ^ 2 * (φ + 1) * (G.levels * (w + 1)) * c ≤ X * c := Nat.mul_le_mul_right _ (by omega)
    omega

end RangeLIS.Curve.Pass
