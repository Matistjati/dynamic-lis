import RangeLIS.Curve.DoorSizeTower
import RangeLIS.Curve.USLentIs

/-!
# The size of the stored numbers, part 24: the outermost group with everything inside

**Paper:** `sec:formal`, "The size of the numbers".

* `KidIn`: `TowerIn` for the program of the groups at one place above the interior.
* `RootAll`: `GroupAll` for the outermost group; so all groups at all heights.
* `root_all`: it holds in every true history, if the other parts are there (`PartsIn`).
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Size

open RangeLIS.PaperText.Below (bits)
open RangeLIS.Curve.Ind RangeLIS.Curve.Rates
open RangeLIS.Curve.Ind.Comp (composeMake theTools theStep bigLess the_parts)

/-- The groups of one kind just below the outermost group; `none`: there are none, `True`. -/
def KidIn {b : ℕ} {p : Par} {o : Maker} (IP : InnerIn) (M : ℤ) : ∀ k : Option (ℕ × ℕ), (kid (theStep b) p o k).State → Prop
  | none => fun _ => True
  | some k => TowerIn IP (fun _ => True) M k.1 k.2

/-- **The outermost group and all groups inside of it**, for the bound `M`. -/
def RootAll (IP : InnerIn) (P : Rates.Plan) (b n : ℕ) (M : ℤ) (s : (rootMaker (theStep b) (P.par n) Top.noMaker (P.stage n b)).State) : Prop :=
  GroupAll (b := b) (A := kid (theStep b) (P.par n) Top.noMaker (P.stage n b).high) (A' := kid (theStep b) (P.par n) Top.noMaker (P.stage n b).low) IP (KidIn IP M _) (KidIn IP M _) M s

/-- The outermost group is told nothing: all its commands are events. -/
theorem root_said {A : Maker} {W : Truth} {E k : ℕ} (hk : (k + 1) * E ≤ W.es.length) (IP : InnerIn) (M : ℤ) : SaidIn IP M (rootScript A W E k) := fun c hc => by
  obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hc
  obtain ⟨v, hv⟩ := root_cmd hk A ht
  rw [hv]
  exact ⟨fun C V e => (by cases e), fun L e => (by cases e)⟩

theorem root_told {A : Maker} {W : Truth} {E k : ℕ} (hk : (k + 1) * E ≤ W.es.length) {M : ℤ} (hM : 1 ≤ M) : ToldIn M (rootScript A W E k) := by
  refine ⟨⟨by show |(1 : ℤ)| ≤ M; rwa [abs_one], by show |(0 : ℤ)| ≤ M; rw [abs_zero]; omega⟩, fun c hc L e => ?_⟩
  obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hc
  obtain ⟨v, hv⟩ := root_cmd hk A ht
  rw [hv] at e; cases e

theorem root_rank {P : Rates.Plan} {b c E k : ℕ} {W : Truth} (hF : P.Fits b c W.n) (hc : 1 ≤ c) (hW : W.Ok b) (hE : E ≤ W.n) (hk : (k + 1) * E ≤ W.es.length) (A : Maker) :
    (rootScript A W E k).I.Rank W (P.par W.n) (P.stage W.n b).top (rootScript A W E k).now := by
  have hk' : k * E + E ≤ W.es.length := by rw [Nat.succ_mul] at hk; exact hk
  have pn : (P.par W.n).n = W.n := (par_base P W.n).1
  have hp := hF.par.mono hc
  have hh := hF.rank
  have cap : (rootPlace W (k * E)).cap W ((k + 1) * E) ≤ 2 * W.n := by
    unfold Ind.Place.cap
    have h1 := root_pop hW (k * E)
    have h2 := root_loc hW hk'
    rw [show (k + 1) * E = k * E + E by rw [Nat.succ_mul]]
    show ((rootPlace W (k * E)).pop W (k * E)).card + _ ≤ _
    omega
  rw [stage_top]
  refine ⟨Nat.zero_le _, cap.trans hh, ?_⟩
  rw [pow_zero, Nat.mul_one]
  calc _ ≤ 2 * (P.par W.n).n := cap.trans (by rw [pn])
    _ ≤ 2 * ((P.par W.n).S ^ 2 * (P.par W.n).R) := Nat.mul_le_mul_left _ hp.grid
    _ = (P.par W.n).S ^ 2 * (2 * (P.par W.n).R) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hp.root

/-- **The outermost group in a true history, with everything inside.** -/
theorem root_all {b : ℕ} (hb : 1 ≤ b) {IP : InnerIn} (H : PartsIn b IP) : ∃ b₁ e : ℕ, ∀ (P : Rates.Plan) (W : Truth) (E k j : ℕ), P.Fits b ((2 * bits W.n) ^ b₁) W.n → W.Ok b → (∀ i, W.χ i < 2 ^ bits W.n) → (k + 1) * E ≤ W.es.length → j ≤ E → E ≤ W.n →
    ∀ X M : ℤ, ((W.n + 2 : ℕ) : ℤ) ^ 9 ≤ X → (12 * W.n : ℤ) + ((k + 1) * E : ℕ) + 2 ≤ X → X ^ e ≤ M →
      RootAll IP P b W.n M ((rootScript (rootMaker (theStep b) (P.par W.n) Top.noMaker (P.stage W.n b)) W E k).play W.seed j) := by
  obtain ⟨b₀, b₁, c₁, c₂, c₃, hA, one, le, hT⟩ := towers_in H (the_parts fun {N A A' Z Z' W r κ₀ K k D π t κ κ'} => Quest.lent_layer_is)
  refine ⟨b₁, c₃, fun P W E k j hF hW hχ hk hj hE X M x1 x2 hM => ?_⟩
  obtain ⟨h, hh⟩ := stage_kids P hb
  have pn : (P.par W.n).n = W.n := (par_base P W.n).1
  have hL : 1 ≤ bits W.n := by have := Logs.seven_le_bits W.n; omega
  have T := hT (P.par W.n) Top.noMaker Top.noSpec (fun _ => True) (by rw [pn]; exact hL) (by rw [pn]; exact hF.par) (by rw [pn]; exact hF.deep) W X M hW pn.symm hχ x1 hM h
  rw [pn] at T
  have pw : (2 * bits W.n) ^ b₀ ≤ (2 * bits W.n) ^ b₁ := Nat.pow_le_pow_right (by omega) le
  have x2' : (12 * W.n : ℤ) + ((k + 1) * E : ℕ) + 2 ≤ X := x2
  have kid_ : ∀ κ : Option (ℕ × ℕ), (∀ i, κ = some i → i.1 = h) → ∀ i, κ = some i →
      Ind.Holds b (P.par W.n) ((P.par W.n).num i.2) i ((2 * bits W.n) ^ b₀) (Kh (bits W.n) b₁ h) (kid (theStep b) (P.par W.n) Top.noMaker κ) (kid.spec (Comp.sense (theTools b) b) (P.par W.n) Top.noSpec κ) ∧
      Inside IP (X ^ c₂) (kid.spec (Comp.sense (theTools b) b) (P.par W.n) Top.noSpec κ) W (P.par W.n) i ((2 * bits W.n) ^ b₀) ((k + 1) * E) (KidIn IP M κ) ∧
      Blocks IP (X ^ c₁) (kid.spec (Comp.sense (theTools b) b) (P.par W.n) Top.noSpec κ) W (P.par W.n) i ((2 * bits W.n) ^ b₀) ((k + 1) * E) := by
    rintro κ hκ ⟨i₁, i₂⟩ rfl
    obtain rfl : i₁ = h := hκ _ rfl
    exact ⟨(T i₂).1, (T i₂).2 _ x2'⟩
  have kh := kid_ (P.stage W.n b).high fun i e => hh W.n i (Or.inl e)
  have kl := kid_ (P.stage W.n b).low fun i e => hh W.n i (Or.inr e)
  have big : Big b b₀ (P.par W.n) (P.stage W.n b) ((2 * bits W.n) ^ b₀) (Kh (bits W.n) b₁ h) ((2 * bits W.n) ^ b₀ * Kh (bits W.n) b₁ h ^ b₀) :=
    ⟨by rw [pn]; exact hF.par.mono pw, by rw [pn]; exact hF.deep, by rw [pn]; exact hF.stage.mono pw, by rw [pn]; exact ⟨le_rfl, pw.trans (le_Kh hL h)⟩, by rw [pn]⟩
  have L1 : 1 ≤ (2 * bits W.n) ^ b₁ := Nat.one_le_pow _ _ (by omega)
  have hr := root_right (Z := rootSpec (Comp.sense (theTools b) b) (P.par W.n) Top.noSpec (P.stage W.n b)) (κ₀ := (2 * bits W.n) ^ b₀) hW hk (P.par W.n).S
  have now : k * E ≤ (k + 1) * E := Nat.mul_le_mul_right _ (Nat.le_succ k)
  have w : Wide W ⟨(P.stage W.n b).N, W.seed, bits W.n, rootPlace W (k * E)⟩ ((k + 1) * E) X := ⟨x1, x2', root_fix hF L1 hW.pos.2 hχ x1 (by omega)⟩
  exact (hA _ _ _ _ _ _ _ _ _ _ (KidIn IP M _) (KidIn IP M _) W _ X big le_rfl ⟨fun i e => (kh i e).1, fun i e => (kl i e).1⟩ ⟨⟨hW, pn.symm⟩, hr, root_rank hF L1 hW hE hk _⟩ w).2
    (fun i e => (kh i e).2) (fun i e => (kl i e).2) (root_said hk IP _) (root_told hk (one_le_pow₀ (by have := w.large; omega))) j _ (root_upto hW hk _ hj) M hM

end RangeLIS.Curve.Size
