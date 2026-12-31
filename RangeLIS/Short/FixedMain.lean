import RangeLIS.Short.FixedRun
import RangeLIS.Short.FixedBirth

/-!
# lem:fixed, part 20: the recursion on the points

**Paper:** `lem:fixed`: "We use induction on `m` … after at most `h + 1` steps `m ≤ S`"; each step costs one factor `L^κ`.

**`many_ok`**: the body `many` is right, from the claims of the level below.  **`fixed_ok : FixedOk fixLeg fixTrans`**: lem:fixed, on top of the statement `thm_calc`.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Fixed

open RangeLIS.Steps
open RangeLIS.Curve hiding Place
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L pow_mono six_le)

variable {leg : Bool} {W : Truth} {E : Env} {h ω K : ℕ} {r : Life}

theorem setup_ok (hr : r.Ok W E) (lv : Lv (h + 1) leg W r) (g : Right leg W r.G) (big : r.G.N.S < r.G.Z.length) :
    let c := cutT r.G.N.g r.G.I r.G.Z leg r.G.src (r₀Of leg r.G) (r₁Of leg r.G)
    Setup leg W E h r c.val.1 c.val.2 ∧ c.cost ≤ 20 * (1 + r.G.Z.length + r.G.N.g * (r.G.src.length + 1)) := by
  have x := cut_ok (I := r.G.I) (leg := leg) (i₀ := r₀Of leg r.G) (i₁ := r₁Of leg r.G) hr.truth g.place.slab.2.1 (show 1 ≤ r.G.N.g by have := hr.nums.2.g16; omega) (hr.right.srcs.2.imp fun q => q.2)
  rw [← hr.right.list] at x
  exact ⟨⟨hr, lv, g, big, x.1⟩, x.2⟩

theorem many_ok (b a : ℕ) : ∃ κ, ∀ (leg : Bool) (n Hh h K : ℕ) (T G : SMaker), 1 ≤ n → 1 ≤ K → FC ⟨b, n, Hh⟩ (L n ^ a) K false T (Lv h false) → FC ⟨b, n, Hh⟩ (L n ^ a) K true G (Lv h true) →
    BodyOk leg (many solvers leg T G) ⟨b, n, Hh⟩ (K * L n ^ κ) (K * L n ^ κ) (fun W r => Lv (h + 1) leg W r ∧ r.G.N.S < r.G.Z.length) := by
  obtain ⟨κ₁, h₁⟩ := many_birth a
  obtain ⟨κ₂, -, h₂⟩ := many_screen b a
  refine ⟨κ₁ + κ₂ + 2, fun leg n Hh h K T G hn hK hT hG => ?_⟩
  have six := six_le n
  have k1 : 4 * K + L n ^ κ₁ ≤ K * L n ^ (κ₁ + κ₂ + 2) := by
    have o := L_one n (κ₁ + κ₂)
    have p : L n ^ κ₁ ≤ L n ^ (κ₁ + κ₂) := pow_mono n (by omega)
    have q : 36 ≤ L n ^ 2 := Nat.pow_le_pow_left six 2
    rw [pow_add _ (κ₁ + κ₂) 2]
    generalize L n ^ (κ₁ + κ₂) = X at *
    have x1 : X ≤ K * X := Nat.le_mul_of_pos_left _ hK
    have x2 : K ≤ K * X := Nat.le_mul_of_pos_right _ o
    have x3 : K * X * 36 ≤ K * X * L n ^ 2 := Nat.mul_le_mul_left _ q
    rw [← Nat.mul_assoc]; omega
  have k2 : 2 * K + 8 ≤ K * L n ^ (κ₁ + κ₂ + 2) := by
    have q : L n ^ 2 ≤ L n ^ (κ₁ + κ₂ + 2) := pow_mono n (by omega)
    have q' : 36 ≤ L n ^ 2 := Nat.pow_le_pow_left six 2
    have x3 := Nat.mul_le_mul_left K (q'.trans q); omega
  have k3 : K * L n ^ κ₂ ≤ K * L n ^ (κ₁ + κ₂ + 2) := Nat.mul_le_mul_left _ (pow_mono n (by omega))
  refine ⟨fun W r hr o g ⟨lv, big⟩ => ?_, fun W r hr o g ⟨lv, big⟩ k hk => ?_, fun W r hr o g ⟨lv, big⟩ k hk nf => ?_⟩
  · obtain ⟨S, c⟩ := setup_ok hr lv g big
    exact (h₁ solvers S rfl c hT hG hK).trans (Nat.mul_le_mul_right _ k1)
  · obtain ⟨S, c⟩ := setup_ok hr lv g big
    exact (many_run solvers S rfl hT hG (small_nums hr.right hr.nums.2).2.1 k hk).trans (Nat.mul_le_mul_right _ k2)
  · obtain ⟨S, c⟩ := setup_ok hr lv g big
    intro e he
    have x := h₂ S hk nf hn hT hG hK
    have st := many_state (V := solvers) (T := T) (G := G) S rfl k hk nf
    have el : e = (r.G.I.own W r.G.I.D₀ (r.date k)).length := List.length_reverse
    rw [st, el]
    exact Curve.Little.good_mono x (fun _ _ _ => rfl) k3 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ k3)) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul k3 k3)))

theorem right_of (hr : r.Ok W E) (h : leg = true → r.G.src ≠ []) : Right leg W r.G := ⟨hr.right.place, hr.right.seed, hr.right.srcs, h⟩

/-- Without sources a leg calculation has nothing to do. -/
theorem idle_level (hω : 1 ≤ ω) (hK : 1 ≤ K) (leg : Bool) (P : Truth → Life → Prop) : FC E ω K leg idleS fun W r => P W r ∧ (leg = true ∧ r.G.src = []) := by
  cases leg with
  | true => exact (idle_ok hω hK).mono le_rfl fun _ _ _ x => x.2.2
  | false => exact ⟨fun _ _ _ x => (by cases x.2.1), fun _ _ _ x => (by cases x.2.1), fun _ _ _ x => (by cases x.2.1)⟩

/-- **All levels.** -/
theorem levels (b : ℕ) : ∃ a κ, ∀ n Hh, 2 ≤ n → ∀ h leg, FC ⟨b, n, Hh⟩ (L n ^ a) (L n ^ (κ * (h + 1))) leg (fixS solvers h leg) (Lv h leg) := by
  obtain ⟨a, hd⟩ := dated_ok b
  obtain ⟨af, hf⟩ := few_ok b
  obtain ⟨c, hm⟩ := many_ok b a
  refine ⟨a, a + af + c + 3, fun n Hh hn => ?_⟩
  have six := six_le n
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = a + af + c + 3 := ⟨_, rfl⟩
  have big : ∀ x ≤ a + af + c, 216 * L n ^ x ≤ L n ^ κ := fun x hx => by
    rw [hκ, pow_add, Nat.mul_comm]
    exact Nat.mul_le_mul (pow_mono n hx) (Nat.pow_le_pow_left six 3)
  have o := L_one n
  have oa := o a; have of_ := o af; have oc := o c
  have ba := big a (by omega); have bf := big af (by omega); have bc := big c (by omega)
  -- few points
  have few_ : ∀ leg, FC ⟨b, n, Hh⟩ (L n ^ a) (5 * L n ^ af + 3 * L n ^ a) leg (dated leg (few leg)) fun W r => Once r ∧ Right leg W r.G ∧ r.G.Z.length ≤ r.G.N.S := fun leg =>
    hd leg (few leg) n Hh (5 * L n ^ af) (4 * L n ^ af) _ _ _ hn (hf leg n Hh _ le_rfl) le_rfl (by omega) (by omega) (by omega)
  rw [← hκ]
  intro h
  induction h with
  | zero =>
    intro leg
    refine choose_ok (K := 5 * L n ^ af + 3 * L n ^ a) (no_source leg) (idle_level oa (by omega) leg _) ((few_ leg).mono le_rfl fun W r hr ⟨lv, q⟩ => ⟨lv.1, right_of hr fun l s => q ⟨l, s⟩, ?_⟩) (by rw [Nat.zero_add, Nat.mul_one]; omega)
    have := lv.2.2
    have x := small_nums hr.right hr.nums.2
    have := hr.nums.2.g16
    rw [pow_zero] at *; omega
  | succ h ih =>
    intro leg
    obtain ⟨K, hK⟩ : ∃ K, K = L n ^ (κ * (h + 1)) := ⟨_, rfl⟩
    have K1 : 1 ≤ K := by rw [hK]; exact o _
    rw [← hK] at ih
    have many_ : FC ⟨b, n, Hh⟩ (L n ^ a) (K * L n ^ c + 3 * L n ^ a) leg (dated leg (many solvers leg (fixS solvers h false) (fixS solvers h true))) fun W r => Once r ∧ Right leg W r.G ∧ Lv (h + 1) leg W r ∧ r.G.N.S < r.G.Z.length :=
      hd leg _ n Hh (K * L n ^ c) (K * L n ^ c) _ _ _ hn (hm leg n Hh h K _ _ (by omega) K1 (ih false) (ih true)) le_rfl (Nat.mul_pos K1 oc) (by omega) le_rfl
    have up : K * L n ^ c + 3 * L n ^ a + 5 * L n ^ af + 2 ≤ L n ^ (κ * (h + 1 + 1)) := by
      have e : L n ^ (κ * (h + 1 + 1)) = K * L n ^ κ := by rw [hK, ← pow_add]; congr 1
      have x1 := Nat.mul_le_mul_left K bc
      have x2 := Nat.mul_le_mul_left K ba
      have x3 := Nat.mul_le_mul_left K bf
      have y1 : L n ^ a ≤ K * L n ^ a := Nat.le_mul_of_pos_left _ K1
      have y2 : L n ^ af ≤ K * L n ^ af := Nat.le_mul_of_pos_left _ K1
      have y3 : 1 ≤ K * L n ^ c := Nat.mul_pos K1 oc
      rw [e]
      rw [Nat.mul_left_comm] at x1 x2 x3
      omega
    refine choose_ok (K := K * L n ^ c + 3 * L n ^ a + 5 * L n ^ af + 1) (no_source leg) (idle_level oa (by omega) leg _) ?_ (by omega)
    refine choose_ok (K := K * L n ^ c + 3 * L n ^ a + 5 * L n ^ af) few_test ?_ ?_ le_rfl
    · exact (few_ leg).mono (by omega) fun W r hr ⟨⟨lv, q⟩, s⟩ => ⟨lv.1, right_of hr fun l s => q ⟨l, s⟩, s⟩
    · exact many_.mono (by omega) fun W r hr ⟨⟨lv, q⟩, s⟩ => ⟨lv.1, right_of hr fun l s => q ⟨l, s⟩, lv, by omega⟩

end RangeLIS.Short.Fixed
