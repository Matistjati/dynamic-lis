import RangeLIS.Machine.BelowJoinWide

/-!
# The third theorem, assembly 2: the numbers of preprocessing

`start_numbers`: the condition of `hStart` (the start of the frame), if the first epoch has its own condition. What is computed here: the random words from the bits, `lg n`, the side `R` of the grid by doubling, the powers
`lg(n) ^ e`, `R ^ 4`, `R ^ 5`, `R ^ 6`, and the limits `K lg(n) ^ e R ^ 4` and `K lg(n) ^ e R ^ 9` of the jobs. All are at most `lim`.

* `digits_safe`, `pow_safe`, `word_safe`, `words_safe`, `side_safe`: each small program, for every setting in which the numbers up to some `N` fit.
* The tape may be any list of bits, of any length. Nothing is said about the epoch.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.BelowJoin

open RangeLIS.Steps RangeLIS.BelowHalf RangeLIS.BelowHalf.Frame RangeLIS.BelowHalf.Frame.Layers
open BelowRoom (Wide)
open Final (bits)
open PivotAlg (lg)
open Scale (side)
open SqrtIndel (digitsS digitsS_spec)
open Odds (numDraws wordBits gridN drawS wordsS wordS)

variable {σ : Setting} {N : ℕ}

theorem digits_safe (fit : ∀ m : ℕ, m ≤ N → σ.fits m = true) {n : ℕ} (h : n + 1 ≤ N) : C.RangeLIS.SqrtIndel.digitsS.Safe σ n := by
  refine ⟨fun m => m ≤ n, le_rfl, fun m hm => ⟨fun _ => (Nat.div_le_self m 2).trans hm, fun _ x hx => fit _ ?_⟩⟩
  have : Nat.size (m / 2) ≤ m / 2 := Nat.size_le.2 Nat.lt_two_pow_self
  rw [hx, (digitsS_spec _).1]
  omega

theorem pow_safe (fit : ∀ m : ℕ, m ≤ N → σ.fits m = true) {b e : ℕ} (hb : 1 ≤ b) (h : b ^ e ≤ N) : C.RangeLIS.BelowHalf.Frame.powS.Safe σ b e := by
  refine ⟨fun b' x => b' = b ∧ x ≤ e, ⟨rfl, le_rfl⟩, ?_⟩
  rintro b' y ⟨rfl, hy⟩
  refine ⟨fun x hx => ⟨rfl, by omega⟩, fun x hx p hp => fit _ ?_⟩
  rw [hp, (powS_spec _ _).1, ← pow_succ']
  exact (Nat.pow_le_pow_right hb (by omega)).trans h

theorem word_safe (fit : ∀ m : ℕ, m ≤ N → σ.fits m = true) {b : ℕ} (h : 2 ^ b ≤ N) (l : List Bool) : C.RangeLIS.BelowHalf.Odds.wordS.Safe σ b l := by
  have key : ∀ x xs, x + 1 ≤ b → 2 * (wordS x xs).val.1 + 2 ≤ N := fun x xs hx => by
    have a := word_any x xs
    have p : 2 ^ (x + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hx
    rw [pow_succ] at p
    omega
  refine ⟨fun y _ => y ≤ b, le_rfl, fun y l hy => ⟨fun x hx _ _ _ => by omega, fun x hx _ xs _ r hr => ?_, fun x hx d xs _ r hr => ?_⟩⟩
  · have := key x xs (by omega)
    subst hr
    exact fit _ (by omega)
  · have := key x xs (by omega)
    subst hr
    have g := fit (2 * (wordS x xs).val.1 + if d = true then 1 else 0) (by split_ifs <;> omega)
    exact_mod_cast g

theorem words_safe (fit : ∀ m : ℕ, m ≤ N → σ.fits m = true) {b : ℕ} (h : 2 ^ b ≤ N) (d : ℕ) (l : List Bool) : C.RangeLIS.BelowHalf.Odds.wordsS.Safe σ b d l := by
  refine ⟨fun b' _ _ => b' = b, rfl, ?_⟩
  rintro b' d l rfl
  exact ⟨fun _ _ => word_safe fit h l, fun _ _ _ _ => rfl⟩

/-- `R` is doubled only while `R ^ 9 < n`. -/
theorem side_safe (fit : ∀ m : ℕ, m ≤ N → σ.fits m = true) {n : ℕ} (hn : 1 ≤ n) (h : 512 * n ≤ N) (k : ℕ) : C.RangeLIS.BelowHalf.Scale.sideS.Safe σ k n := by
  have p4 : ∀ R, Scale.powT R = R ^ 4 := fun R => by rw [Scale.powT_eq]
  have p5 : ∀ R, Scale.powE R = R ^ 5 := fun R => by rw [Scale.powE_eq]
  have p9 : ∀ R, Scale.powN R = R ^ 9 := fun R => by rw [Scale.powN_eq]
  refine ⟨fun n' _ R => n' = n ∧ 1 ≤ R ∧ R ^ 9 ≤ 512 * n, ⟨rfl, by norm_num, by norm_num; omega⟩, ?_⟩
  rintro n' a R ⟨rfl, hR, h9⟩
  have pw : ∀ j ≤ 9, σ.fits ((R ^ j : ℕ) : ℤ) = true := fun j hj => fit _ ((Nat.pow_le_pow_right hR hj).trans (h9.trans h))
  have t : C.RangeLIS.BelowHalf.Scale.powT.Safe σ R := by
    refine ⟨by rw [← pow_two]; exact pw 2 (by norm_num), fun x hx => ?_⟩
    rw [hx, show R * R * (R * R) = R ^ 4 by ring]; exact pw 4 (by norm_num)
  have next : ¬ n' ≤ Scale.powN R → 2 * R ≤ N ∧ (2 * R) ^ 9 ≤ 512 * n' := fun g => by
    rw [p9] at g
    have e : (2 * R) ^ 9 = 512 * R ^ 9 := by ring
    have r : R ≤ R ^ 9 := Nat.le_self_pow (by norm_num) R
    omega
  refine ⟨fun _ _ => ⟨t, ⟨t, ?_⟩, ?_⟩, fun _ _ g => ⟨rfl, by omega, (next g).2⟩, fun _ _ g => fit _ (next g).1⟩
  · rw [p4, ← pow_succ]; exact pw 5 (by norm_num)
  · rw [p4, p5, ← pow_add]; exact pw 9 (by norm_num)

variable {K e a c n B : ℕ} {ω : List Bool}

theorem word_le (n : ℕ) : 2 ^ wordBits n ≤ 128 * (n + 2) ∧ 1 ≤ wordBits n := by
  have g : 1 < gridN n := by unfold gridN; omega
  have h := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) g
  have c0 : 0 < Nat.clog 2 (gridN n) := Nat.clog_pos (by norm_num) g
  have e : 2 ^ wordBits n = 2 * 2 ^ (Nat.clog 2 (gridN n)).pred := by
    unfold wordBits; rw [← pow_succ']; exact congrArg (2 ^ ·) (Nat.succ_pred_eq_of_pos c0).symm
  refine ⟨?_, c0⟩
  rw [e]; unfold gridN at h ⊢; omega

theorem draw_safe (w : Wide σ K e a c (2 * roomG K e a c) n B) : C.RangeLIS.BelowHalf.Odds.drawS.Safe σ a c n ω := by
  have d := w.count (draws_le a c n B) (by unfold roomG; omega)
  have l := w.count (m := 2 ^ 10 * (n + B + 2)) (k := 10) (i := 1) (by rw [pow_one]) (by unfold roomG; omega)
  obtain ⟨b1, b2⟩ := word_le n
  have x : 2 * a + c + 12 ≤ (2 * a + c + 12) * wordBits n := Nat.le_mul_of_pos_right _ b2
  unfold numDraws at d
  have v : (digitsS (64 * n + 127)).val = wordBits n := by rw [(digitsS_spec _).1, Odds.size_eq]
  refine ⟨w.small _ (by omega), w.small _ (by omega), digits_safe w.small (by omega), w.small _ (by omega), w.small _ (by omega), w.small _ (by omega), fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩
  all_goals rw [hy, v]
  · exact w.small _ (by omega)
  · exact w.small _ (by omega)
  · exact words_safe w.small (by omega) _ _

/-- **Preprocessing computes the parameters**: everything of `hStart` but the first epoch. -/
theorem start_numbers (w : Wide σ K e a c (2 * roomG K e a c) n B) (hn : 1 ≤ n) {own : Array (Option ℕ)} (ho : own.size ≤ 12 * n)
    (renew : ∀ M : Array (Option ℕ), M.toList = own.toList → C.RangeLIS.BelowHalf.Frame.Layers.eRenew.Safe σ (Env.std n (side n) (2 * own.size) (drawS a c n ω).val) M (Below.dom σ) (Below.dom σ)) :
    C.RangeLIS.BelowHalf.Frame.Layers.hStart.Safe σ K e a c ω n own := by
  have l := w.count (m := 2 ^ 10 * (n + B + 2)) (k := 10) (i := 1) (by rw [pow_one]) (by unfold roomG; omega)
  have m := w.limits.1
  obtain ⟨p, -, q⟩ := limits_size K e hn
  have s2 := Scale.two_le_side n
  have pj : ∀ j ≤ 9, side n ^ j ≤ σ.lim := fun j hj => (p j hj).trans (by omega)
  have dg : (digitsS (n + 2)).val = lg n := by rw [(digitsS_spec _).1, size_lg]
  have sd : (Scale.sideS (lg n) n).val = side n := (Scale.sideS_spec n).1
  have lg1 : 1 ≤ lg n := by unfold lg; omega
  -- the limits, without and with the powers of the side
  have big : ∀ j ≤ 9, K * lg n ^ e * side n ^ j + 1 ≤ σ.lim := fun j hj => by
    have a1 : K * lg n ^ e * side n ^ j ≤ K * lg n ^ e * side n ^ 9 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hj)
    change K * lg n ^ e * side n ^ 9 ≤ 2 ^ 9 * _ at q
    omega
  have k0 : σ.fits ((K * lg n ^ e : ℕ) : ℤ) = true := w.small _ (by have := big 0 (by norm_num); rw [pow_zero, Nat.mul_one] at this; omega)
  have k4 : σ.fits ((K * lg n ^ e * side n ^ 4 : ℕ) : ℤ) = true := w.small _ (by have := big 4 (by norm_num); omega)
  have k9 : K * lg n ^ e * (side n ^ 4 * side n ^ 5) + 1 ≤ σ.lim := by rw [← pow_add]; exact big 9 (by norm_num)
  have le : lg n ^ e ≤ σ.lim := by
    have a1 : lg n ^ e ≤ (n + B + 2) ^ e := Nat.pow_le_pow_left (by have := Nat.log_lt_self 2 (show n + 2 ≠ 0 by omega); unfold lg; omega) _
    have := w.count (m := lg n ^ e) (k := 0) (i := e) (by rw [pow_zero, Nat.one_mul]; exact a1) (by unfold roomG; omega)
    omega
  refine ⟨draw_safe w, w.small _ (by omega), digits_safe w.small (by omega), ?_, ?_, ?_, ?_, ?_, w.small _ (by omega), ?_, w.tight, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ rfl; exact side_safe w.small hn (by omega) _
  · rintro _ rfl; rw [dg]; exact pow_safe w.small lg1 le
  · rintro _ rfl _ rfl; rw [dg, sd]; exact pow_safe w.small (by omega) (pj 4 (by norm_num))
  · rintro _ rfl _ rfl; rw [dg, sd]; exact pow_safe w.small (by omega) (pj 6 (by norm_num))
  · rintro _ rfl _ rfl; rw [dg, sd]; exact pow_safe w.small (by omega) (pj 5 (by norm_num))
  · rintro _ rfl _ rfl _ rfl; rw [dg, sd, (powS_spec _ _).1, ← pow_add]; exact w.small _ (pj 8 (by norm_num))
  · rintro _ rfl _ rfl; rw [dg, (powS_spec _ _).1]; exact k0
  · rintro _ rfl _ rfl _ rfl _ rfl; rw [dg, sd, (powS_spec _ _).1, (powS_spec _ _).1, ← pow_add]; exact w.small _ (pj 9 (by norm_num))
  · rintro _ rfl _ rfl _ rfl _ rfl _ rfl; rw [dg, sd, (powS_spec _ _).1, (powS_spec _ _).1, (powS_spec _ _).1]; exact w.small _ (by omega)
  · rintro _ rfl _ rfl _ rfl _ rfl _ rfl; rw [dg, sd, (powS_spec _ _).1, (powS_spec _ _).1, (powS_spec _ _).1]; exact k9
  · rintro _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl -
    simp only [dg, sd, (powS_spec _ _).1, ← pow_two]
    exact renew _ (by rw [(copy_spec own).1])
  · rintro _ rfl _ rfl; rw [dg, (powS_spec _ _).1]; exact k0
  · rintro _ rfl _ rfl _ rfl _ rfl; rw [dg, sd, (powS_spec _ _).1, (powS_spec _ _).1]; exact k4
  · rintro _ rfl _ rfl; rw [dg, (powS_spec _ _).1]; exact k0
  · rintro _ rfl _ rfl _ rfl _ rfl; rw [dg, sd, (powS_spec _ _).1, (powS_spec _ _).1]; exact k4

end RangeLIS.Machine.BelowJoin
