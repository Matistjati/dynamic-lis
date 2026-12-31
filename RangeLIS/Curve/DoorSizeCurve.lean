import RangeLIS.Curve.DoorSizeRoot
import RangeLIS.Curve.DoorSizeRun
import RangeLIS.Curve.DoorSizeText
import RangeLIS.Curve.WECurve

/-!
# The size of the stored numbers, part 19: with the theorem for the whole curve

**Paper:** `sec:formal`, "The size of the numbers".

**`curve_sized_root`** (`curve_sized`, with all groups inside, is in `DoorSizeFull.lean`): the theorem of the paper (`CurveText`) and the size of the stored numbers, **for the same program and with one choice of the constants for which both hold** (`curve_text` hides its constants behind an `∃`).
For all real `0 < a ≤ 1`, `ε > 0`, `B ≥ 1` there are constants and one exponent `e`, such that for every `n ≥ 2` the bounds of `CurveText` hold (`CurveBounds`), and for `n ≥ n₀` and every adversary:

1. **For every outcome of the random bits**, after `t` operations, for every `t`: all numbers of the file and of the frame are at most `(n+t+2)^e` (`FrameIn`).
2. **With probability at least `1 - n^(-B)`**, for `t ≤ n^B`: all answers of the first `t` operations are right (the event of `CurveText`), **and** after each `s ≤ t` of them there is a group, and those of its numbers that `GroupIn` names are at most `(n+s+2)^e`.

| covered | where |
|---|---|
| file (without the values of the array), size of the grid, random integers, limits, mirror, date, age, used, credit | 1 |
| of the outermost group: parameters, clock, logs (all fields), base of each generation, dates of `fam` and `opens` | 2 |
| of its small triangles and small terms: tables, dates and lengths of logs, tries, sites, parts, layers, terms | 2 |

**NOT in the theorem:**
* the values of the array (they are the user's) and the lengths of lists and arrays, which are bounded only in some places;
* the **large high and low cells**, and so every group inside of them;
* the **searches** (`names` of a generation);
* the **contents of an opening** (only its date is covered);
* in the small cells: the versions of terms and selectors in their logs, and `turned`;
* numbers held by functions in the state;
* numbers during one operation: the theorem speaks of the states between operations only;
* the group on a tape that is not good;
* `n < n₀`: there the state is the array alone.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Size

open DynLIS.CubeOuter (lg)
open RangeLIS.BelowHalf.Odds (tapes)
open RangeLIS.Headline (prob)
open RangeLIS.PaperText.E (Adversary AllRight arr policy policy_valid)
open RangeLIS.PaperText.Below (bits)
open RangeLIS.PaperText.Below.TextFile (FileT)
open RangeLIS.Curve.Ind RangeLIS.Curve.Top
open RangeLIS.Curve.Ind.Comp (theStep theTools the_parts)

/-- The numbers of the file and of the frame are at most `M`; `live` (the group), the array values and lengths are not looked at. -/
def FrameIn {A : Maker} (M : ℕ) (σ : FileT × Frame A) : Prop := stateN (M : ℤ) M M M σ

/-- There is a group, and its covered numbers (`GroupIn`) are at most `M`. -/
def LiveIn (P : Rates.Plan) (b n M : ℕ) (F : Frame (rootMaker (theStep b) (P.par n) noMaker (P.stage n b))) : Prop :=
  ∃ s, F.live = some s ∧ ∃ m ≤ M, ∃ now ≤ M, RootIn P b n (m : ℤ) now s

theorem depth_pos {P : Rates.Plan} (h : P.Ok) : 0 < P.depth := by
  unfold Rates.Plan.Ok at h
  unfold Rates.Plan.depth
  cases hP : P.side with
  | left =>
    rw [hP] at h
    have q2 : (P.α : ℝ) ≤ 1 / 3 := by
      have : ((P.α : ℚ) : ℝ) ≤ ((1 / 3 : ℚ) : ℝ) := by exact_mod_cast h.1.2
      push_cast at this; exact this
    have q3 : (0 : ℝ) < P.s := by exact_mod_cast h.2.1.1
    exact mul_pos (by linarith) (by positivity)
  | right =>
    rw [hP] at h
    have q2 : (P.α : ℝ) < 1 / 2 := by
      have : ((P.α : ℚ) : ℝ) < ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast h.1.2
      push_cast at this; exact this
    have q3 : (0 : ℝ) < P.s := by exact_mod_cast h.2.1.1
    exact mul_pos (by linarith) (by positivity)
  | wide => norm_num

/-- **The step from the good state to the powers**: `D ≤ (n+s+2)^i` is the bound of the frame for the date. -/
theorem live_sized (b : ℕ) : ∃ b₁ : ℕ, ∀ (P : Rates.Plan) (n s i : ℕ) (cap : Caps) (F : Frame (rootMaker (theStep b) (P.par n) noMaker (P.stage n b))), P.Fits b ((2 * bits n) ^ b₁) n → cap.E ≤ n → GoodAt cap b n F →
    F.date ≤ (n + s + 2) ^ i → LiveIn P b n ((n + s + 2) ^ (4 * i + 50)) F := by
  obtain ⟨b₁, h⟩ := root_sized b
  refine ⟨b₁, fun P n s i cap F hF hE g hd => ?_⟩
  obtain ⟨W, D, m, rfl, hW, hχ, hk, hE1, T⟩ := g
  rw [T.date] at hd
  obtain ⟨y, qy⟩ : ∃ y, y = W.n + s + 2 := ⟨_, rfl⟩
  rw [← qy] at hd ⊢
  have y2 : 2 ≤ y := by omega
  have up : ∀ {i j : ℕ}, i ≤ j → y ^ i ≤ y ^ j := fun h => Nat.pow_le_pow_right (by omega) h
  have e1 : (D / cap.E + 1) * cap.E ≤ D + cap.E := by rw [Nat.succ_mul]; exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  have twice : y ^ i + y ^ 9 ≤ y ^ (i + 10) := by
    have a : y ^ i ≤ y ^ (i + 9) := up (by omega)
    have c : y ^ 9 ≤ y ^ (i + 9) := up (by omega)
    calc y ^ i + y ^ 9 ≤ y ^ (i + 9) * 2 := by omega
      _ ≤ y ^ (i + 9) * y := Nat.mul_le_mul_left _ y2
      _ = _ := by ring
  have n9 : (W.n + 2) ^ 9 ≤ y ^ 9 := Nat.pow_le_pow_left (by omega) 9
  have n13 : 13 * W.n + 2 ≤ y ^ 9 := by
    have : 2 ^ 8 ≤ y ^ 8 := Nat.pow_le_pow_left y2 8
    calc 13 * W.n + 2 ≤ 2 ^ 8 * y := by omega
      _ ≤ y ^ 8 * y := Nat.mul_le_mul_right _ this
      _ = _ := by ring
  have now : (D / cap.E + 1) * cap.E ≤ y ^ (i + 10) := by omega
  have g := h P W cap.E (D / cap.E) (D % cap.E) hF hW hχ hk (Nat.mod_lt _ hE1).le ((y ^ (i + 10) : ℕ) : ℤ) (by exact_mod_cast n9.trans (by omega)) (by exact_mod_cast (by omega : 12 * W.n + cap.E + 2 ≤ y ^ (i + 10))) (by exact_mod_cast now)
  have big : 540 * (y ^ (i + 10)) ^ 4 ≤ y ^ (4 * i + 50) := by
    have : 2 ^ 10 ≤ y ^ 10 := Nat.pow_le_pow_left y2 10
    calc 540 * (y ^ (i + 10)) ^ 4 ≤ y ^ 10 * (y ^ (i + 10)) ^ 4 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  exact ⟨_, T.live, _, big, _, now.trans (up (by omega)), by exact_mod_cast g⟩

/-- `(23a)` with the slack that the group needs, for large `n`. -/
theorem fits_large {P : Rates.Plan} (hO : P.Ok) {b : ℕ} (hb : 1 < b * P.depth) (b₁ : ℕ) : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n, n₀ ≤ n → P.Fits b ((2 * bits n) ^ b₁) n := by
  obtain ⟨n₀, h0, h⟩ := Rates.plan_ok hO hb (c := 14 ^ b₁ + 1) (by have := Nat.one_le_pow b₁ 14 (by norm_num); omega) b₁
  refine ⟨n₀, h0, fun n hn => ?_⟩
  have F := h n hn
  have le : (2 * bits n) ^ b₁ ≤ (14 ^ b₁ + 1) * lg n ^ b₁ := (Rates.bits_pow n b₁).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  exact ⟨F.n1, F.par.mono le, F.stage.mono le, F.deep, F.rank, F.epoch⟩

theorem frame_date {A : Maker} {Z : ℤ} {C D Q : ℕ} {F : Frame A} (h : frameN Z C D Q F) : F.date ≤ D := by
  cases F; exact h.2.2.2.1

/-- A statement about the group in the frame, for a bound `M`. -/
abbrev LiveProp := ∀ (P : Rates.Plan) (b n _M : ℕ), Frame (rootMaker (theStep b) (P.par n) noMaker (P.stage n b)) → Prop

/-- **What is said about the sizes**, for one `n`: `S` is the program, `e` the exponent, `Live` what is said about the group. -/
def SizeBoundsOf (Live : LiveProp) (P : Rates.Plan) (b n : ℕ) (cap : Caps) (B : ℝ) (e : ℕ) : Prop :=
  let S := curveService (rootMaker (theStep b) (P.par n) noMaker (P.stage n b)) b cap
  ∀ (A : ℕ → ℤ) (adv : Adversary), (∀ seen, (adv seen).In n) →
    let after := fun w t => (S.reach (policy adv) t (S.start w (arr n A)).val []).1
    (∀ w t, FrameIn ((n + t + 2) ^ e) (after w t)) ∧
    ∀ t : ℕ, (t : ℝ) ≤ (n : ℝ) ^ B → 1 - (n : ℝ) ^ (-B) ≤ prob (tapes (tapeBits b n)) fun w =>
      AllRight (PaperText.E.play S adv t (S.start w (arr n A)).val A []) ∧ ∀ s ≤ t, Live P b n ((n + s + 2) ^ e) (after w s).2

/-- The same with `LiveIn`: the covered numbers of the outermost group. -/
abbrev SizeBounds := SizeBoundsOf LiveIn

/-- `Live` holds in every good state, in every power from `f i` on, if the date is at most the `i`-th power. -/
def GoodLive (Live : LiveProp) : Prop := ∀ b : ℕ, 1 ≤ b → ∃ (b₁ : ℕ) (f : ℕ → ℕ), ∀ (P : Rates.Plan) (n s i e : ℕ) (cap : Caps) (F : Frame (rootMaker (theStep b) (P.par n) noMaker (P.stage n b))),
  P.Fits b ((2 * bits n) ^ b₁) n → cap.E ≤ n → GoodAt cap b n F → F.date ≤ (n + s + 2) ^ i → f i ≤ e → Live P b n ((n + s + 2) ^ e) F

theorem live_good : GoodLive LiveIn := fun b _ => by
  obtain ⟨b₁, h⟩ := live_sized b
  refine ⟨b₁, fun i => 4 * i + 50, fun P n s i e cap F a1 a2 a3 a4 a5 => ?_⟩
  obtain ⟨g, q, m, hm, t, ht, r⟩ := h P n s i cap F a1 a2 a3 a4
  have up : (n + s + 2) ^ (4 * i + 50) ≤ (n + s + 2) ^ e := Nat.pow_le_pow_right (by omega) a5
  exact ⟨g, q, m, hm.trans up, t, ht.trans up, r⟩

theorem FrameIn.mono {A : Maker} {M M' : ℕ} {σ : FileT × Frame A} (h : FrameIn M σ) (hM : M ≤ M') : FrameIn M' σ := by
  have hZ : (M : ℤ) ≤ (M' : ℤ) := by exact_mod_cast hM
  obtain ⟨T, F⟩ := σ
  obtain ⟨h1, h2⟩ := h
  refine ⟨file_mono hZ h1, ?_⟩
  obtain ⟨⟨X, n, χ⟩, ⟨E, U, V, Q⟩, mirror, date, age, used, credit, live⟩ := F
  obtain ⟨⟨a1, a2, a3⟩, ⟨c1, c2, c3, c4⟩, m, d, g, u, r⟩ := h2
  exact ⟨⟨a1.trans hZ, a2.trans hZ, fun x hx => (a3 x hx).trans hZ⟩, ⟨c1.trans hM, c2.trans hM, c3.trans hM, c4.trans hM⟩, fun p hp => (m p hp).trans hZ, d.trans hM, g.trans hM, u.trans hM, r.trans hM⟩

/-- **All large `n`**: the bounds of `CurveText` and the sizes, with the same constants. -/
theorem sized_large {Live : LiveProp} (hLive : GoodLive Live) {a ε B : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hε : 0 < ε) (hB : 1 ≤ B) :
    ∃ (P : Rates.Plan) (b c k : ℕ) (C D : ℝ) (n₀ e : ℕ), 0 ≤ D ∧ ∀ n, n₀ ≤ n → let M := rootMaker (theStep b) (P.par n) noMaker (P.stage n b)
      CurveBounds (curveText theStep P b c k C a ε n) (Top.Sized.stored ⟨curveText theStep P b c k C a ε n, Moments M b (capsOf P c k C a ε n) n⟩) B D (tapeBits b n) n ((n : ℝ) ^ (1 + ε)) ((n : ℝ) ^ a) ((n : ℝ) ^ (Rates.curve a + ε)) ∧
      SizeBoundsOf Live P b n (capsOf P c k C a ε n) B e := by
  obtain ⟨P, B₀, hO, h⟩ := Rates.rates_full ha ha' hε
  have d0 := depth_pos hO
  obtain ⟨b, hb⟩ : ∃ b, b = max (max B₀ (⌈1 / P.depth⌉₊ + 1)) (⌈B⌉₊ + 3) := ⟨_, rfl⟩
  have hb' : 1 < b * P.depth := by
    have b1 : (1 / P.depth : ℝ) ≤ ⌈1 / P.depth⌉₊ := Nat.le_ceil _
    have b2 : ((⌈1 / P.depth⌉₊ + 1 : ℕ) : ℝ) ≤ b := by exact_mod_cast (by omega : ⌈1 / P.depth⌉₊ + 1 ≤ b)
    push_cast at b2
    rw [← div_lt_iff₀ d0]; linarith
  obtain ⟨b₁, f, live⟩ := hLive b (by omega)
  obtain ⟨n₁, -, fits⟩ := fits_large hO hb' b₁
  obtain ⟨C, L, c, k, n₀, hC, -, hL, h⟩ := h b (by omega) (Ψ := Comp.sense (theTools b) b) (the_parts fun {N A A' Z Z' W r κ₀ K k D π t κ κ'} => Quest.lent_layer_is) 20 2 2
  obtain ⟨i, frame⟩ := curveText_frame_small (C + 260 * L + 13) a ε
  obtain ⟨K₁, K₁0, l1⟩ := Rates.lg_small 6 hε
  obtain ⟨K₂, K₂0, l2⟩ := Rates.lg_small 2 ha
  have hC' : 0 < C + 260 * L + 13 := by positivity
  have big0 : 0 ≤ bigK b (C + 260 * L + 13) (K₁ + K₂) := by
    unfold bigK
    have : (0 : ℝ) ≤ 10 * (drawC b : ℝ) + 1700 := add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (by norm_num)
    have := mul_nonneg (by positivity : 0 ≤ K₁ + K₂) this
    linarith
  refine ⟨P, b, c, k, C + 260 * L + 13, bigK b (C + 260 * L + 13) (K₁ + K₂), max (max n₀ n₁) 96, f i + i, big0, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have F : Few a ε (K₁ + K₂) n := ⟨hn1, by positivity, (l1 n hn1).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)), (l2 n hn1).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))⟩
  obtain ⟨⟨e1, e2, e3⟩, r⟩ := h n (by omega)
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have good : ∀ (A : ℕ → ℤ) (adv : Adversary) (valid : ∀ seen, (adv seen).In n) (t : ℕ), (t : ℝ) ≤ (n : ℝ) ^ B → _ := fun A adv valid t ht =>
    le_trans (sub_le_sub_left (Real.rpow_le_rpow_of_exponent_le n1 (neg_le_neg ((Nat.le_ceil B).trans (by exact_mod_cast (by omega : ⌈B⌉₊ ≤ b))))) 1)
      (good_prob (Ψ := Comp.sense (theTools b) b) hC hL hε hn1 e1 e3 r A valid (enough hB (by omega) (by omega) e2 ht A))
  have fr : ∀ (A : ℕ → ℤ) (adv : Adversary) (valid : ∀ seen, (adv seen).In n) (w : List Bool) (t : ℕ), _ := fun A adv valid w t => by
    have := frame theStep P b c k (arr n A) (by rw [PaperText.E.length_arr]; exact hn1) (by rw [PaperText.E.length_arr]; exact e2) w (policy adv) (by rw [PaperText.E.length_arr]; exact policy_valid valid) t
    rw [PaperText.E.length_arr] at this
    exact this
  refine ⟨fun A adv valid => ⟨fun t ht => ?_, fun w _ => ⟨start_time F hε hC' A w, fun t => ⟨moments F hε hC' A ha valid w t, fun x hx l r e => ?_, fun m => assign_time F hε hC' A ha valid w t m⟩⟩⟩, fun A adv valid => ⟨fun w t => ?_, fun t ht => ?_⟩⟩
  · exact (good A adv valid t ht).trans (prob_more _ fun w hw => hw.1)
  · obtain ⟨s1, -, -⟩ := start_keeps (rootMaker (theStep b) (P.par n) noMaker (P.stage n b)) b (capsOf P c k (C + 260 * L + 13) a ε n) w (PaperText.Below.TextFile.buildT (arr n A)).val.keys.size (PaperText.Below.TextFile.buildT (arr n A)).val.own
    exact query_time F hε hC' (curve_nonneg ha') ((times_every (B := b) valid t ((curveText theStep P b c k (C + 260 * L + 13) a ε n).start w (arr n A)).val A [] s1).1 x hx l r e)
  · exact FrameIn.mono (fr A adv valid w t) (Nat.pow_le_pow_right (by omega) (by omega))
  · exact (good A adv valid t ht).trans (prob_more _ fun w hw => ⟨hw.1, fun s hs => live P n s i _ _ _ (fits n (by omega)) e2 (hw.2 s hs) (frame_date (fr A adv valid w s).2) (Nat.le_add_right _ _)⟩)

/-- **The theorem for the whole curve, with the size of the stored numbers**, for every statement `Live` about the group that holds in good states. -/
theorem curve_sized_of {Live : LiveProp} (hLive : GoodLive Live) : ∀ a ε B : ℝ, 0 < a → a ≤ 1 → 0 < ε → 1 ≤ B → ∃ (P : Rates.Plan) (b c k : ℕ) (C D : ℝ) (n₀ e : ℕ), ∀ n : ℕ, 2 ≤ n →
    ((tapeBits b n : ℝ) ≤ D * Real.logb 2 n ^ 6 ∧
      CurveBounds (wholeText theStep P b c k C a ε n₀ n).S (wholeText theStep P b c k C a ε n₀ n).stored B D (tapeBits b n) n ((n : ℝ) ^ (1 + ε)) ((n : ℝ) ^ a) ((n : ℝ) ^ (Rates.curve a + ε))) ∧
    (n₀ ≤ n → (wholeText theStep P b c k C a ε n₀ n).S = curveText theStep P b c k C a ε n ∧ SizeBoundsOf Live P b n (capsOf P c k C a ε n) B e) := by
  intro a ε B ha ha' hε hB
  obtain ⟨P, b, c, k, C, D, n₀, e, D0, h⟩ := sized_large hLive ha ha' hε hB
  have g0 : (0 : ℝ) ≤ 7 * drawC b * 3 ^ 6 := mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (by norm_num)
  have s0 : 0 ≤ scratchK n₀ := Nat.cast_nonneg _
  refine ⟨P, b, c, k, C, D + scratchK n₀ + 7 * drawC b * 3 ^ 6, n₀, e, fun n hn => ⟨⟨(tape_len hn).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)), ?_⟩, fun hl => ⟨?_, (h n hl).2⟩⟩⟩
  · have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have c0 := curve_nonneg ha'
    have x1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 + ε) := Real.one_le_rpow n1 (by linarith)
    have x2 : (1 : ℝ) ≤ (n : ℝ) ^ a := Real.one_le_rpow n1 ha.le
    have x3 : (1 : ℝ) ≤ (n : ℝ) ^ (Rates.curve a + ε) := Real.one_le_rpow n1 (by linarith)
    unfold wholeText
    by_cases hs : n < n₀
    · rw [ite_eq_left hs]
      exact (scratch_bounds (by omega) hs B x1 x2 x3).more (by linarith) (by linarith) (by linarith) (by linarith)
    · rw [ite_eq_right hs]
      exact (h n (by omega)).1.more (by linarith) (by linarith) (by linarith) (by linarith)
  · unfold wholeText
    rw [ite_eq_right (by omega)]

/-- **The theorem for the whole curve, with the size of the stored numbers**, for the program `theStep` and the same constants.  What is covered and what is **not**: see the head of this file. -/
theorem curve_sized_root : ∀ a ε B : ℝ, 0 < a → a ≤ 1 → 0 < ε → 1 ≤ B → ∃ (P : Rates.Plan) (b c k : ℕ) (C D : ℝ) (n₀ e : ℕ), ∀ n : ℕ, 2 ≤ n →
    ((tapeBits b n : ℝ) ≤ D * Real.logb 2 n ^ 6 ∧
      CurveBounds (wholeText theStep P b c k C a ε n₀ n).S (wholeText theStep P b c k C a ε n₀ n).stored B D (tapeBits b n) n ((n : ℝ) ^ (1 + ε)) ((n : ℝ) ^ a) ((n : ℝ) ^ (Rates.curve a + ε))) ∧
    (n₀ ≤ n → (wholeText theStep P b c k C a ε n₀ n).S = curveText theStep P b c k C a ε n ∧ SizeBounds P b n (capsOf P c k C a ε n) B e) :=
  curve_sized_of live_good

end RangeLIS.Curve.Size
