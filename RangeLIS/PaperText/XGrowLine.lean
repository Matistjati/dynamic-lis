import RangeLIS.PaperText.XGrowInner
import RangeLIS.PaperText.XGrowMem
import RangeLIS.PaperText.XGapLine

/-!
# Paper 1 for lists of any length

**`grow_ranges`** (`GrowRanges`, cor:growth for cor:indel (a)): `grow_all` for the deterministic structure of thm:worst.  It reads no random bits, and the probability of a wrong answer is `0`; so every answer is right.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.XGap
open Steps Gap
open RangeLIS.PivotAlg (lg)
open RangeLIS.Headline (prob)
open RangeLIS.BelowHalf.Odds (tapes mem_tapes card_tapes)

theorem quiet_play {α ε : Type} (V : Dyn Unit α ε) (W : World α ε) : ∀ (qs : List (Op ε)) (σ : V.State) (a : α), playOn (quietV V) W σ a qs = playOn V W σ a qs
  | [], _, _ => rfl
  | .edit e :: qs, σ, a => congrArg (List.cons _) (quiet_play V W qs (V.edit σ e).val (W.after a e))
  | .ask _ _ :: qs, σ, a => congrArg (List.cons _) (quiet_play V W qs σ a)

/-- A deterministic structure, with a list of random bits that it does not read. -/
theorem quiet_fixed {V : Dyn Unit Arr (ℕ × Option ℤ)} {Init : Arr → Prop} {Ok : Op (ℕ × Option ℤ) → Prop} {T k : ℕ} {P U Q : ℝ} (F : Fixed V cellsW Init Ok {()} T 0 P U Q) : Fixed (quietV V) cellsW Init Ok (tapes k) T 0 P U Q where
  right a ha qs hq hl := by
    have h1 : AllRight cellsW (playOn V cellsW (V.start () a).val a qs) := prob_unit (p := fun ω => AllRight cellsW (playOn V cellsW (V.start ω a).val a qs)) (F.right a ha qs hq hl)
    rw [sub_zero, ← prob_all k]
    refine prob_up _ fun w _ => ?_
    change AllRight cellsW (playOn (quietV V) cellsW (V.start () a).val a qs)
    rwa [quiet_play]
  start w _ a ha := F.start () (Finset.mem_singleton_self _) a ha
  edits w _ a ha qs hq := by
    have := F.edits () (Finset.mem_singleton_self _) a ha qs hq
    rw [← quiet_play V cellsW qs (V.start () a).val a] at this; exact this
  asks w _ a ha qs hq := by
    have := F.asks () (Finset.mem_singleton_self _) a ha qs hq
    rw [← quiet_play V cellsW qs (V.start () a).val a] at this; exact this

/-- `a` in thm:worst, for one number `N` of places: every single assignment, and the insertions and deletions by themselves. -/
theorem inner_line {K R ε a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) (hε : 0 < ε)
    (h : ∀ a : ℝ, 0 ≤ a → a ≤ 1 → ∀ (A : Arr) (n E : ℕ), A.length = n → E = ⌈((n : ℝ) + 1) ^ a⌉₊ → ((((worV E).start () A).cost : ℕ) : ℝ) ≤ K * ((n : ℝ) + 1) ^ (1 + ε / 2) ∧ ∀ ops,
      (∀ l r, ((worV E).ask (afterV (worV E) A ops) l r).val = rangeLis (opsApply A ops) l r ∧ (((worV E).ask (afterV (worV E) A ops) l r).cost : ℝ) ≤ K * ((n : ℝ) + 1) ^ (a + ε / 2)) ∧
      ∀ o, (((worV E).edit (afterV (worV E) A ops) o).cost : ℝ) ≤ K * ((n : ℝ) + 1) ^ (1 - a + ε / 2))
    {N : ℕ} (hN : 1 ≤ N) (T : ℕ)
    (hR : let U := |K| * ((slotN N : ℝ) + 1) ^ (1 - a + ε / 2)
      |K| * ((slotN N : ℝ) + 1) ^ (1 + ε / 2) + 240 * N ≤ R * ((N : ℝ) + 1) ^ (1 + ε) ∧ |K| * ((slotN N : ℝ) + 1) ^ (a + ε / 2) + 2 * lg N + 4 ≤ R * ((N : ℝ) + 1) ^ (a + ε) ∧
      U + 4 * lg N + 23 ≤ R * ((N : ℝ) + 1) ^ (1 - a + ε) ∧ 5 * lg N ^ 2 * (U + 17) + 4 * lg N + 6 ≤ R * ((N : ℝ) + 1) ^ (1 - a + ε)) :
    Inner (gapV (quietV (worV ⌈((slotN N : ℝ) + 1) ^ a⌉₊)) N) (fun _ => True) Edit.moves N 0 T 0 (R * ((N : ℝ) + 1) ^ (1 + ε)) (R * ((N : ℝ) + 1) ^ (1 - a + ε)) (R * ((N : ℝ) + 1) ^ (a + ε)) := by
  obtain ⟨r1, r2, r4, r5⟩ := hR
  set E := ⌈((slotN N : ℝ) + 1) ^ a⌉₊
  have up : ∀ x : ℝ, K * ((slotN N : ℝ) + 1) ^ x ≤ |K| * ((slotN N : ℝ) + 1) ^ x := fun x => mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)
  have single : ∀ A : Arr, A.length = slotN N → ∀ qs, EditsLe (playOn (worV E) cellsW ((worV E).start () A).val A qs) (|K| * ((slotN N : ℝ) + 1) ^ (1 - a + ε / 2)) := fun A hA qs =>
    det_single (worV E) (a := A) (fun ops o => (((h a h0 h1 A _ E hA rfl).2 ops).2 o).trans (up _)) qs []
  have F := quiet_fixed (k := 0) (det_fixed (worV E) (N := slotN N) (T := T * (5 * lg N ^ 2 + 1)) (P := |K| * ((slotN N : ℝ) + 1) ^ (1 + ε / 2)) (U := |K| * ((slotN N : ℝ) + 1) ^ (1 - a + ε / 2)) (Q := |K| * ((slotN N : ℝ) + 1) ^ (a + ε / 2))
    (fun A hA => (h a h0 h1 A _ E hA rfl).1.trans (up _)) (fun A hA ops l r => ⟨(((h a h0 h1 A _ E hA rfl).2 ops).1 l r).1, (((h a h0 h1 A _ E hA rfl).2 ops).1 l r).2.trans (up _)⟩) (fun A hA qs => sum_edits (single A hA qs)))
  have G := gap_fixed (quietV (worV E)) hN (by positivity) (by positivity) F
  have key : ∀ (u : List Bool) (xs : Arr), xs.length ≤ N → ∀ qs : List (Op Edit), let L := playOn (gapV (quietV (worV E)) N) (listW N) ((gapV (quietV (worV E)) N).start u xs).val xs qs
      SetsLe L (|K| * ((slotN N : ℝ) + 1) ^ (1 - a + ε / 2) + 4 * lg N + 23) ∧ ((moveTimes L).sum : ℝ) ≤ (moveTimes L).length * (5 * lg N ^ 2 * (|K| * ((slotN N : ℝ) + 1) ^ (1 - a + ε / 2) + 17) + 4 * lg N + 6) := fun u xs hx qs => by
    have g := gap_single (quietV (worV E)) (n := N) (U := |K| * ((slotN N : ℝ) + 1) ^ (1 - a + ε / 2)) (by positivity) qs (startG N xs).val ((worV E).start () (cellsOf (startG N xs).val)).val xs (startG_spec hN hx).1
      (by rw [quiet_play]; exact single _ (startG_spec hN hx).1.length_cells _)
    have st : ((gapV (quietV (worV E)) N).start u xs).val = ((startG N xs).val, ((worV E).start () (cellsOf (startG N xs).val)).val) := (gap_start (quietV (worV E)) hN hx u).1
    intro L
    have e : L = playOn (gapV (quietV (worV E)) N) (listW N) ((startG N xs).val, ((worV E).start () (cellsOf (startG N xs).val)).val) xs qs := congrArg (fun s => playOn (gapV (quietV (worV E)) N) (listW N) s xs qs) st
    rw [e]
    refine ⟨g.1, ?_⟩
    have g2 := g.2
    rw [show credit N (startG N xs).val = 0 from (startG_spec hN hx).2.2.1, Nat.cast_zero, mul_zero, zero_add] at g2
    exact (le_add_of_nonneg_right (by positivity)).trans g2
  have N0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  refine ⟨fun xs hx hv qs hq hl => G.right xs ⟨hx, hv⟩ qs hq hl, fun u hu xs hx hv => (G.start u hu xs ⟨hx, hv⟩).trans (by linarith), fun u hu xs hx hv qs hq d hd l r hl => (G.asks u hu xs ⟨hx, hv⟩ qs hq d hd l r hl).trans r2, fun u _ xs hx _ qs _ d hd e he hp => ?_, fun u _ xs hx _ qs _ => ?_⟩
  · cases e with
    | ins i c => cases hp
    | del i => cases hp
    | set i c => exact ((key u xs hx qs).1 d hd i c he).trans r4
  · intro L
    rw [psum_steps, psum_one]
    exact (key u xs hx qs).2.trans (mul_le_mul_of_nonneg_left r5 (Nat.cast_nonneg _))

/-- `2 ℓ + 1 ≤ 15 (m + 1)`: "a constant factor". -/
theorem pow_near {ε x y : ℝ} {k m : ℕ} (hε : 0 < ε) (h0 : 0 ≤ x) (h1 : x ≤ 1 + ε) (hy : x ≤ y) (h : k ≤ 15 * (m + 1)) : (k : ℝ) ^ x ≤ 15 ^ (1 + ε) * ((m : ℝ) + 1) ^ y := by
  have h' : (k : ℝ) ≤ 15 * ((m : ℝ) + 1) := by exact_mod_cast h
  have m1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  calc (k : ℝ) ^ x ≤ (15 * ((m : ℝ) + 1)) ^ x := Real.rpow_le_rpow (Nat.cast_nonneg _) h' h0
    _ = 15 ^ x * ((m : ℝ) + 1) ^ x := Real.mul_rpow (by norm_num) (by positivity)
    _ ≤ _ := mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by norm_num) h1) (Real.rpow_le_rpow_of_exponent_le m1 hy) (by positivity) (by positivity)

/-- **cor:growth for cor:indel (a).** -/
theorem grow_ranges : GrowRanges := by
  intro ε hε
  obtain ⟨K, h⟩ := Headline.CorridorWorst.2.2 (ε / 2) (by linarith)
  obtain ⟨R₀, hR⟩ := line_sizes K hε
  obtain ⟨S₀, hS⟩ := cor_indel ε hε
  set R := |R₀|
  set S := |S₀|
  have S0 : 0 ≤ S := abs_nonneg _
  have R0 : 0 ≤ R := abs_nonneg _
  set c : ℝ := 15 ^ (1 + ε)
  have c0 : 0 ≤ c := by positivity
  have c1 : 1 ≤ c := Real.one_le_rpow (by norm_num) (by linarith)
  refine ⟨c * (11 * R + S + 300), fun a h0 h1 => ?_⟩
  intro E xs adv t
  have up : ∀ {x y z : ℝ}, 0 ≤ y → x ≤ R₀ * y → x ≤ R * y := fun hy hx => hx.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hy)
  -- the structures for `2 ℓ` places
  have G : Grows (fun ℓ => quietV (worV ⌈((slotN (2 * ℓ) : ℝ) + 1) ^ a⌉₊)) noBits 1 (fun _ => True) Edit.moves (max 1 xs.length + t + 1) t 0 0
      (fun ℓ => R * (((2 * ℓ : ℕ) : ℝ) + 1) ^ (1 + ε)) (fun ℓ => R * (((2 * ℓ : ℕ) : ℝ) + 1) ^ (1 - a + ε)) (fun ℓ => R * (((2 * ℓ : ℕ) : ℝ) + 1) ^ (a + ε)) (fun ℓ => 2 * (130 + 5 * R) * ((5 * (ℓ + 1) : ℕ) : ℝ) ^ ε)
      (fun m => c * (11 * R + S + 300) * ((m : ℝ) + 1) ^ (1 - a + ε)) (fun m => c * (11 * R + S + 300) * ((m : ℝ) + 1) ^ (a + ε)) := by
    have size : ∀ (x y : ℝ) (ℓ m : ℕ), Near 1 ℓ m → 0 ≤ x → x ≤ 1 + ε → x ≤ y → (((2 * ℓ : ℕ) : ℝ) + 1) ^ x ≤ c * ((m : ℝ) + 1) ^ y := fun x y ℓ m hm hx hx' hy => by
      have := pow_near (k := 2 * ℓ + 1) (m := m) hε hx hx' hy (by have := hm.2; omega)
      rwa [Nat.cast_succ] at this
    have one : ∀ (m : ℕ) (y : ℝ), 0 ≤ y → 1 ≤ c * ((m : ℝ) + 1) ^ y := fun m y hy => by
      have : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ y := Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) m]) hy
      exact one_le_mul_of_one_le_of_one_le c1 this
    refine ⟨le_rfl, fun ℓ hℓ _ => ?_, fun _ _ _ => le_rfl, fun _ he => he, fun ℓ => by positivity, fun ℓ ℓ' hℓ hℓ' hh => ?_, fun ℓ m hm => ?_, fun ℓ m hm => ?_⟩
    · obtain ⟨r1, r2, -, r4, r5⟩ := hR a (2 * ℓ) h0 h1 (by omega)
      exact inner_line h0 h1 hε (fun a h0 h1 A n E hA hE => ⟨(h a h0 h1 A n E hA hE).1, fun ops => ⟨((h a h0 h1 A n E hA hE).2 ops).1, fun o => ((h a h0 h1 A n E hA hE).2 ops).2.1 o.1 o.2⟩⟩) (by omega) t
        ⟨up (z := 0) (by positivity) r1, up (z := 0) (by positivity) r2, up (z := 0) (by positivity) r4, up (z := 0) (by positivity) r5⟩
    · have l1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
      have l2 : (ℓ' : ℝ) ≤ 2 * ℓ := by exact_mod_cast hh
      have half : (ℓ : ℝ) ≤ 2 * ((ℓ / 2 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : ℓ ≤ 2 * (ℓ / 2 + 1))
      set Y := ((5 * (ℓ + 1) : ℕ) : ℝ) ^ ε
      have Y1 : 1 ≤ Y := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ 5 * (ℓ + 1))) hε.le
      have p : (((2 * ℓ' : ℕ) : ℝ) + 1) ^ (1 + ε) ≤ 5 * ℓ * Y := by
        have b0 : (0 : ℝ) < ((2 * ℓ' : ℕ) : ℝ) + 1 := by positivity
        rw [Real.rpow_add b0, Real.rpow_one]
        refine mul_le_mul (by push_cast; linarith) (Real.rpow_le_rpow b0.le ?_ hε.le) (by positivity) (by positivity)
        push_cast; linarith
      have e0 : ((noBits ℓ').cost : ℝ) = 1 := by exact_mod_cast (rfl : (noBits ℓ').cost = 1)
      have e1 : ((noBits ℓ').val : ℝ) = 0 := by exact_mod_cast (rfl : (noBits ℓ').val = 0)
      rw [e0, e1]
      have e3 : (ℓ : ℝ) ≤ ℓ * Y := le_mul_of_one_le_right (by linarith) Y1
      calc _ ≤ 130 * (ℓ * Y) + R * (5 * ℓ * Y) := by linarith [mul_le_mul_of_nonneg_left p R0]
        _ = (130 + 5 * R) * (ℓ * Y) := by ring
        _ ≤ (130 + 5 * R) * (2 * ((ℓ / 2 + 1 : ℕ) : ℝ) * Y) := by gcongr
        _ = _ := by ring
    · have s1 := size (1 - a + ε) (1 - a + ε) ℓ m hm (by linarith) (by linarith) le_rfl
      have s2 := pow_near (k := 5 * (ℓ + 1)) (m := m) (x := ε) (y := 1 - a + ε) hε hε.le (by linarith) (by linarith) (by have := hm.2; omega)
      have s3 := one m (1 - a + ε) (by linarith)
      change _ ≤ c * _ at s2
      calc _ ≤ R * (c * ((m : ℝ) + 1) ^ (1 - a + ε)) + c * ((m : ℝ) + 1) ^ (1 - a + ε) + 2 * (130 + 5 * R) * (c * ((m : ℝ) + 1) ^ (1 - a + ε)) := by gcongr
        _ = (11 * R + 261) * (c * ((m : ℝ) + 1) ^ (1 - a + ε)) := by ring
        _ ≤ (11 * R + S + 300) * (c * ((m : ℝ) + 1) ^ (1 - a + ε)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = _ := by ring
    · have s1 := size (a + ε) (a + ε) ℓ m hm (by linarith) (by linarith) le_rfl
      have s3 := one m (a + ε) (by linarith)
      calc _ ≤ R * (c * ((m : ℝ) + 1) ^ (a + ε)) + c * ((m : ℝ) + 1) ^ (a + ε) := by gcongr
        _ = (R + 1) * (c * ((m : ℝ) + 1) ^ (a + ε)) := by ring
        _ ≤ (11 * R + S + 300) * (c * ((m : ℝ) + 1) ^ (a + ε)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = _ := by ring
  have hv : Vals (fun _ => True) xs := fun _ _ => trivial
  obtain ⟨g1, g2⟩ := grow_all G le_rfl hv (adv := adv) (fun seen => all_ok [adv seen] _ List.mem_cons_self) (t := t) (m := 0) (by omega) (by omega)
  have mem0 : ([] : List Bool) ∈ tapes 0 := mem_tapes.2 rfl
  intro V run
  refine ⟨?_, ?_, (g2 [] mem0).2, ?_⟩
  · have p1 := g1 le_rfl
    rw [mul_zero, sub_zero] at p1
    exact prob_empty p1
  · refine (g2 [] mem0).1.trans ?_
    have e0 : ((noBits (max 1 xs.length)).cost : ℝ) = 1 := by exact_mod_cast (rfl : (noBits (max 1 xs.length)).cost = 1)
    have e1 : ((noBits (max 1 xs.length)).val : ℝ) = 0 := by exact_mod_cast (rfl : (noBits (max 1 xs.length)).val = 0)
    rw [e0, e1]
    have p := pow_near (k := 2 * max 1 xs.length + 1) (m := xs.length) (x := 1 + ε) (y := 1 + ε) hε (by linarith) le_rfl le_rfl (by omega)
    rw [Nat.cast_succ] at p
    have l : ((max 1 xs.length : ℕ) : ℝ) ≤ (xs.length : ℝ) + 1 := by exact_mod_cast (by omega : max 1 xs.length ≤ xs.length + 1)
    have m1 : (1 : ℝ) ≤ (xs.length : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) xs.length]
    have q : (xs.length : ℝ) + 1 ≤ c * ((xs.length : ℝ) + 1) ^ (1 + ε) := by
      calc (xs.length : ℝ) + 1 = ((xs.length : ℝ) + 1) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ ((xs.length : ℝ) + 1) ^ (1 + ε) := Real.rpow_le_rpow_of_exponent_le m1 (by linarith)
        _ ≤ _ := le_mul_of_one_le_left (by positivity) c1
    set Z := c * ((xs.length : ℝ) + 1) ^ (1 + ε)
    have Z0 : 0 ≤ Z := by positivity
    calc _ ≤ R * Z + 6 * Z := by linarith [mul_le_mul_of_nonneg_left p R0]
      _ ≤ (11 * R + S + 300) * Z := by linarith [mul_nonneg R0 Z0, mul_nonneg S0 Z0]
      _ = _ := by simp only [Z]; ring
  · -- the memory
    intro qs
    have len : qs.length = t := by simp only [qs, List.length_map]; exact length_play _ _ adv t _ xs []
    obtain ⟨ℓ, Z, m1, m2, m3⟩ := grow_mem (PM := fun ℓ => S * (((2 * ℓ : ℕ) : ℝ) + 1) ^ (1 + ε)) (mem := fun ℓ _ => memG (fun _ => True) (memW ⌈((slotN (2 * ℓ) : ℝ) + 1) ^ a⌉₊) (2 * ℓ) ()) G
      (fun ℓ hℓ _ _ _ ys hy _ rs _ => by
        have g := (hS a (2 * ℓ) h0 h1 (by omega) ys hy (fun s => rs.getD s.length (.ask 0 0)) rs.length).1.2.2.1
        rw [play_fixed _ _ rs rs _ _ [] rfl, ops_of] at g
        obtain ⟨M, g1, g2⟩ := g
        exact ⟨M, g1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)), g2⟩) t qs len.le [] xs hv (all_ok _) (by rw [len]) (by rw [Nat.mul_zero]; exact Nat.zero_le _)
    refine ⟨Z, m2.trans ?_, m3⟩
    set m := (dataOn freeW xs qs).length
    have p1 := pow_near (k := 2 * ℓ + 1) (m := m) (x := 1 + ε) (y := 1 + ε) hε (by linarith) le_rfl le_rfl (by have := m1.2; omega)
    rw [Nat.cast_succ] at p1
    have p2 := pow_near (k := 5 * (ℓ + 1)) (m := m) (x := 1 + ε) (y := 1 + ε) hε (by linarith) le_rfl le_rfl (by have := m1.2; omega)
    have b0 : (0 : ℝ) < ((5 * (ℓ + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 5 * (ℓ + 1))
    rw [Real.rpow_add b0, Real.rpow_one] at p2
    have half : ((ℓ / 2 + 1 : ℕ) : ℝ) ≤ ((5 * (ℓ + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : ℓ / 2 + 1 ≤ 5 * (ℓ + 1))
    have one : 1 ≤ c * ((m : ℝ) + 1) ^ (1 + ε) := one_le_mul_of_one_le_of_one_le c1 (Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by linarith))
    change _ ≤ c * _ at p1 p2
    set Y := c * ((m : ℝ) + 1) ^ (1 + ε)
    have q1 := mul_le_mul_of_nonneg_left p1 S0
    have q2 : ((ℓ / 2 + 1 : ℕ) : ℝ) * (2 * (130 + 5 * R) * ((5 * (ℓ + 1) : ℕ) : ℝ) ^ ε) ≤ 2 * (130 + 5 * R) * Y := by
      calc _ ≤ ((5 * (ℓ + 1) : ℕ) : ℝ) * (2 * (130 + 5 * R) * ((5 * (ℓ + 1) : ℕ) : ℝ) ^ ε) := mul_le_mul_of_nonneg_right half (by positivity)
        _ = 2 * (130 + 5 * R) * (((5 * (ℓ + 1) : ℕ) : ℝ) * ((5 * (ℓ + 1) : ℕ) : ℝ) ^ ε) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left p2 (by positivity)
    calc _ ≤ S * Y + 3 * Y + 2 * (130 + 5 * R) * Y := by linarith
      _ ≤ (11 * R + S + 300) * Y := by linarith [mul_nonneg R0 (by linarith : (0 : ℝ) ≤ Y)]
      _ = _ := by simp only [Y]; ring

end RangeLIS.PaperText.XGap
