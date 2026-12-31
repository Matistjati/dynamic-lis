import RangeLIS.PaperText.UniformIndel

/-!
# `cor:growth` for the ranges, for one program that computes its periods

**Paper:** `cor:growth` (a section of an earlier version of the text) for `cor:indel`\ref{indel:ranges}: "We build the structure … for at most `2ℓ` places. … (The number `E` of Theorem 1.5 of paper 1 is given for each `ℓ`.)"  Here it is not given: every build computes the period from the number of the cells of its array (`lineT`, `UniformLine.lean`).

**`grow_ranges_uniform`**: the statement of `GrowRanges` (`XGrowSpec.lean`) for this program. The proof is that of `grow_ranges` (`XGrowLine.lean`).
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.PaperText.XGap
open Steps Gap B
open RangeLIS.PivotAlg (lg)
open RangeLIS.Headline (prob)
open RangeLIS.BelowHalf.Odds (tapes mem_tapes card_tapes)

/-- **The deterministic program of paper 1 for lists of any length**, with a program for the period: the same for every build. -/
def growPer (per : ℕ → Steps ℕ) : Dyn (List Bool) Arr Edit := growV (fun _ => quietV (worP per)) noBits 1

/-- Its memory. -/
def GrowPerStores (per : ℕ → Steps ℕ) : Mem (List Bool) Arr Edit := memV (fun _ => quietV (worP per)) noBits 1 (fun _ => True) fun ℓ _ => memG (fun _ => True) (memP per) (2 * ℓ) ()

/-- **`cor:growth` for `cor:indel` (a), for a program that computes its periods.** "Holds without a bound for `m`, if we replace `n` by `m` in the bounds for time and space."  For a list of any length at the start: every answer is right; every single query takes at most `K (m+1)^(a+ε)`, every single operation that assigns to a place
or empties it `K (m+1)^(1-a+ε)`, and the insertions and deletions together at most the sum of `K (m+1)^(1-a+ε)` over them; the start takes `K (m+1)^(1+ε)`, and so many words are stored after the `t` operations and during the next one, for the `m` of that moment. The program reads no random bits.
**It gets the list and three natural numbers**: `n₀`, `r` depend on `ε` only, and `p ≤ r` on `a`, too. -/
theorem grow_ranges_uniform : ∀ ε : ℝ, 0 < ε → ∃ (n₀ r : ℕ) (K : ℝ), ∀ a : ℝ, 0 ≤ a → a ≤ 1 → ∃ p ≤ r,
    ∀ (xs : Arr) (adv : Adv Edit) (t : ℕ), let V := growPer (lineT n₀ p r); let run := play V freeW adv t (V.start [] xs).val xs []
    AllRight freeW run ∧ ((V.start [] xs).cost : ℝ) ≤ K * ((xs.length : ℝ) + 1) ^ (1 + ε) ∧ Cheap Edit.moves (fun m => K * ((m : ℝ) + 1) ^ (1 - a + ε)) (fun m => K * ((m : ℝ) + 1) ^ (a + ε)) run ∧
      let qs := run.map Done.op; ∃ Z : ℕ, (Z : ℝ) ≤ K * (((dataOn freeW xs qs).length : ℝ) + 1) ^ (1 + ε) ∧ GrowPerStores (lineT n₀ p r) [] xs qs Z := by
  intro ε hε
  obtain ⟨n₀, r, K, h⟩ := line_per (half_pos hε)
  obtain ⟨R₀, hR⟩ := line_sizes K hε
  obtain ⟨S₀, hS⟩ := indel_per K hε
  set R := |R₀|
  set S := |S₀|
  have S0 : 0 ≤ S := abs_nonneg _
  have R0 : 0 ≤ R := abs_nonneg _
  set c : ℝ := 15 ^ (1 + ε)
  have c0 : 0 ≤ c := by positivity
  have c1 : 1 ≤ c := Real.one_le_rpow (by norm_num) (by linarith)
  refine ⟨n₀, r, c * (11 * R + S + 300), fun a h0 h1 => ?_⟩
  obtain ⟨p, hp, h⟩ := h a h0 h1
  refine ⟨p, hp, ?_⟩
  set per := lineT n₀ p r
  intro xs adv t
  have up : ∀ {x y z : ℝ}, 0 ≤ y → x ≤ R₀ * y → x ≤ R * y := fun hy hx => hx.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hy)
  -- the structures for `2 ℓ` places
  have G : Grows (fun _ => quietV (worP per)) noBits 1 (fun _ => True) Edit.moves (max 1 xs.length + t + 1) t 0 0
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
      exact inner_per h0 h1 hε h (by omega) t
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
    obtain ⟨ℓ, Z, m1, m2, m3⟩ := grow_mem (PM := fun ℓ => S * (((2 * ℓ : ℕ) : ℝ) + 1) ^ (1 + ε)) (mem := fun ℓ _ => memG (fun _ => True) (memP per) (2 * ℓ) ()) G
      (fun ℓ hℓ _ _ _ ys hy _ rs _ => by
        have g := (hS a per h0 h1 h (2 * ℓ) (by omega) ys hy (fun s => rs.getD s.length (.ask 0 0)) rs.length).1.2.2.1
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

#print axioms RangeLIS.PaperText.XGap.grow_ranges_uniform
