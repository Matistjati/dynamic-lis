import RangeLIS.Machine.CubeFinalLim

/-!
# The probability of a good tape

The tape of `WholeLIS` has `r` words of `w` bits. The random words of the headline theorem (`CubeSpace`) are the first `R ≤ r` of them, and the last `W ≤ w` bits of each (`cut`). If the tape is uniform, so are they:
`card_cut` counts. `table_cut`: the ranks that the program reads from the tape are those of the words `cut ω`. `good_tapes`: at least a fraction `1 - n^(-e)` of all tapes supports the arrays of the run.
No machine occurs here.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.CubeFinal

open DynLIS.CubeOuter (side)
open DirectLIS (repetitions Shared.width Fixed.Supports Fixed.history)
open Final (bits)

/-- The tape as a list. -/
abbrev tapeOf {r w : ℕ} (ω : Fin r → Fin (2 ^ w)) : List ℕ := (List.ofFn ω).map (·.val)

/-- The number in a cell of the tape. -/
def wordsOf {r w : ℕ} (ω : Fin r → Fin (2 ^ w)) (i : ℕ) : ℕ := (tapeOf ω).getD i 0

theorem read_tape {r w i : ℕ} (ω : Fin r → Fin (2 ^ w)) (h : i < r) : (tapeOf ω)[i]? = some (wordsOf ω i) ∧ wordsOf ω i = ω ⟨i, h⟩ := by
  have e : (tapeOf ω)[i]? = some (ω ⟨i, h⟩ : ℕ) := by simp [tapeOf, h]
  have e' : wordsOf ω i = ω ⟨i, h⟩ := by unfold wordsOf; rw [List.getD_eq_getElem?_getD, e]; rfl
  exact ⟨by rw [e', e], e'⟩

/-! ### Counting -/

/-- The first `R` words, the last `W` bits of each. -/
def cut {r w R W : ℕ} (hR : R ≤ r) (ω : Fin r → Fin (2 ^ w)) : Fin R → Fin (2 ^ W) := fun i => ⟨(ω (Fin.castLE hR i) : ℕ) % 2 ^ W, Nat.mod_lt _ (Nat.two_pow_pos W)⟩

/-- A number is its last part and its first part. -/
def halves (W j : ℕ) : Fin (2 ^ (W + j)) ≃ Fin (2 ^ W) × Fin (2 ^ j) := ((finCongr (by rw [pow_add, Nat.mul_comm])).trans finProdFinEquiv.symm).trans (Equiv.prodComm _ _)

theorem halves_fst (W j : ℕ) (z : Fin (2 ^ (W + j))) : ((halves W j z).1 : ℕ) = z % 2 ^ W := rfl

/-- The beginning of a word, and the rest. -/
def begin (R k : ℕ) (α : Type) : (Fin (R + k) → α) ≃ (Fin R → α) × (Fin k → α) where
  toFun f := (fun i => f (Fin.castAdd k i), fun i => f (Fin.natAdd R i))
  invFun p := Fin.append p.1 p.2
  left_inv f := Fin.append_castAdd_natAdd
  right_inv p := by ext i <;> simp

/-- What is cut off is independent of the rest. -/
theorem cut_equiv {r w R W : ℕ} (hR : R ≤ r) (hW : W ≤ w) : ∃ (Z : Type) (_ : Finite Z) (E : (Fin r → Fin (2 ^ w)) ≃ (Fin R → Fin (2 ^ W)) × Z), ∀ ω, (E ω).1 = cut hR ω := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hR
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hW
  refine ⟨(Fin k → Fin (2 ^ (W + j))) × (Fin R → Fin (2 ^ j)), inferInstance,
    ((begin R k _).trans (Equiv.prodCongr ((Equiv.piCongrRight fun _ => halves W j).trans (Equiv.arrowProdEquivProdArrow (Fin R) (fun _ => _) fun _ => _)) (Equiv.refl _))).trans
      ((Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _))), fun ω => ?_⟩
  funext i
  exact Fin.ext (halves_fst W j _)

/-- **A uniform tape gives uniform random words.** -/
theorem card_cut {r w R W : ℕ} (hR : R ≤ r) (hW : W ≤ w) (p : (Fin R → Fin (2 ^ W)) → Prop) :
    Nat.card {ω : Fin r → Fin (2 ^ w) // p (cut hR ω)} * (2 ^ W) ^ R = Nat.card {y // p y} * (2 ^ w) ^ r := by
  obtain ⟨Z, _, E, hE⟩ := cut_equiv hR hW
  have e1 : Nat.card {ω : Fin r → Fin (2 ^ w) // p (cut hR ω)} = Nat.card {y // p y} * Nat.card Z := by
    rw [← Nat.card_prod]
    exact Nat.card_congr ((E.subtypeEquiv (q := fun z => p z.1) fun ω => by rw [hE]).trans Equiv.prodSubtypeFstEquivSubtypeProd)
  have e2 : (2 ^ w) ^ r = (2 ^ W) ^ R * Nat.card Z := by
    have := Nat.card_congr E
    rw [Nat.card_prod] at this
    simpa using this
  rw [e1, e2]; ring

theorem fraction_cut {r w R W : ℕ} (hR : R ≤ r) (hW : W ≤ w) {p : (Fin R → Fin (2 ^ W)) → Prop} {x : ℝ} (h : x ≤ Headline.prob Finset.univ p) :
    x * (2 ^ w) ^ r ≤ Nat.card {ω : Fin r → Fin (2 ^ w) // p (cut hR ω)} := by
  classical
  have c := card_cut hR hW p
  have pos : (0 : ℝ) < (2 ^ W) ^ R := by positivity
  have e : Headline.prob Finset.univ p = (Nat.card {y // p y} : ℝ) / (2 ^ W) ^ R := by
    have all : ((Finset.univ : Finset (Fin R → Fin (2 ^ W))).card : ℝ) = (2 ^ W) ^ R := by simp
    unfold Headline.prob
    rw [all, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [e, le_div_iff₀ pos] at h
  have c' : (Nat.card {ω : Fin r → Fin (2 ^ w) // p (cut hR ω)} : ℝ) * (2 ^ W) ^ R = Nat.card {y // p y} * (2 ^ w) ^ r := by exact_mod_cast c
  refine le_of_mul_le_mul_right ?_ pos
  rw [c']
  calc x * (2 ^ w) ^ r * (2 ^ W) ^ R = x * (2 ^ W) ^ R * (2 ^ w) ^ r := by ring
    _ ≤ _ := by gcongr

/-! ### The ranks -/

theorem table_cut {r w T R : ℕ} (hT : 1 ≤ T) (hR : R ≤ r) (ω : Fin r → Fin (2 ^ w)) :
    CubeRoom.table (wordsOf ω) T R = DynLIS.Headline.ranks T (T ^ 2) (cut hR ω : Fin R → Fin (2 ^ DirectLIS.Shared.width T (T ^ 2))) := by
  rw [CubeRoom.table, ofWords_eq hT (ws := fun i : Fin R => ω (Fin.castLE hR i)) fun i => (read_tape ω (i.isLt.trans_le hR)).2]
  funext k i
  unfold DynLIS.Headline.ranks cut
  have k1 : (k : ℕ) ≤ Nat.log 2 (T ^ 2) := Nat.lt_succ_iff.1 k.isLt
  have dvd : 2 ^ Nat.clog 2 (800 * (T * 2 ^ (k : ℕ))) ∣ 2 ^ DirectLIS.Shared.width T (T ^ 2) := by
    refine pow_dvd_pow 2 (Nat.clog_mono_right 2 ?_)
    gcongr
  change _ = (_ % 2 ^ DirectLIS.Shared.width T (T ^ 2)) % _ + 1
  rw [Nat.mod_mod_of_dvd _ dvd]

variable {n B : ℕ}

theorem log_three (hn : 2 ≤ n) (B : ℕ) : Nat.log 2 (n + 3) ≤ bits n B := by
  have h := lt_pow_bits n B
  refine Nat.lt_succ_iff.1 (Nat.log_lt_of_lt_pow (by omega) ?_)
  rw [Nat.succ_eq_add_one, pow_succ]; omega

/-- **The tape is long enough**, and its words too. -/
theorem tape_room (hn : 2 ≤ n) (B q : ℕ) :
    repetitions (n + 3) q ≤ 64 * q * bits n B ∧ DirectLIS.Shared.width (side (n + 3)) (side (n + 3) ^ 2) ≤ (1000 + q) * bits n B := by
  have h := log_three hn B
  have h2 := two_le_bits (B := B) hn
  constructor
  · calc repetitions (n + 3) q = 32 * q * (Nat.log 2 (n + 3) + 1) := by unfold DirectLIS.repetitions; ring
      _ ≤ 32 * q * (2 * bits n B) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  · refine (DynLIS.CubeOuter.O8.width_le (n := n + 3) (by omega)).trans ?_
    rw [Nat.add_mul]; omega

/-- **Most tapes support the arrays of the run.** -/
theorem good_tapes (a e : ℕ) (a₀ : DynLIS.Arr) (hN : a₀.length = n) (hn : 2 ≤ n) (B : ℕ) (adv : List ℕ → ℕ × ℤ) {s : ℕ} (hs : s ≤ n ^ a) :
    let q := 2 * a + e + 8
    (1 - 1 / (n : ℝ) ^ e) * (2 ^ ((1000 + q) * bits n B)) ^ (64 * q * bits n B) ≤ Nat.card {ω : Fin (64 * q * bits n B) → Fin (2 ^ ((1000 + q) * bits n B)) //
      Fixed.Supports (side (n + 3)) 1 n (Fixed.history adv a₀ [] s) (CubeRoom.table (wordsOf ω) (side (n + 3)) (repetitions (n + 3) q))} := by
  intro q
  obtain ⟨hR, hW⟩ := tape_room hn B q
  have five := DynLIS.CubeOuter.O8.side_five (n + 3)
  have h := Headline.prob_supports (c := 1) le_rfl a e a₀ hN hn adv s hs (T := side (n + 3)) (R := repetitions (n + 3) q) rfl (by rw [show q = 2 * a + 8 + e by omega])
    (p := fun words => Fixed.Supports (side (n + 3)) 1 n (Fixed.history adv a₀ [] s) (DynLIS.Headline.ranks (side (n + 3)) (side (n + 3) ^ 2) words)) fun _ h => h
  refine (fraction_cut hR hW h).trans (Nat.cast_le.2 (le_of_eq (Nat.card_congr (Equiv.subtypeEquivRight fun ω => ?_))))
  rw [table_cut (by omega) hR ω]

end RangeLIS.Machine.CubeFinal
