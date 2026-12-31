import RangeLIS.PaperText.VOn
import RangeLIS.PaperText.QSizes

/-!
# `lem:tiling` (a section of an earlier version of the text, "A cheap division"), the paths as the text describes them

The program `divideV` (`VDivide.lean`) and the test `onV` speak of `pathV`, whose walk stops one step early.  Here are the words of the text:

* `Cut`, `MainPiece`: "The *main cuts* are `0`, `X` and the multiples of `S²` between them. The slabs between neighbouring main cuts are the *main pieces*."
* `fineW`: "We walk down the tree of the main piece that contains the slot `v₁`, to the slab that consists of this slot alone. Whenever we go to a left child, the right one is a *fine piece* of `v`."
* `pathW`: "The path of `v` goes through its fine pieces, from west to east, and then through all later main pieces. If `v₁` is a main cut, the path has only main pieces."
* **`pathW_eq`**: this is the path `pathV` of the programs.

The lemma is `lem_tiling_text` in `HTilingMain.lean`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.PaperText.Below

/-- A main cut, `P = S²`. -/
def Cut (P X c : ℤ) : Prop := c = 0 ∨ c = X ∨ P ∣ c ∧ 0 < c ∧ c < X

/-- A main piece: the slab between two neighbouring main cuts. -/
def MainPiece (P X : ℤ) (L : ℤ × ℤ) : Prop := (Cut P X L.1 ∧ Cut P X L.2) ∧ L.1 < L.2 ∧ ∀ c, Cut P X c → c ≤ L.1 ∨ L.2 ≤ c

/-- The fine pieces of a source in the slot `s` of the slab `(a,b]` of a halving tree, from west to east.  `f` bounds the number of levels. -/
def fineW : ℕ → ℤ → ℤ → ℤ → List (ℤ × ℤ)
  | 0, _, _, _ => []
  | f + 1, a, b, s =>
    if b - a ≤ 1 then []
    else if s ≤ (a + b) / 2 then fineW f a ((a + b) / 2) s ++ [((a + b) / 2, b)]
    else fineW f ((a + b) / 2) b s

/-- The main piece that contains the slot `s`, if `s` is no main cut. -/
def homeW (P X s : ℤ) : ℤ × ℤ := (P * (s / P), min X (P * (s / P) + P))

/-- **The path of a source in the slot `s`.**  `mainsV P X k a` are the main pieces from the main cut `a` on. -/
def pathW (f k : ℕ) (P X s : ℤ) : List (ℤ × ℤ) :=
  if s = X then []
  else if P ∣ s then mainsV P X k s
  else fineW f (homeW P X s).1 (homeW P X s).2 s ++ mainsV P X k (P * (s / P) + P)

variable {f k k' : ℕ} {a b s P X : ℤ} {L : ℤ × ℤ}

/-! ### Main pieces -/

theorem mainPiece_iff (hP : 0 < P) (hX : 0 ≤ X) : MainPiece P X L ↔ (0 ≤ L.1 ∧ L.1 < X) ∧ P ∣ L.1 ∧ L.2 = min X (L.1 + P) := by
  obtain ⟨u, w⟩ := L
  unfold MainPiece Cut
  simp only
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    have X1 := h4 X (.inr (.inl rfl))
    have Z1 := h4 0 (.inl rfl)
    have uX : u < X := by omega
    have u0 : 0 ≤ u := by omega
    have du : P ∣ u := by
      rcases h1 with h | h | h
      · rw [h]; exact dvd_zero _
      · omega
      · exact h.1
    refine ⟨⟨u0, uX⟩, du, ?_⟩
    by_cases c : u + P < X
    · have m := h4 (u + P) (.inr (.inr ⟨dvd_add du (dvd_refl P), by omega, c⟩))
      have dw : P ∣ w := by
        rcases h2 with h | h | h
        · omega
        · omega
        · exact h.1
      obtain ⟨i, rfl⟩ := du
      obtain ⟨j, rfl⟩ := dw
      have : i < j := lt_of_mul_lt_mul_left h3 hP.le
      have : P * (i + 1) ≤ P * j := mul_le_mul_of_nonneg_left (by omega) hP.le
      rw [mul_add, mul_one] at this
      omega
    · rcases h2 with h | h | h
      · omega
      · omega
      · obtain ⟨i, rfl⟩ := du
        obtain ⟨j, rfl⟩ := h.1
        have : i < j := lt_of_mul_lt_mul_left h3 hP.le
        have : P * (i + 1) ≤ P * j := mul_le_mul_of_nonneg_left (by omega) hP.le
        rw [mul_add, mul_one] at this
        omega
  · rintro ⟨⟨h1, h2⟩, ⟨i, rfl⟩, h3⟩
    refine ⟨⟨?_, ?_⟩, by omega, fun c hc => ?_⟩
    · rcases h1.eq_or_lt with h | h
      · exact .inl h.symm
      · exact .inr (.inr ⟨Dvd.intro _ rfl, h, h2⟩)
    · rcases le_total X (P * i + P) with h | h
      · exact .inr (.inl (by omega))
      · rcases h.eq_or_lt with h | h
        · exact .inr (.inl (by omega))
        · exact .inr (.inr ⟨by rw [h3, min_eq_right h.le]; exact dvd_add (Dvd.intro _ rfl) (dvd_refl P), by omega, by omega⟩)
    · rcases hc with h | h | ⟨⟨j, rfl⟩, h5, h6⟩
      · exact .inl (by omega)
      · exact .inr (by omega)
      · by_cases c : j ≤ i
        · exact .inl (mul_le_mul_of_nonneg_left c hP.le)
        · have : P * (i + 1) ≤ P * j := mul_le_mul_of_nonneg_left (by omega) hP.le
          rw [mul_add, mul_one] at this
          exact .inr (by omega)

/-- More fuel changes nothing. -/
theorem mainsV_fuel (hP : 0 < P) : ∀ {k k' : ℕ} {a : ℤ}, X - a ≤ k * P → k ≤ k' → mainsV P X k' a = mainsV P X k a
  | 0, 0, _, _, _ => rfl
  | 0, k' + 1, a, h, _ => by
    rw [Nat.cast_zero, zero_mul] at h
    unfold mainsV
    rw [if_neg (by omega)]
  | k + 1, 0, _, _, h => absurd h (by omega)
  | k + 1, k' + 1, a, h, h' => by
    push_cast at h
    unfold mainsV
    split_ifs with c
    · rw [mainsV_fuel hP (k := k) (k' := k') (by linarith) (by omega)]
    · rfl

/-- "all later main pieces" are main pieces. -/
theorem mainsV_main (hP : 0 < P) (hX : 0 ≤ X) (h : X - a ≤ k * P) (h0 : 0 ≤ a) (hd : P ∣ a) (hL : L ∈ mainsV P X k a) : MainPiece P X L := by
  obtain ⟨j, e1, e2, e3⟩ := (mem_mainsV h hP).1 hL
  have : 0 ≤ (j : ℤ) * P := by positivity
  exact (mainPiece_iff hP hX).2 ⟨⟨by omega, e2⟩, by rw [e1]; exact dvd_add hd (Dvd.intro_left _ rfl), e3⟩

/-! ### Fine pieces -/

/-- At the right end of a slab the walk goes only to right children. -/
theorem fineW_end : ∀ (f : ℕ) (a s : ℤ), fineW f a s s = []
  | 0, _, _ => rfl
  | f + 1, a, s => by
    unfold fineW
    split_ifs with c1 c2
    · rfl
    · omega
    · exact fineW_end f _ s

/-- **The walk of the text and the shorter one of the program give the same pieces.** -/
theorem treeV_fine : ∀ {f : ℕ} {a b : ℤ}, a < s → s < b → b - a ≤ 2 ^ f → treeV f a b s = fineW f a b s
  | 0, a, b, h1, h2, h3 => by rw [pow_zero] at h3; omega
  | f + 1, a, b, h1, h2, h3 => by
    rw [pow_succ] at h3
    unfold treeV fineW
    rw [if_neg (by omega), if_neg (show ¬ b - a ≤ 1 by omega)]
    rcases lt_trichotomy s ((a + b) / 2) with c | c | c
    · rw [if_neg (by omega), if_pos c.le, treeV_fine h1 c (by omega)]
    · rw [if_pos c.ge, if_pos c.le, ← c, fineW_end, List.nil_append]
      cases f with
      | zero => rfl
      | succ f => unfold treeV; rw [if_pos le_rfl]
    · rw [if_pos c.le, if_neg (by omega), treeV_fine c h2 (by omega)]

/-- The fine pieces: at most one for each level of the tree. -/
theorem fineW_len : ∀ {f : ℕ} {a b s : ℤ}, (fineW f a b s).length ≤ f
  | 0, _, _, _ => le_rfl
  | f + 1, a, b, s => by
    unfold fineW
    split_ifs
    · exact Nat.zero_le _
    · rw [List.length_append]; exact Nat.succ_le_succ fineW_len
    · exact fineW_len.trans (Nat.le_succ _)

/-- **The path of the text is the path of the programs.** -/
theorem pathW_eq (hP : 0 < P) (hf : X ≤ 2 ^ f) (hk : X ≤ k * P) (h0 : 0 ≤ s) (h1 : s ≤ X) : pathV f k P X s = pathW f k P X s := by
  obtain ⟨l1, l2⟩ := leftV_spec (s := s) hP
  have l0 : 0 ≤ leftV P s := mul_nonneg hP.le (Int.ediv_nonneg h0 hP.le)
  unfold pathV pathW
  rcases h1.eq_or_lt with rfl | h1
  · rw [if_neg (lt_irrefl _), if_pos rfl]
  rw [if_pos h1, if_neg h1.ne]
  split_ifs with d
  · have e : leftV P s = s := Int.mul_ediv_cancel' d
    have t : treeV f s (min X (s + P)) s = [(s, min X (s + P))] := by
      cases f with
      | zero => rfl
      | succ f => unfold treeV; rw [if_pos le_rfl]
    rw [e, t]
    have k0 : k ≠ 0 := by rintro rfl; rw [Nat.cast_zero, zero_mul] at hk; omega
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero k0
    push_cast at hk
    have : mainsV P X (k + 1) (s + P) = mainsV P X k (s + P) := mainsV_fuel hP (by linarith) (Nat.le_succ _)
    rw [Nat.succ_eq_add_one, this]
    conv_rhs => unfold mainsV
    rw [if_pos h1]; rfl
  · have ne : leftV P s ≠ s := fun h => d ⟨s / P, h.symm⟩
    have : treeV f (leftV P s) (min X (leftV P s + P)) s = _ := treeV_fine (f := f) (lt_of_le_of_ne l1 ne) (by omega) (by omega)
    rw [this]; rfl

end RangeLIS.PaperText.Below
