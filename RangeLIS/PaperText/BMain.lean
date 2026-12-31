import RangeLIS.PaperText.BIntro

set_option linter.style.longLine false

/-!
# thm:snapshot (Section 18 of paper 1), thm:main, thm:worst, cor:line (Section 1 of paper 1, proofs in Section 19 of paper 1)

Proved from the theorems of the library: `Corridor.corridor_good`, `Headline.Corridor`, `Headline.CorridorWorst`. The terms are in `BIntro.lean`.
All times are numbers of steps of the cost model of the library for the named program. "Space" is the number of steps that made what is stored; that it
bounds the words is by reading. How the steps relate to a word RAM is said in the
library ("By reading"), and in the appendix of the paper.
-/

namespace RangeLIS.PaperText

open RangeLIS.Corridor B

/-- thm:snapshot. "There is a constant `c` such that the following holds with `Φ = 2^(c⌊√(L ℓ)⌋)`. For every array `A` with `n` positions one can
build in `(n+1)Φ` time a structure that does the following in `(1+e)Φ` time. Given `e` different positions, a new content for each of them
(an integer or empty), and `1 ≤ l ≤ r ≤ n`, it returns `LIS(A'[l..r])` for the array `A'` with these changes. The structure itself does not
change." The structure is `corridor`; `ch` is the list of the `e` positions with their new contents. The array is given as a list and the positions are counted from 0; this translation of the input is not counted. That the structure does not change: the
query returns only the number, and the same structure is used for every `ch`. Difference: none. -/
theorem thm_snapshot : ∃ c : ℕ, ∀ (n : ℕ) (A : ℕ → Option ℤ),
    (corridor.build (cells n A)).cost ≤ (n + 1) * PhiT c n ∧
    ∀ (e : ℕ) (ch : List (ℕ × Option ℤ)), ch.length = e → (ch.map Prod.fst).Nodup → InRange n ch → ∀ l r, 1 ≤ l → l ≤ r → r ≤ n →
      (corridor.ask (corridor.build (cells n A)).val (shift ch) (l - 1) (r - 1)).val = LISr (applyAll A ch) l r ∧
      (corridor.ask (corridor.build (cells n A)).val (shift ch) (l - 1) (r - 1)).cost ≤ (1 + e) * PhiT c n := by
  refine ⟨149, fun n A => ?_⟩
  obtain ⟨h1, h2⟩ := corridor_good (cells n A)
  rw [cells_length] at h1 h2
  rw [PhiT_eq]
  refine ⟨h1, ?_⟩
  rintro e ch rfl hn hr l r hl hlr hrn
  have hd : ((shift ch).map Prod.fst).Nodup := by
    have e : (shift ch).map Prod.fst = (ch.map Prod.fst).map (· - 1) := by simp [shift]
    rw [e]
    refine hn.map_on fun x hx y hy hxy => ?_
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
    have := hr a ha; have := hr b hb; omega
  have hm : ∀ c ∈ shift ch, c.1 < n := fun c hc => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hc
    have := hr a ha; simp only; omega
  have := h2 (shift ch) hd hm (l - 1) (r - 1)
  rw [opsApply_cells ch A hr, rangeLis_cells _ hl hlr hrn, shift_length] at this
  exact this

/-- thm:main. "There is a constant `c` such that the following holds with `Φ = 2^(c⌊√(L ℓ)⌋)`. For all `n ≥ 1` and `E ≥ 1` there is a deterministic
structure for an array of `n` positions with the following properties. (a) After any `t ≥ 0` assignments every query is answered exactly, in at
most `(1+e)Φ` time. Here `e < E` is the number of different positions that were assigned by the last `t mod E` assignments. (b) For every `t`,
the first `t` assignments take at most `t(⌊n/E⌋+1)Φ` time in total. A single one takes at most `(n+1)Φ` time. (c) Preprocessing takes at most
`(n+1)Φ` time, and the space is at most `(n+E+1)Φ`." The structure is `amortised n E`; `us` are the `t` assignments. The array is given as a list and the positions are counted from 0; this translation of the input is not counted. Difference: `S.space`
(`Wrap.memory` of the library) is a number of steps, not of words: the steps that made what is stored after the assignments, that is, the steps since
the snapshot in use was made, with its making. That this number bounds the words that are stored, up to a constant, is by reading (a step writes
at most a constant number of words; `COST_MODEL.md`) and is not proved in Lean. What is used during an operation is not in it. -/
theorem thm_main : ∃ c : ℕ, ∀ n E : ℕ, 1 ≤ n → 1 ≤ E → let S := amortised n E
    ∀ (A : ℕ → Option ℤ) (t : ℕ) (us : List (ℕ × Option ℤ)), us.length = t → InRange n us →
    ((∀ l r, 1 ≤ l → l ≤ r → r ≤ n → (S.query (S.run A us) l r).val = LISr (applyAll A us) l r ∧
        (S.query (S.run A us) l r).cost ≤ (1 + distinctLast us (t % E)) * PhiT c n) ∧
      distinctLast us (t % E) < E) ∧
    (S.totalTime A us ≤ t * ((n / E + 1) * PhiT c n) ∧ ∀ a, 1 ≤ a.1 → a.1 ≤ n → S.assignTime A us a ≤ (n + 1) * PhiT c n) ∧
    ((S.build A).cost ≤ (n + 1) * PhiT c n ∧ S.space A us ≤ (n + E + 1) * PhiT c n) := by
  refine ⟨153, fun n E _ hE => ?_⟩
  intro S A t us ht hr
  subst ht
  obtain ⟨h1, h2⟩ := Headline.Corridor.1 (cells n A) n E _ (cells_length n A) hE (PhiT_eq 153 n)
  obtain ⟨h3, h4, h5, h6, h7⟩ := h2 (shift us)
  have hrun : S.run A us = _ := run_amortised n E A us
  rw [changed_amortised hr] at h3 h4
  rw [shift_length] at h5
  refine ⟨⟨fun l r hl hlr hrn => ?_, h4⟩, ⟨?_, fun a _ _ => ?_⟩, h1, h7⟩
  · have h := h3 (l - 1) (r - 1)
    rw [opsApply_cells us A hr, rangeLis_cells _ hl hlr hrn] at h
    rw [hrun]; exact h
  · exact (total_amortised n E A us).trans_le h5
  · unfold Struct.assignTime; rw [hrun]; exact h6 _ _

/-- thm:worst. "There is a constant `c`, with `Φ` as in thm:main, such that for all `n ≥ 1` and `E ≥ 1` there is a deterministic structure for an array
of `n` positions with the following properties. (a) After any `t ≥ 0` assignments every query is answered exactly, in at most `(1+e)Φ` time. Here
`e` is the number of different positions that were assigned by the last `E+(t mod E)` assignments, or by all `t` assignments if `t < E`. So
`e < 2E`. (b) Every single assignment takes at most `(⌊n/E⌋+1)Φ` time. (c) Preprocessing takes at most `(n+1)Φ` time, and the space is at most
`(n+E+1)Φ`." The structure is `worstCase n E`. The array is given as a list and the positions are counted from 0; this translation of the input is not counted. Difference: `S.space` (`Worst.memory` of the library) is a number of
steps, not of words, as in thm:main: the steps of preprocessing and of all assignments since the snapshot in use was ordered. That it bounds the words that
are stored is by reading, not proved in Lean. That the work for the next snapshot
can be done in parts is the construct `Later` of the library. -/
theorem thm_worst : ∃ c : ℕ, ∀ n E : ℕ, 1 ≤ n → 1 ≤ E → let S := worstCase n E
    ∀ (A : ℕ → Option ℤ) (t : ℕ) (us : List (ℕ × Option ℤ)), us.length = t → InRange n us →
    ((∀ l r, 1 ≤ l → l ≤ r → r ≤ n → (S.query (S.run A us) l r).val = LISr (applyAll A us) l r ∧
        (S.query (S.run A us) l r).cost ≤ (1 + distinctLast us (if t < E then t else E + t % E)) * PhiT c n) ∧
      distinctLast us (if t < E then t else E + t % E) < 2 * E) ∧
    (∀ a, 1 ≤ a.1 → a.1 ≤ n → S.assignTime A us a ≤ (n / E + 1) * PhiT c n) ∧
    ((S.build A).cost ≤ (n + 1) * PhiT c n ∧ S.space A us ≤ (n + E + 1) * PhiT c n) := by
  refine ⟨153, fun n E _ hE => ?_⟩
  intro S A t us ht hr
  subst ht
  obtain ⟨h1, h2⟩ := Headline.CorridorWorst.1 (cells n A) n E _ (cells_length n A) hE (PhiT_eq 153 n)
  obtain ⟨h3, h4, h6, h7⟩ := h2 (shift us)
  have hrun : S.run A us = _ := run_worst n E A us
  rw [changed_worst hr] at h3 h4
  refine ⟨⟨fun l r hl hlr hrn => ?_, h4⟩, fun a _ _ => ?_, h1, h7⟩
  · have h := h3 (l - 1) (r - 1)
    rw [opsApply_cells us A hr, rangeLis_cells _ hl hlr hrn] at h
    rw [hrun]; exact h
  · unfold Struct.assignTime; rw [hrun]; exact h6 _ _

/-- cor:line. "Let `ε > 0`. For all `n ≥ 1` and all `0 ≤ a ≤ 1` there is a deterministic structure for an array of `n` positions in which every query
takes `O((n+1)^(a+ε))` time and every assignment `O((n+1)^(1-a+ε))` time. Preprocessing time and space are `O((n+1)^(1+ε))`. The constants
depend on `ε` only." The structure is `worstCase n E` with `E = ⌈(n+1)^a⌉`; `Q` is the constant of all `O(…)`, chosen after `ε` and before `n`, `a`.
That the queries are exact is part of the statement. Difference: `S.space` is the number of steps
of thm:worst; that it bounds the words that are stored is by reading. Otherwise none. -/
theorem cor_line (ε : ℝ) (hε : 0 < ε) : ∃ Q : ℝ, ∀ (n : ℕ) (a : ℝ), 1 ≤ n → 0 ≤ a → a ≤ 1 → let S := worstCase n ⌈((n : ℝ) + 1) ^ a⌉₊
    ∀ (A : ℕ → Option ℤ) (us : List (ℕ × Option ℤ)), InRange n us →
    (∀ l r, 1 ≤ l → l ≤ r → r ≤ n → (S.query (S.run A us) l r).val = LISr (applyAll A us) l r ∧
      ((S.query (S.run A us) l r).cost : ℝ) ≤ Q * ((n : ℝ) + 1) ^ (a + ε)) ∧
    (∀ b, 1 ≤ b.1 → b.1 ≤ n → (S.assignTime A us b : ℝ) ≤ Q * ((n : ℝ) + 1) ^ (1 - a + ε)) ∧
    ((S.build A).cost : ℝ) ≤ Q * ((n : ℝ) + 1) ^ (1 + ε) ∧ (S.space A us : ℝ) ≤ Q * ((n : ℝ) + 1) ^ (1 + ε) := by
  obtain ⟨Q, hQ⟩ := Headline.CorridorWorst.2.2 ε hε
  refine ⟨Q, fun n a _ h0 h1 => ?_⟩
  intro S A us hr
  obtain ⟨h2, h3⟩ := hQ a h0 h1 (cells n A) n _ (cells_length n A) rfl
  obtain ⟨h4, h5, h6⟩ := h3 (shift us)
  have hrun : S.run A us = _ := run_worst n _ A us
  refine ⟨fun l r hl hlr hrn => ?_, fun b _ _ => ?_, h2, h6⟩
  · have h := h4 (l - 1) (r - 1)
    rw [opsApply_cells us A hr, rangeLis_cells _ hl hlr hrn] at h
    rw [hrun]; exact h
  · unfold Struct.assignTime; rw [hrun]; exact h5 _ _

/-- cor:line, last sentence: "For `a = 1/2` both operations take `O((n+1)^(1/2+ε))` time." -/
theorem cor_line_half (ε : ℝ) (hε : 0 < ε) : ∃ Q : ℝ, ∀ n : ℕ, 1 ≤ n → let S := worstCase n ⌈((n : ℝ) + 1) ^ (1 / 2 : ℝ)⌉₊
    ∀ (A : ℕ → Option ℤ) (us : List (ℕ × Option ℤ)), InRange n us →
    (∀ l r, 1 ≤ l → l ≤ r → r ≤ n → (S.query (S.run A us) l r).val = LISr (applyAll A us) l r ∧
      ((S.query (S.run A us) l r).cost : ℝ) ≤ Q * ((n : ℝ) + 1) ^ (1 / 2 + ε)) ∧
    ∀ b, 1 ≤ b.1 → b.1 ≤ n → (S.assignTime A us b : ℝ) ≤ Q * ((n : ℝ) + 1) ^ (1 / 2 + ε) := by
  obtain ⟨Q, hQ⟩ := cor_line ε hε
  refine ⟨Q, fun n hn => ?_⟩
  intro S A us hr
  have h := hQ n (1 / 2) hn (by norm_num) (by norm_num) A us hr
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at h
  exact ⟨h.1, h.2.1⟩

/-! ### The sentences of the proofs in Section 19 of paper 1 that are claims of their own -/

/-- "Since `n+1 ≤ E(⌊n/E⌋+1)`". -/
theorem rebuild_period {n E : ℕ} (hE : 1 ≤ E) : n + 1 ≤ E * (n / E + 1) := by
  have := Nat.lt_mul_div_succ n hE; omega

/-- "`Φ = O((n+1)^ε)`, with a constant that depends on `ε` only" (and on `c`). -/
theorem rebuild_phi (c : ℕ) (ε : ℝ) (hε : 0 < ε) : ∃ Q : ℝ, ∀ n : ℕ, (PhiT c n : ℝ) ≤ Q * ((n : ℝ) + 1) ^ ε := by
  obtain ⟨K, h⟩ := phiStmt c ε hε
  exact ⟨K, fun n => by rw [PhiT_eq]; exact h n⟩

/-- "Let `0 ≤ a ≤ 1` and `E = ⌈(n+1)^a⌉ ≤ 2(n+1)^a`. Then `1+e ≤ 2E ≤ 4(n+1)^a` … Moreover `n/E ≤ (n+1)^(1-a)`." -/
theorem rebuild_line {n E e : ℕ} {a : ℝ} (h0 : 0 ≤ a) (hE : E = ⌈((n : ℝ) + 1) ^ a⌉₊) (he : e < 2 * E) :
    (E : ℝ) ≤ 2 * ((n : ℝ) + 1) ^ a ∧ 1 + e ≤ 2 * E ∧ 2 * (E : ℝ) ≤ 4 * ((n : ℝ) + 1) ^ a ∧ (n : ℝ) / E ≤ ((n : ℝ) + 1) ^ (1 - a) := by
  have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by have : (0 : ℝ) ≤ n := n.cast_nonneg
                                        linarith
  have h1 : 1 ≤ ((n : ℝ) + 1) ^ a := Real.one_le_rpow hn h0
  have h2 : (E : ℝ) < ((n : ℝ) + 1) ^ a + 1 := by rw [hE]; exact Nat.ceil_lt_add_one (by linarith)
  have h3 : ((n : ℝ) + 1) ^ a ≤ E := by rw [hE]; exact Nat.le_ceil _
  refine ⟨by linarith, by omega, by linarith, ?_⟩
  rw [div_le_iff₀ (by linarith)]
  calc (n : ℝ) ≤ ((n : ℝ) + 1) ^ (1 - a) * ((n : ℝ) + 1) ^ a := by
        rw [← Real.rpow_add (by linarith), sub_add_cancel, Real.rpow_one]; linarith
    _ ≤ _ := by gcongr

end RangeLIS.PaperText
