import RangeLIS.Curve.EDivide

/-!
# The text word for word, §17.3: **`lem_division`** (lem:division), **`lem_division_steps`**

**Paper:** `lem:division`.

| the text | here |
|---|---|
| a region of ratio `ρ` with at most `S²ρ` points at birth and at most `Sρ` events | the slab `(a, b]` with the points `L` at birth and the events `ev`; `p = S²ρ`: `L.length ≤ p`, `ev.length · S ≤ p`, `ρ = p / S²` |
| "cut into groups with at most `⌊S² max(1, ρ/J_j)/4⌋` points at birth" | `divideT S ξ p a b L`, the consecutive ranges with at most `cap S ξ p = ⌊max(ξ S², p) / (4ξ)⌋` points; `ξ` is `J_j` for a layer and `F` for a low rectangle |
| "cut further by its starting trees"; "in two rows" | any family of slabs `role G`, each inside one range, such that no slot is in more than `c₀` of them (fact (W2): `c₀ = O(1)`) |
| `m_G`, the records of a group during its life | `records`: the points at birth and the events in its slab |
| `ρ_G` (lem:regions): `m_G / S²` if `m_G > S²`, else `0` | `ratio` |
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Text

open PaperText.E (Pt)
open RangeLIS.Curve.Rates (cap divideT inside Sorted cap_le divide_spec divide_number divideT_cost roles_max roles_sum)

/-- The records of the slab `(r.1, r.2]` during its life. -/
def records (L ev : List Pt) (r : ℤ × ℤ) : ℕ := (inside r.1 r.2 L).length + (inside r.1 r.2 ev).length

/-- `ρ_G` for `m` records. -/
def ratio (S m : ℕ) : ℚ := if S ^ 2 < m then (m : ℚ) / S ^ 2 else 0

theorem cap_text {S ξ : ℕ} (hξ : 1 ≤ ξ) (hS : 1 ≤ S) (p : ℕ) : cap S ξ p = ⌊(S : ℚ) ^ 2 * max 1 (((p : ℚ) / S ^ 2) / ξ) / 4⌋₊ := by
  have s : (0 : ℚ) < (S : ℚ) ^ 2 := by positivity
  have x : (0 : ℚ) < ξ := by exact_mod_cast hξ
  unfold cap
  rw [← Nat.floor_div_eq_div (K := ℚ)]
  congr 1
  push_cast
  rw [mul_max_of_nonneg _ _ s.le, eq_div_iff (by norm_num : (4 : ℚ) ≠ 0), div_mul_eq_mul_div, div_eq_iff (by positivity), max_mul_of_nonneg _ _ (by norm_num : (0 : ℚ) ≤ 4), max_mul_of_nonneg _ _ (by positivity : (0 : ℚ) ≤ 4 * ξ)]
  congr 1 <;> field_simp

/-- **lem:division (Division), (eq:division).**  "Let a high layer be cut into groups with at most `⌊S² max(1, ρ/J_j)/4⌋` points at birth, and cut further by its starting trees; and a low rectangle with `F` in place of `J_j`, in two rows.  Let `G` run through all these groups, and let `ρ_G` be as in lem:regions.  Then `∑_G ρ_G ≲ ρ`, and `max_G ρ_G ≤ ρ / J_j` and `max_G ρ_G ≤ ρ / F`, respectively."

`ξ` is `J_j` or `F`; `4ξ ≤ S` is the assumption on `n` in sec:numbers.  First the cut itself: the program, its time, the number of ranges and their sizes.  Then the two bounds, with the constant `2c₀`. -/
theorem lem_division {S ξ p : ℕ} {a b : ℤ} {L ev : List Pt} (hξ : 1 ≤ ξ) (hS : 4 * ξ ≤ S) (hab : a ≤ b) (hL : Sorted a b L) (hp : L.length ≤ p) (hev : ev.length * S ≤ p) :
    let ρ : ℚ := (p : ℚ) / S ^ 2
    let R := divideT S ξ p a b L
    R.cost ≤ L.length + 2 ∧ (∀ g ∈ R.val, g.pts.length ≤ ⌊(S : ℚ) ^ 2 * max 1 (ρ / ξ) / 4⌋₊) ∧
    ∀ {N c₀ : ℕ} (role : Fin N → ℤ × ℤ), (∀ G, ∃ g ∈ R.val, g.a ≤ (role G).1 ∧ (role G).2 ≤ g.b) → (∀ x : ℤ, (Finset.univ.filter fun G => (role G).1 < x ∧ x ≤ (role G).2).card ≤ c₀) →
      ∑ G, ratio S (records L ev (role G)) ≤ 2 * c₀ * ρ ∧ ∀ G, ratio S (records L ev (role G)) ≤ ρ / ξ := by
  have hS2 : 2 ≤ S := by omega
  have s : (0 : ℚ) < (S : ℚ) ^ 2 := by have : (0 : ℚ) < S := by exact_mod_cast (by omega : 0 < S)
                                       positivity
  have x : (0 : ℚ) < ξ := by exact_mod_cast hξ
  intro ρ R
  have h := divide_spec (p := p) hξ hS2 hab hL
  refine ⟨divideT_cost _ _ _ _ _ _, fun g hg => (h.2.2.1 g hg).1.trans (cap_text hξ (by omega) p).le, fun {N c₀} role hin hc => ⟨?_, fun G => ?_⟩⟩
  · have m : ∑ G, records L ev (role G) ≤ 2 * c₀ * p := roles_sum hξ hS2 hab hL hp hev role hin hc
    calc _ ≤ ∑ G, (records L ev (role G) : ℚ) / S ^ 2 := Finset.sum_le_sum fun G _ => by
          unfold ratio; split_ifs
          · exact le_rfl
          · positivity
      _ = (∑ G, records L ev (role G) : ℕ) / (S : ℚ) ^ 2 := by rw [← Finset.sum_div]; push_cast; rfl
      _ ≤ (2 * c₀ * p : ℕ) / (S : ℚ) ^ 2 := by gcongr
      _ = _ := by push_cast; show _ = 2 * (c₀ : ℚ) * ((p : ℚ) / S ^ 2); ring
  · have m : records L ev (role G) ≤ S ^ 2 ∨ records L ev (role G) * ξ ≤ p := roles_max hξ hS hab hL hp hev (hin G)
    show _ ≤ (p : ℚ) / S ^ 2 / ξ
    unfold ratio
    split_ifs with c
    · have m' : (records L ev (role G) : ℚ) * ξ ≤ p := by exact_mod_cast m.resolve_left (not_le.2 c)
      rw [div_div, div_le_div_iff₀ s (by positivity)]
      calc _ = (records L ev (role G) : ℚ) * ξ * S ^ 2 := by ring
        _ ≤ _ := by gcongr
    · positivity

/-- **lem:division, the number of steps.**  "Starting with `ρ ≤ R`, there are at most `d` steps from a layer to a large region of one of its groups, and at most `1 + ⌈log_F R⌉ = O(1)` steps of both kinds, until no region is large."

`ρ 0, …, ρ N` are the ratios of large regions (`> 1`), each inside a group of the region before it; the step `i` goes through a layer (`layer i = true`) and divides the ratio by at least `J_d`, or through a low rectangle and divides it by at least `F`; `F ≤ J_d` and `R ≤ J_d ^ d` are in (eq:sizes).  `Nat.clog F R` is `⌈log_F R⌉`. -/
theorem lem_division_steps {F Jd d R N : ℕ} (hF : 2 ≤ F) (hJ : F ≤ Jd) (hR : R ≤ Jd ^ d) {ρ : ℕ → ℚ} {layer : ℕ → Bool} (h0 : ρ 0 ≤ R) (large : ∀ i ≤ N, 1 < ρ i)
    (step : ∀ i < N, ρ (i + 1) ≤ ρ i / if layer i then (Jd : ℚ) else F) :
    ((Finset.range N).filter fun i => layer i = true).card ≤ d ∧ N ≤ 1 + Nat.clog F R := by
  have F0 : (1 : ℚ) ≤ F := by exact_mod_cast (by omega : 1 ≤ F)
  have J0 : (F : ℚ) ≤ Jd := by exact_mod_cast hJ
  have key : ∀ m ≤ N, ρ m * (Jd : ℚ) ^ ((Finset.range m).filter fun i => layer i = true).card ≤ R ∧ ρ m * (F : ℚ) ^ m ≤ R := by
    intro m
    induction m with
    | zero => intro _; simpa using h0
    | succ m ih =>
      intro hm
      obtain ⟨i1, i2⟩ := ih (by omega)
      have s := step m (by omega)
      have r0 : 0 < ρ m := one_pos.trans (large m (by omega))
      have r1 : 0 < ρ (m + 1) := one_pos.trans (large (m + 1) hm)
      have q : ρ (m + 1) * F ≤ ρ m := by
        refine le_trans ?_ ((le_div_iff₀ (by split_ifs <;> linarith)).1 s)
        exact mul_le_mul_of_nonneg_left (by split_ifs <;> linarith) r1.le
      constructor
      · rw [Finset.range_add_one, Finset.filter_insert]
        by_cases c : layer m = true
        · rw [ite_eq_left c, Finset.card_insert_of_notMem (by simp), pow_succ]
          rw [ite_eq_left c] at s
          have q' := (le_div_iff₀ (by linarith)).1 s
          calc _ = ρ (m + 1) * Jd * (Jd : ℚ) ^ ((Finset.range m).filter fun i => layer i = true).card := by ring
            _ ≤ ρ m * (Jd : ℚ) ^ ((Finset.range m).filter fun i => layer i = true).card := by gcongr
            _ ≤ R := i1
        · rw [ite_eq_right c]
          refine le_trans ?_ i1
          have : ρ (m + 1) ≤ ρ m := le_trans (le_mul_of_one_le_right r1.le F0) q
          gcongr
      · calc _ = ρ (m + 1) * F * (F : ℚ) ^ m := by ring
          _ ≤ ρ m * (F : ℚ) ^ m := by gcongr
          _ ≤ R := i2
  obtain ⟨k1, k2⟩ := key N le_rfl
  have l := large N le_rfl
  constructor
  · by_contra c
    have c' : d ≤ ((Finset.range N).filter fun i => layer i = true).card := by omega
    have e : (Jd : ℚ) ^ d ≤ (Jd : ℚ) ^ ((Finset.range N).filter fun i => layer i = true).card := pow_le_pow_right₀ (F0.trans J0) c'
    have e' : (R : ℚ) ≤ (Jd : ℚ) ^ d := by exact_mod_cast hR
    have pos : (0 : ℚ) < (Jd : ℚ) ^ ((Finset.range N).filter fun i => layer i = true).card := pow_pos (by linarith) _
    have := lt_mul_of_one_lt_left pos l
    linarith
  · have pos : (0 : ℚ) < (F : ℚ) ^ N := pow_pos (by linarith) _
    have a1 : (F : ℚ) ^ N < R := (lt_mul_of_one_lt_left pos l).trans_le k2
    have a2 : F ^ N < R := by exact_mod_cast a1
    have a3 : F ^ N < F ^ Nat.clog F R := a2.trans_le (Nat.le_pow_clog (by omega) R)
    have := (Nat.pow_lt_pow_iff_right (by omega : 1 < F)).1 a3
    omega

end RangeLIS.Curve.Text
