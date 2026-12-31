import RangeLIS.Curve.ERightNear

/-!
# E3, first change: the prices of a high cell

**Paper:** `lem:right`.

For `u = P.unit n (PL.unit n 0 + 1)`, `w` draws, `m` points at the birth of the triangle:

* `cell_birth`: `startsT` costs `≲ 1 + m`.
* **`cell_work`**: all events so far on the span together, `N` of them: `≲ S N`.
* **`cell_ask`**: a question to a layer costs `≲ 1 + y` for every `y` with `m ≤ S y²`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Few

open Steps WaveLIS
open RangeLIS.BelowHalf.Piece (Keep Imported)
open RangeLIS.Curve.Little
open RangeLIS.Curve.Rates (Selector SelectorGood)
open DynLIS.CubeOuter (Price)

variable {σs σl : Type} {K : Kit σs σl} {V : Keep σs σl} {PL PS P : Price} {q : Site} {e : Item} {c : High σl} {E : Fast} {Z : ℕ → List Point} {act : ℕ → Act} {s₀ now k : ℕ}
  {date : ℕ → ℕ} {ver : ℕ → List (LayVer σl)} {sel : ℕ → List Selector}

/-- The numbers of a layer of the cell. -/
theorem lay_numbers (hq : q.Good) (T : Fit q (Z s₀) e c) (F : FastIs K q e c E act s₀ now date ver sel) (hb : (Z s₀).length ≤ q.S ^ 2 + q.quota) {l : Lay} (hl : l ∈ c.lays) :
    1 + l.ps.size + 2 * lam e ≤ 4 * q.M * (e.pts.length + 1) ∧ (∀ y, (Z s₀).length ≤ q.S * y ^ 2 → 1 + min E.D l.ps.size ≤ 2 * q.M * (1 + y)) ∧
      1 + l.ps.size ≤ 5 * (q.M * q.S) ∧ ∀ m : ℕ, m * (1 + l.ps.size) + m / E.D * (1 + l.ps.size + 2 * lam e) ≤ 12 * (q.M * q.S) * m := by
  have S1 : 1 ≤ q.S := by have := hq.bins; omega
  have M1 : 1 ≤ q.M := by have := hq.bins; omega
  obtain ⟨t1, t2, t3, t4⟩ := T.scale
  obtain ⟨-, a, b, d⟩ := few_numbers S1 M1 F.D t1 t3 (T.layer l hl).2
  have s2 : e.pts.length ≤ 2 * q.S ^ 2 := by
    have : q.quota ≤ q.S := Nat.div_le_self _ _
    have : q.S ≤ q.S ^ 2 := Nat.le_self_pow (by norm_num) _
    omega
  exact ⟨a.trans (Nat.mul_le_mul_left _ (by omega)), fun y hy => b y (t4.trans hy), d s2⟩

theorem cell_birth (hP : SelectorGood P) (hK : Imported K V PL PS) (hq : q.Good) (hs : Story q Z act s₀ now) (hl : evs (evAll act) s₀ now ≤ q.quota) (T : Fit q (Z s₀) e c) (hn : (Z s₀).length ≤ q.n)
    (hb : (Z s₀).length ≤ q.S ^ 2 + q.quota) (H : HighIs V q c Z act s₀ now k date ver) (F : FastIs K q e c E act s₀ now date ver sel) :
    (startsT K q c.t E.D c.lays (ver 0)).cost ≤ (P.unit q.n (PL.unit q.n 0 + 1) + 1) * (4 * (q.M * (q.ws.length + 1))) * (e.pts.length + 1) := by
  have M1 : 1 ≤ q.M := by have := hq.bins; omega
  have a := starts_cost K q c.t E.D (κ := P.unit q.n (PL.unit q.n 0 + 1) * (4 * q.M * (e.pts.length + 1))) c.lays (ver 0) fun γ l v h1 h2 =>
    ((layer_life hP hK hq hs hl T hn H F h1).1 v h2).trans (Nat.mul_le_mul_left _ (lay_numbers hq T F hb (List.mem_of_getElem? h1)).1)
  refine a.trans ?_
  have m1 : 1 ≤ e.pts.length + 1 := Nat.le_add_left _ _
  generalize P.unit q.n (PL.unit q.n 0 + 1) = u
  generalize e.pts.length + 1 = m at *
  have few := T.few
  generalize c.lays.length = L at *
  generalize q.ws.length = w at *
  have m2 : 1 ≤ q.M * m := Nat.mul_pos M1 m1
  have h1 : L * (u * (4 * q.M * m) + 1) + 1 ≤ w * (u * (4 * q.M * m) + 1) + 1 := Nat.add_le_add_right (Nat.mul_le_mul_right _ few) _
  refine h1.trans ?_
  have e1 : w * (u * (4 * q.M * m) + 1) + 1 = 4 * (u * (w * (q.M * m))) + w + 1 := by ring
  have e2 : (u + 1) * (4 * (q.M * (w + 1))) * m = 4 * (u * (w * (q.M * m))) + 4 * (u * (q.M * m)) + 4 * (w * (q.M * m)) + 4 * (q.M * m) := by ring
  have e3 : w ≤ w * (q.M * m) := Nat.le_mul_of_pos_right _ m2
  omega

/-- **All events so far.** -/
theorem cell_work (hP : SelectorGood P) (hK : Imported K V PL PS) (hq : q.Good) (hs : Story q Z act s₀ now) (hl : evs (evAll act) s₀ now ≤ q.quota) (T : Fit q (Z s₀) e c) (hn : (Z s₀).length ≤ q.n)
    (hb : (Z s₀).length ≤ q.S ^ 2 + q.quota) (H : HighIs V q c Z act s₀ now k date ver) (F : FastIs K q e c E act s₀ now date ver sel) :
    ∑ i ∈ Finset.range c.log.size, (turnsT K q c.t E.D c.lays (ver (i + 1)) (sel i)).cost ≤ (P.unit q.n (PL.unit q.n 0 + 1) + 1) * (12 * (q.M * (q.ws.length + 1))) * q.S * c.log.size := by
  have M1 : 1 ≤ q.M * q.S := Nat.mul_pos (by have := hq.bins; omega) (by have := hq.bins; omega)
  rw [Finset.sum_congr rfl fun i hi => (turns_spec K q c.t E.D c.lays (ver (i + 1)) (sel i) (H.len _ (Finset.mem_range.1 hi)) (F.len H i (Finset.mem_range.1 hi).le)).2.2,
    Finset.sum_add_distrib, Finset.sum_comm]
  have few := T.few
  have one : ∀ γ ∈ Finset.range c.lays.length, ∑ i ∈ Finset.range c.log.size, turnCost K q c.t E.D c.lays[γ]? (ver (i + 1))[γ]? (sel i)[γ]? ≤
      (P.unit q.n (PL.unit q.n 0 + 1) + 1) * (12 * (q.M * q.S)) * c.log.size := fun γ hγ => by
    have h : c.lays[γ]? = some (c.lays[γ]'(Finset.mem_range.1 hγ)) := List.getElem?_eq_getElem _
    generalize c.lays[γ]'(Finset.mem_range.1 hγ) = l at h
    refine (layer_life hP hK hq hs hl T hn H F h).2.1.trans ?_
    obtain ⟨-, -, a, b⟩ := lay_numbers hq T F hb (List.mem_of_getElem? h)
    have b := Nat.mul_le_mul_left (P.unit q.n (PL.unit q.n 0 + 1)) (b c.log.size)
    have a' : c.log.size * (2 * l.ps.size + 3) ≤ c.log.size * (12 * (q.M * q.S)) := Nat.mul_le_mul_left _ (by omega)
    have e1 : (P.unit q.n (PL.unit q.n 0 + 1) + 1) * (12 * (q.M * q.S)) * c.log.size = c.log.size * (12 * (q.M * q.S)) + P.unit q.n (PL.unit q.n 0 + 1) * (12 * (q.M * q.S) * c.log.size) := by ring
    omega
  have all := Finset.sum_le_card_nsmul _ _ _ one
  rw [Finset.card_range, smul_eq_mul] at all
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.mul_one]
  generalize P.unit q.n (PL.unit q.n 0 + 1) = u at *
  generalize c.log.size = N at *
  have all := all.trans (Nat.mul_le_mul_right _ few)
  have e1 : (u + 1) * (12 * (q.M * (q.ws.length + 1))) * q.S * N = q.ws.length * ((u + 1) * (12 * (q.M * q.S)) * N) + (u * (12 * (q.M * q.S)) * N + 12 * (q.M * q.S * N)) := by ring
  have e2 : N ≤ q.M * q.S * N := Nat.le_mul_of_pos_left _ M1
  omega

/-- **The price of a question.** -/
theorem cell_ask (hP : SelectorGood P) (hK : Imported K V PL PS) (hq : q.Good) (hs : Story q Z act s₀ now) (hl : evs (evAll act) s₀ now ≤ q.quota) (T : Fit q (Z s₀) e c) (hn : (Z s₀).length ≤ q.n)
    (hb : (Z s₀).length ≤ q.S ^ 2 + q.quota) (H : HighIs V q c Z act s₀ now k date ver) (F : FastIs K q e c E act s₀ now date ver sel) {γ : ℕ} {l : Lay} (hγ : c.lays[γ]? = some l) {s : ℕ} (h1 : s₀ ≤ s) (h2 : s ≤ now)
    {x j : ℤ} (hx : c.t.Has x j) {y : ℕ} (hy : (Z s₀).length ≤ q.S * y ^ 2) :
    (E.nearT K q c s γ x j).cost ≤ (2 * Log.price₂.1.unit q.n 0 + 3 + 2 * P.unit q.n (PL.unit q.n 0 + 1)) * (q.M * (q.ws.length + 1)) * (1 + y) := by
  have M1 : 1 ≤ q.M := by have := hq.bins; omega
  refine (cell_near hP hK hq hs hl T hn H F hγ h1 h2 hx).2.trans ?_
  have a := Nat.mul_le_mul_left (P.unit q.n (PL.unit q.n 0 + 1)) ((lay_numbers hq T F hb (List.mem_of_getElem? hγ)).2.1 y hy)
  have few := T.few
  generalize P.unit q.n (PL.unit q.n 0 + 1) = u at *
  generalize Log.price₂.1.unit q.n 0 = L at *
  generalize c.lays.length = G at *
  generalize q.ws.length = w at *
  have b1 : 1 ≤ q.M * (w + 1) * (1 + y) := Nat.mul_pos (Nat.mul_pos M1 (Nat.succ_pos _)) (by omega)
  have b2 : w + 1 ≤ q.M * (w + 1) * (1 + y) := (Nat.le_mul_of_pos_left _ M1).trans (Nat.le_mul_of_pos_right _ (by omega))
  have b3 : q.M * (1 + y) ≤ q.M * (w + 1) * (1 + y) := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have c1 := Nat.mul_le_mul_left (2 * L) b1
  have c2 := Nat.mul_le_mul_left (2 * u) b3
  have e1 : (2 * L + 3 + 2 * u) * (q.M * (w + 1)) * (1 + y) = 2 * L * (q.M * (w + 1) * (1 + y)) + 3 * (q.M * (w + 1) * (1 + y)) + 2 * u * (q.M * (w + 1) * (1 + y)) := by ring
  have e2 : u * (2 * q.M * (1 + y)) = 2 * u * (q.M * (1 + y)) := by ring
  omega

end RangeLIS.Curve.Few
