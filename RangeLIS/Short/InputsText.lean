import RangeLIS.Short.InputsFlip

/-!
# Short proof: **`inputs_ok`** (lem:inputs)

**Paper:** `lem:inputs`: "the change of the inputs `ω_i` since the save has a helper with `≲ k` flags and the price `≲ P`."

| words of the text | here |
|---|---|
| `ω^τ_i(x) = min(0, d_τ(i) - d_τ(x))` | `inputAt` |
| the helper of the divider profile | `Q`, one row, mirrored (`change_runs`) |
| "a run of the change of `d` changes the inputs by at most two constant rectangles" | `inputT` of the library (`ODivDefs.lean`) |
| the two dates of the period | one crossing `span` with one group, the points at the save and the events since then |

**No event, no change:** the statement of the contract has `1 ≤ k`; the proof does not use it (without an event the screen has no flags and only constants `0`).
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Steps
open RangeLIS.Curve hiding Term Place
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L pow_mono)
open RangeLIS.PaperText.Below (Ev tr evsAt)
open DynLIS.CubeOuter (Price lg)

/-- **Program of lem:inputs.**  The number `k` of events is not needed. -/
def inputScreenT (n : ℕ) (d e μ : ℤ) (Q : Screen) (_k : ℕ) : Steps Screen := do
  let A ← changeT n d μ Q
  let A ← mergeT A
  Low.inputT d μ e [(d, μ, 0)] A

/-- The crossing between the dates `u` and `D`, with the slab as one group. -/
def spanLow (W : Truth) (I : Place) (μ : ℤ) (u D : ℕ) : Curve.Low := ⟨1, fun f => if f = 0 then I.a else I.b, I.d, μ, I.e, I.file W u, evsAt W.X W.n W.es I.g u D⟩

variable {b : ℕ} {W : Truth} {I : Place} {μ : ℤ} {u D : ℕ}

theorem span_low_ok (hW : W.Ok b) (hI : I.Ok W) (hμ : I.d < μ ∧ μ ≤ I.e) (h : u ≤ D) : (spanLow W I μ u D).Ok := by
  have r := PaperText.Below.ptsAt_run (X := W.X) (n := W.n) hW.run hW.one I.g h
  refine ⟨r.1, r.2.1, fun f hf => ?_, hμ⟩
  obtain rfl : f = 0 := Nat.lt_one_iff.1 hf
  exact hI.slab.2.1

theorem span_low_count : (spanLow W I μ u D).count = (I.own W u D).length := by
  unfold Curve.Low.count Ind.Place.own
  rw [List.countP_eq_length_filter]; rfl

/-- The divider of the library, at both dates. -/
theorem span_low_q (hW : W.Ok b) (hμ : I.d < μ ∧ μ ≤ I.e) (h : u ≤ D) {x : ℤ} (hx : I.d ≤ x) (s : Bool) : (spanLow W I μ u D).q s x = dividerAt W I μ (if s then D else u) x := by
  have p : (spanLow W I μ u D).pts s = I.file W (if s then D else u) := by
    cases s
    · rfl
    · exact (PaperText.Below.ptsAt_run (X := W.X) (n := W.n) hW.run hW.one I.g h).2.2.symm
  show (tr ((spanLow W I μ u D).pts s) I.a I.b (min x μ) μ : ℤ) = _
  rw [p]; unfold dividerAt
  rw [sweep_trans hW (by omega) (min_le_right _ _) hμ.2]

theorem span_low_turn (hW : W.Ok b) (hμ : I.d < μ ∧ μ ≤ I.e) (h : u ≤ D) {i x : ℤ} (hi : I.d ≤ i) (hx : I.d ≤ x) : (spanLow W I μ u D).row.turn 0 i x = inputAt W I μ D i x - inputAt W I μ u i x := by
  have e : (spanLow W I μ u D).row.turn 0 i x = (spanLow W I μ u D).row.F 0 true i x - (spanLow W I μ u D).row.F 0 false i x := rfl
  rw [e, Low.empty_prefix (Z := spanLow W I μ u D) true hx, Low.empty_prefix (Z := spanLow W I μ u D) false hx, span_low_q hW hμ h hi, span_low_q hW hμ h hx, span_low_q hW hμ h hi, span_low_q hW hμ h hx]
  rfl

theorem splits_congr {g g' : ℤ → ℤ} {hi : ℤ} : ∀ {P : List Piece} {lo : ℤ}, (∀ x, lo ≤ x → x ≤ hi → g' x = g x) → BelowHalf.Store.Splits g hi lo P → BelowHalf.Store.Splits g' hi lo P
  | [], _, _, h => h
  | _ :: _, _, e, ⟨⟨a1, a2, a3⟩, a4, a5⟩ => ⟨⟨a1, a2, a3⟩, fun x x1 x2 => (e x x1 (x2.trans a3)).trans (a4 x x1 x2), splits_congr (fun x x1 x2 => e x (by omega) x2) a5⟩

/-- **lem:inputs**, in the words of the contract. -/
theorem inputs_ok (b : ℕ) : ∃ a', ∀ (W : Truth) (I : Place) (μ : ℤ) (u D κ φ ρ : ℕ) (Q : Screen), W.Ok b → I.Ok W → I.d < μ → μ ≤ I.e → I.D₀ ≤ u → u ≤ D → D ≤ W.es.length →
    let k := (I.own W u D).length
    1 ≤ k → 1 ≤ κ → Q.Good (full 0 0 (W.n - μ) (W.n - I.d)) (fun _ z => dividerAt W I μ D (W.n - z) - dividerAt W I μ u (W.n - z)) κ φ ρ →
      let r := inputScreenT W.n I.d I.e μ Q k
      r.cost ≤ L W.n ^ a' * (κ * (1 + k + φ) + ρ) ∧
        r.val.Good (full I.d μ I.d I.e) (fun i x => inputAt W I μ D i x - inputAt W I μ u i x) (L W.n ^ a') (L W.n ^ a' * k) (L W.n ^ a' * k) := by
  obtain ⟨P, hP⟩ := Low.inputGood
  obtain ⟨g, hg⟩ : ∃ g, g = P.c + (2 * b + 5) * P.e + 0 + 1 := ⟨_, rfl⟩
  refine ⟨g + 8, fun W I μ u D κ φ ρ Q hW hI h1 h2 _ h3 h4 => ?_⟩
  intro k _ hκ hQ r
  have hμ : I.d < μ ∧ μ ≤ I.e := ⟨h1, h2⟩
  obtain ⟨r1, r2, r3⟩ := place_range hI
  have L6 := Text.six_le W.n
  -- the runs of the change
  obtain ⟨c1, c2, c3⟩ := change_runs (δ := fun x => dividerAt W I μ D x - dividerAt W I μ u x) r2 h1.le (by omega) hQ fun x _ _ => by simp only [sub_sub_cancel]
  obtain ⟨m1, m2, -⟩ := mergeT_spec _ rfl c1
  have m3 := merge_len _ (changeT W.n I.d μ Q).val rfl
  set A := (mergeT (changeT W.n I.d μ Q).val).val with hA
  have runs : Runs (fun x => (spanLow W I μ u D).q true x - (spanLow W I μ u D).q false x) (spanLow W I μ u D).a (spanLow W I μ u D).μ A := by
    refine ⟨splits_congr (fun x x1 x2 => ?_) m1.1, m1.2⟩
    rw [span_low_q hW hμ h3 x1, span_low_q hW hμ h3 x1]; rfl
  -- the library
  have few : k ≤ many W.n b := by
    have a1 : k ≤ W.es.length := by
      show (I.own W u D).length ≤ _
      refine (List.length_filter_le _ _).trans ?_
      unfold evsAt
      split_ifs <;> simp only [List.length_map, List.length_drop, List.length_take] <;> omega
    refine a1.trans (hW.short.trans ?_)
    have := Text.lt_L W.n
    calc W.n ^ b ≤ (2 ^ L W.n) ^ b := Nat.pow_le_pow_left (by omega) _
      _ = 2 ^ (L W.n * b) := (pow_mul _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by rw [mul_comm]; exact Nat.mul_le_mul_right _ (by omega))
  obtain ⟨q1, q2⟩ := hP (spanLow W I μ u D) (many W.n b) ((spanLow W I μ u D).q false) [(I.d, μ, 0)] A (span_low_ok hW hI hμ h3)
    (by have := le_many W.n b; show I.e - I.d ≤ _; omega) (by rw [span_low_count]; exact few) (Low.open_runs (Z := spanLow W I μ u D) h1.le) runs
  rw [span_low_count] at q1 q2
  have hu : P.unit (many W.n b) 0 ≤ L W.n ^ g := hg ▸ unit_pow P (lg_many W.n b) (a := 0) (Nat.zero_le _)
  have hgL : L W.n ^ (g + 8) = L W.n ^ g * (L W.n ^ 3 * L W.n ^ 5) := by ring
  have g1 := Text.one_le_pow W.n g
  have L3 : 216 ≤ L W.n ^ 3 := (by norm_num : 216 ≤ 6 ^ 3).trans (Nat.pow_le_pow_left L6 3)
  have L5 : 36 * 216 ≤ L W.n ^ 5 := (by norm_num : 36 * 216 ≤ 6 ^ 5).trans (Nat.pow_le_pow_left L6 5)
  have up : L W.n ^ g ≤ L W.n ^ (g + 8) := pow_mono _ (by omega)
  constructor
  · have hD : lg W.n + 1 ≤ 2 * L W.n := by have := Text.lg_le_L W.n; omega
    have pr := change_price (D := lg W.n + 1) (φ := φ) (ρ := ρ) hκ (by omega)
    obtain ⟨T, hT⟩ : ∃ T, T = κ * (1 + k + φ) + ρ := ⟨_, rfl⟩
    have t1 : κ * (1 + φ) + ρ ≤ T := by rw [hT]; exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _
    have t2 : 1 + k + φ ≤ T := (Nat.le_mul_of_pos_left _ hκ).trans (by omega)
    have d2 : (lg W.n + 1) * (lg W.n + 1) ≤ 4 * (L W.n * L W.n) := (Nat.mul_le_mul hD hD).trans (le_of_eq (by ring))
    have t3 : 50 * ((lg W.n + 1) * (lg W.n + 1)) * (κ * (1 + φ) + ρ) ≤ 200 * (L W.n * L W.n * T) := (Nat.mul_le_mul (Nat.mul_le_mul_left 50 d2) t1).trans (le_of_eq (by ring))
    have rc : r.cost = (changeT W.n I.d μ Q).cost + ((mergeT (changeT W.n I.d μ Q).val).cost + (Low.inputT I.d μ I.e [(I.d, μ, 0)] A).cost) := by simp only [r, inputScreenT, cost_bind]; rfl
    have q2 : (Low.inputT I.d μ I.e [(I.d, μ, 0)] A).cost ≤ P.unit (many W.n b) 0 * (1 + A.length + k + 1) := q2
    have t4 : 1 + A.length + k + 1 ≤ 202 * (L W.n * L W.n * T) := by
      have : 1 * T ≤ L W.n * L W.n * T := Nat.mul_le_mul_right _ (Nat.mul_pos (by omega) (by omega))
      omega
    have t5 := q2.trans (Nat.mul_le_mul hu t4)
    have t6 : L W.n * L W.n * T ≤ L W.n ^ g * (L W.n * L W.n * T) := Nat.le_mul_of_pos_left _ g1
    have t7 : L W.n ^ g * (202 * (L W.n * L W.n * T)) = 202 * (L W.n ^ g * (L W.n * L W.n * T)) := by ring
    have t8 : L W.n ^ (g + 8) * T = L W.n ^ 3 * (L W.n ^ 3 * (L W.n ^ g * (L W.n * L W.n * T))) := by ring
    have t9 := Nat.mul_le_mul_right (L W.n ^ 3 * (L W.n ^ g * (L W.n * L W.n * T))) L3
    have t10 := Nat.mul_le_mul_right (L W.n ^ g * (L W.n * L W.n * T)) L3
    rw [← hT, t8, rc]
    omega
  · have big : P.unit (many W.n b) 0 ≤ L W.n ^ (g + 8) := hu.trans up
    have six : 6 ≤ L W.n ^ (g + 8) := by
      have : L W.n ^ (g + 8) = L W.n ^ (g + 7) * L W.n := pow_succ _ _
      rw [this]; exact L6.trans (Nat.le_mul_of_pos_left _ (Text.one_le_pow _ _))
    have rv : r.val = (Low.inputT I.d μ I.e [(I.d, μ, 0)] A).val := by simp only [r, inputScreenT, val_bind]; rfl
    rw [rv]
    have q1 : (Low.inputT I.d μ I.e [(I.d, μ, 0)] A).val.Good (full I.d μ I.d I.e) ((spanLow W I μ u D).row.turn 0) (P.unit (many W.n b) 0) (6 * k) (P.unit (many W.n b) 0 * k) := q1
    refine Low.screen_dearer (Low.screen_part q1 fun i x f => ?_) big (Nat.mul_le_mul_right _ six) (Nat.mul_le_mul_right _ big)
    obtain ⟨⟨f1, f2⟩, f3, f4⟩ := feas_full.1 f
    exact ⟨f, (span_low_turn hW hμ h3 f1 f3).symm⟩

end RangeLIS.Short
