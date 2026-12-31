import RangeLIS.Short.ThePieces
import RangeLIS.Short.TimeEpoch

/-!
# Short proof: **lem:suspend** and **lem:structure-time** for the written program

`lem_suspend` and `structure_time` speak of any programs of the units that keep their contracts.  Here they are the programs of `thePieces`, and nothing is assumed about them.

| here | says |
|---|---|
| `Programs.makers h` | the programs of the units of a group of the capacity `h`; `the_tower`: the group of `thePieces` is made from exactly these |
| `makers_ok` | they keep the contracts, with one factor `L^(κ (T+1))` for all `h ≤ T` |
| **`the_suspend`** | the births of everything that a group built after its own birth cost `≤ L^(κ (T+1)) S` for each event, after every command |
| **`the_structure_time`** | all births and commands of the units of the outermost group, for the first `m` events of an epoch that begins at any date |
| **`the_outer`** | the contract of the outermost program (`Outer.Good`); its clause `events` bounds the steps of the program itself for the first `N` events of an epoch, with all saves, without a term `n` |

`the_structure_time` counts the units; `the_outer` counts the whole program.  In both the sample is dense at all dates (`Truth.Ok`).
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Curve.Text (L one_le_pow pow_mono)
open RangeLIS.Curve.Ind (Truth)
open RangeLIS.Curve.Above (aboveR)
open Clock

variable {P : Programs}

/-- The programs of the units in a group of the capacity `h`. -/
def Programs.makers (P : Programs) : ℕ → Makers
  | 0 => ⟨P.leaf, idleG, idleS, P.bottom, P.fixLeg, P.fixTrans⟩
  | h + 1 => let G := P.leg (P.tower h)
    ⟨P.leaf, P.cross G (P.low (P.tower h) G), G, P.bottom, P.fixLeg, P.fixTrans⟩

/-- The groups of `thePieces` are made from these programs. -/
theorem the_tower (h : ℕ) : thePieces.all.tower h = groupWith ruleOf (thePieces.all.makers h) := by cases h <;> rfl

/-- **The units of every level keep their contracts.** -/
theorem makers_ok (H : P.Ok) (b : ℕ) : ∃ a κ, ∀ n T h, 2 ≤ n → h ≤ T → (P.makers h).Ok ⟨b, n, T⟩ (L n ^ a) (L n ^ (κ * (T + 1))) h := by
  obtain ⟨a₁, k₁, leaf⟩ := H.leaf b
  obtain ⟨a₄, k₄, bottom⟩ := H.bottom b
  obtain ⟨a₅, k₅, fixed⟩ := H.fixed b
  obtain ⟨a₃, leg⟩ := H.leg b
  obtain ⟨a₆, low⟩ := H.low b
  obtain ⟨a₂, kc, cross⟩ := H.cross b a₃ a₆
  obtain ⟨a₀, κ₀, tower⟩ := tower_ok H b
  obtain ⟨kl, leg⟩ := leg a₀
  obtain ⟨kw, low⟩ := low a₀ a₃
  obtain ⟨a, ha⟩ : ∃ a, a = a₁ + a₂ + a₃ + a₄ + a₅ := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = 2 * κ₀ + k₁ + k₄ + k₅ + kl + kw + kc := ⟨_, rfl⟩
  refine ⟨a, κ, fun n T h hn hT => ?_⟩
  have up : ∀ {x}, x ≤ a → L n ^ x ≤ L n ^ a := fun h => pow_mono n h
  have one : κ ≤ κ * (T + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have le₁ := (leaf n T _ hn (pow_mono n (show k₁ ≤ κ * (T + 1) by omega))).wider (up (by omega))
  have le₄ := (bottom n T _ hn (pow_mono n (show k₄ ≤ κ * (T + 1) by omega))).wider (up (by omega))
  have le₅ := fixed n T _ hn (pow_mono n (Nat.mul_le_mul_right (T + 1) (show k₅ ≤ κ by omega)))
  refine Makers.Good.times ?_
  cases h with
  | zero => exact ⟨le₁, fun h' e => by omega, le₄, le₅.1.wider (up (by omega)), le₅.2.wider (up (by omega))⟩
  | succ h =>
    obtain ⟨e, he⟩ : ∃ e, κ₀ * (T + 1) + κ₀ * (h + 1) = e := ⟨_, rfl⟩
    have big : e + kl + kw + kc ≤ κ * (T + 1) := by
      have x1 : κ₀ * (h + 1) ≤ κ₀ * (T + 1) := Nat.mul_le_mul_left _ (by omega)
      have x2 : kl + kw + kc ≤ (kl + kw + kc) * (T + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      have x3 : (2 * κ₀ + (kl + kw + kc)) * (T + 1) ≤ κ * (T + 1) := Nat.mul_le_mul_right _ (by omega)
      have x4 : (2 * κ₀ + (kl + kw + kc)) * (T + 1) = 2 * (κ₀ * (T + 1)) + (kl + kw + kc) * (T + 1) := by ring
      omega
    have pw : ∀ {i j k : ℕ}, i + j ≤ k → L n ^ i * L n ^ j ≤ L n ^ k := fun h => by rw [← pow_add]; exact pow_mono n h
    have G := tower n T h (L n ^ e) hn (by omega) (by rw [he])
    have G' := tower n T h (L n ^ (e + kl)) hn (by omega) (by rw [he]; exact pow_mono n (by omega))
    have G₁ := leg n T h _ (L n ^ (e + kl)) hn (one_le_pow _ _) (pw le_rfl) _ G
    have W := low n T h _ (L n ^ (e + kl + kw)) hn (one_le_pow _ _) (pw le_rfl) _ _ G' G₁
    have G₂ := leg n T h _ (L n ^ (e + kl + kw)) hn (one_le_pow _ _) (pw (by omega)) _ G
    have X := cross n T h _ (L n ^ (κ * (T + 1))) hn (one_le_pow _ _) (pw big) _ _ G₂ W
    have G₃ := leg n T h _ (L n ^ (κ * (T + 1))) hn (one_le_pow _ _) (pw (by omega)) _ G
    refine ⟨le₁, fun h' q => ?_, le₄, le₅.1.wider (up (by omega)), le₅.2.wider (up (by omega))⟩
    obtain rfl : h' = h := by omega
    exact ⟨X.wider (up (by omega)), G₃.wider (up (by omega))⟩

/-- **lem:suspend** for the written program: in a group of the capacity `h ≤ T`, what was built after its birth costs `≤ L^(κ (T+1)) S` for each event, after every command. -/
theorem the_suspend (b : ℕ) : ∃ κ, ∀ (n T h : ℕ) (W : Truth) (r : Life), 2 ≤ n → h ≤ T → r.Ok W ⟨b, n, T⟩ →
    (∀ D, r.G.I.D₀ ≤ D → D ≤ r.now → Cap r.G.N.g r.G.N.S h (r.G.I.pop W D).card) → ∀ k ≤ r.cs.length,
    let birth := (thePieces.all.makers h).birth
    let s := clock (paper (quota W.n r.G.N.S)) r k
    keys birth (s.jobs (r.date k)) ≤ keys birth ((State.birth r.G).jobs r.G.I.D₀) + L n ^ (κ * (T + 1)) * (r.events k * r.G.N.S) := by
  obtain ⟨a, κ, ok⟩ := makers_ok (Pieces.ok thePieces_ok) b
  refine ⟨κ + 27, fun n T h W r hn hT hr cap k hk => ?_⟩
  have z : Sizes r.G.N.g T W.n r.G.N.S := by rw [hr.size]; exact hr.nums.2
  obtain ⟨nice, g1, gS⟩ := nice_of z
  have H := ok n T h hn hT
  refine (lem_suspend hr.truth nice hr.right (heights hr) g1 gS hk _ fun J hJ => (job_price H hr cap hk J hJ).1).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ ?_) _)
  refine (Nat.mul_le_mul_left _ (gam_le W.n)).trans ?_
  rw [show W.n = n from hr.size, ← pow_add]
  refine pow_mono n ?_
  rw [Nat.add_mul]
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) _

/-- **lem:structure-time** for the units of the written program: the first `m` events of an epoch that begins at any date `e`, with all saves. -/
theorem the_structure_time (b : ℕ) : ∃ κ, ∀ (n S g T e m : ℕ) (W : Truth), 2 ≤ n → W.Ok b → W.n = n → Sizes g T n S → m ≤ S * aboveR n S → e + m ≤ W.es.length →
    let A := thePieces.all.makers T
    let r := rootLife ⟨S, g, T⟩ W (periodOf g S n) e m
    allCost A n r r.cs.length ≤ birthCost A r + L n ^ (κ * (T + 1)) * (m * S) ∧ birthCost A r ≤ L n ^ (κ * (T + 1)) * n := by
  obtain ⟨a, κ, ok⟩ := makers_ok (Pieces.ok thePieces_ok) b
  refine ⟨κ + 28, fun n S g T e m W hn hW wn z hm he => ?_⟩
  obtain ⟨h1, h2⟩ := structure_time hW wn z (ok n T T hn le_rfl) hm he
  have five : 5 ≤ L n := by have := Curve.Text.six_le n; omega
  have K' : L n ^ (κ * (T + 1)) * L n ^ 27 * 5 ≤ L n ^ ((κ + 28) * (T + 1)) := by
    refine (Nat.mul_le_mul_left _ five).trans ?_
    rw [← pow_add, ← pow_succ]
    refine pow_mono n ?_
    have : 28 ≤ 28 * (T + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    rw [Nat.add_mul]; omega
  refine ⟨h1.trans (Nat.add_le_add_left ?_ _), h2.trans ?_⟩
  · rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ K'
  · refine le_trans ?_ (Nat.mul_le_mul_right n K')
    rw [Nat.mul_assoc _ 5 n]; exact Nat.mul_le_mul_left _ (by omega)

/-- **The contract of the outermost program**, for the written program: births, the first `N` events of every epoch with all saves (`≤ K N S` steps), and queries. -/
theorem the_outer : OuterClaims theOuter := outer_claims (Pieces.ok thePieces_ok)

end RangeLIS.Short
