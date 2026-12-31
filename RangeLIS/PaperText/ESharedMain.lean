import RangeLIS.PaperText.EShared
import RangeLIS.BelowHalf.SelRead

/-!
# `E*.lean`, part 20: `lem:shared` (a section of an earlier version of the text), answers and time, from the counted selector `RangeLIS.BelowHalf.Sel.selGood`

The program `Sel.Tree.build` is the procedure of the text: a balanced tree over the rows, at each node the function `θ` as a list of pieces, found at the drops of `δ` by binary search over the inputs. The library
calls the inputs *names*, the rows *sites*, the columns *arguments*. Coordinates are the same.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText
namespace E

open RangeLIS.BelowHalf.Ord (PMat)
open DynLIS.CubeOuter (Price lg)
open RangeLIS.BelowHalf.Sel (Family Fits Src Runs Osc)

/-- rows of `[x,y]` that input `i` has and that are feasible at `z` -/
def Cand (F : Frame) (l : ℤ → ℤ) (i z x y s : ℤ) : Prop := F.Feas s z ∧ l i ≤ s ∧ x ≤ s ∧ s ≤ y

/-- "the rows with this value": row `s` has the largest `ω_i(s) + σ(s,z)` among them -/
def BestIn (F : Frame) (σ : ℤ → ℤ → ℤ) (l : ℤ → ℤ) (ω : ℤ → ℤ → ℤ) (i z x y s : ℤ) : Prop := Cand F l i z x y s ∧ ∀ r, Cand F l i z x y r → ω i r + σ r z ≤ ω i s + σ s z

variable {F : Frame} {σ : ℤ → ℤ → ℤ} {K : ℤ} {l : ℤ → ℤ} {ω : ℤ → ℤ → ℤ}

/-- the matrices of the library -/
def matW (F : Frame) (K : ℤ) (l : ℤ → ℤ) (ω : ℤ → ℤ → ℤ) : PMat := ⟨fun i s => (1 ≤ i ∧ i ≤ K) ∧ F.Row s ∧ l i ≤ s, ω⟩
def matS (F : Frame) (σ : ℤ → ℤ → ℤ) : PMat := ⟨F.Feas, σ⟩
/-- names `1 … K`, sites `r₀ … r₁`, arguments up to `c₁` -/
def selFrame (F : Frame) (K : ℤ) : RangeLIS.BelowHalf.Sel.Frame := ⟨1, K, F.r₀, F.r₁, F.c₁⟩
/-- the first column of a row -/
def adm (F : Frame) (s : ℤ) : ℤ := max (F.a s) F.c₀

theorem family (hF : F.Mono) (hσ : F.Crossing σ) (hI : Inputs F K l ω) : Family (selFrame F K) (matW F K l ω) (matS F σ) l (adm F) where
  okF _ _ := Iff.rfl
  okM s z := by unfold matS selFrame adm Frame.Feas Frame.Row Frame.Col; dsimp only; omega
  lo_mono i k h1 h2 h3 := hI.mono i k h1 h2 h3
  ad_mono s s' h1 h2 h3 := by
    have := hF s s' ⟨h1, h2.trans h3⟩ ⟨h1.trans h2, h3⟩ h2
    unfold adm; omega
  incF i t j k h1 h2 h3 h4 := by
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := h3
    obtain ⟨⟨b1, b2⟩, b3, b4⟩ := h4
    refine ⟨⟨⟨⟨a1, a2⟩, b3, (hI.mono i t a1 h1 b2).trans b4⟩, ⟨b1, b2⟩, a3, b4.trans h2⟩, ?_⟩
    rcases h1.eq_or_lt with rfl | h1
    · exact (add_comm _ _).le
    rcases h2.eq_or_lt with rfl | h2
    · exact le_rfl
    · exact hI.cross i t j k a1 h1 b2 b3 a3 b4 h2
  incM i t j k h1 h2 h3 h4 := by
    refine ⟨⟨h4.down hF h3.1 h1, h4.later h2 h3.2.1⟩, ?_⟩
    have := hσ.drop h1 h2 (h4.down hF h3.1 h1) h4 h3.2.1
    simp only [matS]; omega

/-- "all `ω_i(s)` and `σ(s,z)` can be read", in at most `κ` steps, where they exist; also `l_i` and `a(s)` (the text does not mention these two) -/
structure Reads (R : Src) (κ : ℕ) (F : Frame) (σ : ℤ → ℤ → ℤ) (K : ℤ) (l : ℤ → ℤ) (ω : ℤ → ℤ → ℤ) : Prop where
  w : ∀ i s, 1 ≤ i → i ≤ K → F.Row s → l i ≤ s → (R.F i s).val = ω i s ∧ (R.F i s).cost ≤ κ
  s : ∀ s z, F.Feas s z → (R.M s z).val = σ s z ∧ (R.M s z).cost ≤ κ
  l : ∀ i, 1 ≤ i → i ≤ K → (R.low i).val = l i ∧ (R.low i).cost ≤ κ
  a : ∀ s, F.Row s → (R.adm s).val = max (F.a s) F.c₀ ∧ (R.adm s).cost ≤ κ

/-- the sum over the pairs of neighbours of the library is `Δ` -/
theorem osc_ok : Osc (matS F σ) (osc F σ) := fun _ _ _ _ h1 _ h2 => le_osc h1 h2

/-- all rows are runs of their own -/
def allRows (F : Frame) : List ℤ := (List.range (F.r₁ - F.r₀).toNat).map fun k : ℕ => F.r₀ + 1 + k

theorem runs_all : Runs (selFrame F K) (matW F K l ω) (matS F σ) (allRows F) := by
  have mem : ∀ e, e ∈ allRows F ↔ F.r₀ < e ∧ e ≤ F.r₁ := fun e => by
    simp only [allRows, List.mem_map, List.mem_range]
    exact ⟨fun ⟨k, h1, h2⟩ => by omega, fun h => ⟨(e - F.r₀ - 1).toNat, by omega, by omega⟩⟩
  refine ⟨List.pairwise_map.2 (List.pairwise_lt_range.imp fun h => by omega), fun e he => (mem e).1 he, fun z x n h1 h2 => ?_, fun i z n h1 h2 => ?_⟩
  · exact absurd ((mem _).2 ⟨by have := h1.1.1; omega, h2.1.2⟩) n
  · exact absurd ((mem _).2 ⟨by have := h1.2.1.1; omega, h2.2.1.2⟩) n

/-- **`lem:shared`**: "If all `ω_i(s)` and `σ(s,z)` can be read in `Õ(1)` time, then in `Õ(1+N+Δ)` time one can build a structure that answers the following question in `Õ(1)` time: for an input `i`, a column `z` and
an interval of rows, what is the largest `ω_i(s) + σ(s,z)` over the rows `s ≥ l_i` in the interval that are feasible at `z`, and what are the least and the greatest rows with this value?"
Here `N = r₁ - r₀ + 1`, and one unit is `C · lg n ^ e · (κ + 1)`, where a reader takes at most `κ` steps and `n` bounds the numbers of inputs, rows and columns.
The answer is `none` if there is no such row. -/
theorem _root_.RangeLIS.PaperText.lem_shared : ∃ C e : ℕ, ∀ (n κ : ℕ) (F : Frame) (σ : ℤ → ℤ → ℤ) (K : ℤ) (l : ℤ → ℤ) (ω : ℤ → ℤ → ℤ) (R : Src), F.Mono → F.Crossing σ → Inputs F K l ω → Reads R κ F σ K l ω →
    F.r₀ ≤ F.r₁ → K ≤ n → F.r₁ - F.r₀ ≤ n → F.c₁ - F.c₀ ≤ n → let T := RangeLIS.BelowHalf.Sel.Tree.build R (selFrame F K) (allRows F)
    (T.cost : ℤ) ≤ C * lg n ^ e * (κ + 1) * (1 + (F.r₁ - F.r₀ + 1) + Delta F σ) ∧
    ∀ i z x y, 1 ≤ i → i ≤ K → F.Col z → let r := T.val.read R (selFrame F K) i z x y
      r.cost ≤ C * lg n ^ e * (κ + 1) ∧ (r.val = none ↔ ∀ s, ¬ Cand F l i z x y s) ∧
      ∀ v s s', r.val = some (v, s, s') → IsGreatest {w | ∃ r, Cand F l i z x y r ∧ w = ω i r + σ r z} v ∧ IsLeast {r | BestIn F σ l ω i z x y r} s ∧ IsGreatest {r | BestIn F σ l ω i z x y r} s' := by
  obtain ⟨P, hP⟩ := RangeLIS.BelowHalf.Sel.selGood
  refine ⟨P.c, P.e, fun n κ F σ K l ω R hF hσ hI hR hr h1 h2 h3 => ?_⟩
  have fits : Fits (selFrame F K) (adm F) n := ⟨by unfold selFrame; dsimp only; omega, hr, h2, by unfold selFrame adm; dsimp only; omega⟩
  have reads : R.Reads κ (selFrame F K) (matW F K l ω) (matS F σ) l (adm F) :=
    ⟨fun i s h => hR.w i s h.1.1 h.1.2 h.2.1 h.2.2, fun s z h => hR.s s z h, fun i a b => hR.l i a b, fun s a b => hR.a s ⟨a, b⟩⟩
  obtain ⟨cost, right⟩ := hP n κ (selFrame F K) R (matW F K l ω) (matS F σ) l (adm F) (allRows F) (osc F σ) (family hF hσ hI) fits reads runs_all osc_ok
  refine ⟨?_, fun i z x y i1 i2 hz => ?_⟩
  · have len : ((allRows F).length : ℤ) = F.r₁ - F.r₀ := by unfold allRows; rw [List.length_map, List.length_range]; omega
    have c := Int.ofNat_le.2 cost
    push_cast [Price.unit] at c
    rw [len] at c
    refine c.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have e : ((Delta F σ : ℕ) : ℤ) = ∑ z ∈ Finset.Ico (selFrame F K).s0 (selFrame F K).s1, ((osc F σ z : ℕ) : ℤ) := by unfold Delta selFrame; push_cast; rfl
    rw [e]; omega
  · obtain ⟨⟨ans, c⟩, -⟩ := right i z x y i1 i2 hz.2
    refine ⟨c, ?_⟩
    have cand : ∀ s, (RangeLIS.BelowHalf.Sel.within (RangeLIS.BelowHalf.Ord.offer (matW F K l ω) (matS F σ) i) x y).ok z s ↔ Cand F l i z x y s := fun s =>
      ⟨fun ⟨⟨_, a⟩, b, d⟩ => ⟨d, b.2.2, a⟩, fun ⟨a, b, d⟩ => ⟨⟨trivial, d⟩, ⟨⟨i1, i2⟩, a.1, b⟩, a⟩⟩
    have win : ∀ s, RangeLIS.BelowHalf.Ord.Win (RangeLIS.BelowHalf.Sel.within (RangeLIS.BelowHalf.Ord.offer (matW F K l ω) (matS F σ) i) x y) z s ↔ BestIn F σ l ω i z x y s := fun s =>
      and_congr (cand s) ⟨fun h r hr => h r ((cand r).2 hr), fun h r hr => h r ((cand r).1 hr)⟩
    revert ans
    generalize ((RangeLIS.BelowHalf.Sel.Tree.build R (selFrame F K) (allRows F)).val.read R (selFrame F K) i z x y).val = o
    rcases o with _ | ⟨v, s, s'⟩
    · intro ans
      exact ⟨⟨fun _ s h => ans s ((cand s).2 h), fun _ => rfl⟩, fun _ _ _ h => by cases h⟩
    · rintro ⟨⟨w, hw, hv⟩, h4, h5⟩
      refine ⟨⟨fun h => (by cases h), fun h => absurd ((cand w).1 hw.1) (h w)⟩, fun v' t t' h => ?_⟩
      obtain ⟨rfl, rfl, rfl⟩ : v = v' ∧ s = t ∧ s' = t' := by simpa using h
      refine ⟨⟨⟨w, (cand w).1 hw.1, hv.symm⟩, ?_⟩, ⟨(win s).1 h4.1, fun r hr => h4.2 r ((win r).2 hr)⟩, (win s').1 h5.1, fun r hr => h5.2 r ((win r).2 hr)⟩
      rintro u ⟨r, hr, rfl⟩
      rw [← hv]; exact hw.2 r ((cand r).2 hr)

end E
end RangeLIS.PaperText
