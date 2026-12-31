import RangeLIS.Curve.PLine
import RangeLIS.Curve.OMask

/-!
# The text word for word, §14: one group between two dates; **`lem_group_line`** (lem:group-line)

**Paper:** `lem:group-line`.

| the text | here |
|---|---|
| a group with the transfers `T_τ`, inputs `i` with the profiles `ω^τ_i(x)`, `x ≥ ζ_i` (the macro `\fx`), at the entrance, at the dates `τ₀` and `τ` | `Passage`: `G.T s`, `G.ω s`, `G.ζ`; `s = false` is `τ₀`, `s = true` is `τ` |
| (eq:out): `g^τ_i(z)`, `ĝ^τ_i(z)` | `G.out true i z`, `G.frozen i z` |
| "Let `ω^{τ₀}` and `ω^τ` be connected by `k` signed patches through ordered families, and let `k` also bound the events of the group" | `Passage.Within k`: two `Path`s of `k` steps |
| the entrance of `(i, z)` at `τ`: the least best site | `G.Entrance i z x` |
| the desk (tab:desk), of which the proof uses lem:group-points, lem:frozen and the direct reads | `Desk.Good`; `PG` is `P_G`; `κ`, `φ` stand for the factors hidden in `≲` there |
| "`≲`" | the factor `c · lg n ^ e` with fixed `c`, `e` |
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Text

open DynLIS.CubeOuter (Price lg)
open RangeLIS.BelowHalf.Meet (Shape Mat Rising)
open RangeLIS.Curve.High (mx First)
open RangeLIS.Curve.Pass
open RangeLIS.Curve.Low (Clip wedge prod prod_rising)

/-- A group between the dates `τ₀` (`false`) and `τ` (`true`): the sites and ends are `d … e`, the inputs `n₀ … n₁`, the input `i` has the sites from `ζ i` on. -/
structure Passage where
  d : ℤ
  e : ℤ
  n₀ : ℤ
  n₁ : ℤ
  ζ : ℤ → ℤ
  ω : Bool → Mat
  T : Bool → Mat

namespace Passage

variable (G : Passage)

/-- The pairs (input, site) and (input, end). -/
def dom : Shape := ⟨G.n₀, G.n₁ + 1, G.e + 1, G.ζ⟩

/-- (eq:out), first formula. -/
def out (s : Bool) : Mat := fun i z => mx (G.ζ i) z fun x => G.ω s i x + G.T s x z

/-- (eq:out), second formula: the old profiles and the present group. -/
def frozen : Mat := fun i z => mx (G.ζ i) z fun x => G.ω false i x + G.T true x z

/-- The least best site of `g^τ_i(z)`. -/
def Entrance (i z x : ℤ) : Prop := First (G.ζ i) z (fun x => G.ω true i x + G.T true x z) x

/-- The profiles are connected by `k` patches, the transfers by `k` events, both through ordered families. -/
structure Within (k : ℕ) : Prop where
  first : ∀ i i', G.n₀ ≤ i → i ≤ i' → i' ≤ G.n₁ → G.d ≤ G.ζ i ∧ G.ζ i ≤ G.ζ i' ∧ G.ζ i' ≤ G.e
  profiles : Path G.dom k (G.ω false) (G.ω true)
  events : Path (wedge G.d (G.e + 1)) k (G.T false) (G.T true)

/-- The group as a row of one group. -/
def row : Row := ⟨1, G.d, G.e, G.n₁, fun _ => G.n₀, G.ζ, fun k => if k = 0 then G.ω else G.out, fun _ => G.T⟩

variable {G} {k : ℕ}

theorem Within.clip (h : G.Within k) : Clip G.dom G.d :=
  ⟨fun i hi => (h.first i i hi.1 le_rfl (Int.lt_add_one_iff.1 hi.2)).1, fun i i' h1 h2 h3 => (h.first i i' h1.1 h3 (Int.lt_add_one_iff.1 h2.2)).2.1⟩

/-- "We go from `g^{τ₀}` to `g^τ` by changing first the weights, and then the group": at most `k + k` patches. -/
theorem Within.exit (h : G.Within k) : Path G.dom (k + k) (G.out false) (G.out true) := h.profiles.prod h.clip h.events

theorem Path.end_ {S : Shape} {M M' : Mat} (h : Path S k M M') (s : Bool) (f : Bool → Mat) (e : f false = M) (e' : f true = M') : Rising S (f s) := by
  cases s
  · rw [e]; exact h.rising.1
  · rw [e']; exact h.rising.2

theorem Masks.more {S : Shape} {D : Mat} {m : ℕ} (h : Masks S k D) (hm : k ≤ m) : Masks S m D := by
  induction m, hm using Nat.le_induction with
  | base => exact h
  | succ m _ ih => exact ih.step ⟨fun _ _ => False, Or.inl (by
      constructor <;> simp_all [RangeLIS.BelowHalf.Meet.Boxed])⟩

theorem Within.good (h : G.Within k) : G.row.Good (2 * k) where
  names _ _ := le_rfl
  clip i i' h1 h2 h3 := h.first i i' h1 h2 h3
  next j hj s i z _ := by
    obtain rfl : j = 0 := Nat.lt_one_iff.1 hj
    rfl
  rises j hj s := by
    have : j = 0 ∨ j = 1 := Nat.le_one_iff_eq_zero_or_eq_one.1 hj
    rcases this with rfl | rfl
    · exact Path.end_ h.profiles s G.ω rfl rfl
    · exact Path.end_ h.exit s G.out rfl rfl
  raw j hj s := Path.end_ h.events s G.T rfl rfl
  masks j hj := by
    have : j = 0 ∨ j = 1 := Nat.le_one_iff_eq_zero_or_eq_one.1 hj
    rcases this with rfl | rfl
    · exact Masks.more h.profiles.masks (by omega)
    · exact Masks.more h.exit.masks (by omega)

end Passage

/-- **lem:group-line (Line).**  "Let `ℓ` requests `(i, 𝒳, 𝒵)` be given such that the names, the intervals `𝒳` of sites and the intervals `𝒵` of ends are ordered, and such that `𝒳` contains the entrance of `(i, z)` at `τ` for every `z ∈ 𝒵`.  Let `ω^τ_i - ω^{τ₀}_i` be given on `𝒳` by runs, with total length and variation `ν`.  Then `g^τ_i - g^{τ₀}_i` is found on all `𝒵` by runs in the time `≲ 1 + ℓ + ν + k + P_G`.  The variation of all these functions together is at most `4k`."

A request is `q = (q.i, [q.x₀, q.x₁], [q.j₀, q.j₁], q.runs)`; `Row.Wants` says that it lies in the domains, that `𝒳` has the entrances, and that `q.runs` are runs of the correction on `𝒳`; `Ask.Before` that two requests are ordered.  The program is `lineT`. -/
theorem lem_group_line : ∃ c₀ e₀ : ℕ, ∀ (ν : Type) (G : Passage) (Note : ℤ → ℤ → ν → Prop) (Q : Desk ν) (k κ φ PG n b : ℕ), G.Within k → Q.Good G.row Note 0 κ φ (2 * k) k PG →
    G.e - G.d < 2 ^ b → b ≤ lg n + 1 →
    ∀ L : List Ask, L.Pairwise Ask.Before → (∀ q ∈ L, G.row.Wants 0 q) →
    let ν := (L.map fun q => q.runs.length + vary (fun x => G.ω true q.i x - G.ω false q.i x) q.x₀ q.x₁).sum
    let r := lineT Q b L
    List.Forall₂ (fun q A => Runs (fun z => G.out true q.i z - G.out false q.i z) q.j₀ q.j₁ A) L r.val ∧
      (L.map fun q => vary (fun z => G.out true q.i z - G.out false q.i z) q.j₀ q.j₁).sum ≤ 4 * k ∧
      r.cost ≤ c₀ * lg n ^ e₀ * ((κ + 1) * (φ + 1) * (1 + L.length + ν + k) + PG) := by
  obtain ⟨P, hP⟩ := lineGood
  refine ⟨3 * P.c, P.e, fun ν G Note Q k κ φ PG n b hG hQ hb hn L hL hq => ?_⟩
  obtain ⟨h1, -, h3⟩ := hP ν G.row Note 0 κ φ (2 * k) k PG n b Q hG.good Nat.zero_lt_one hQ hb hn L hL hq
  refine ⟨h1, ?_, h3.trans ?_⟩
  · have := rows_vary (L := L.map fun q => (q.i, q.j₀, q.j₁)) hG.exit.masks (List.pairwise_map.2 (hL.imp fun h => ⟨h.1, h.2.2⟩))
      (fun x hx => by obtain ⟨q, h, rfl⟩ := List.mem_map.1 hx; exact (hq q h).exits.2.1)
      (fun x hx j a b => by
        obtain ⟨q, h, rfl⟩ := List.mem_map.1 hx
        have w := hq q h
        exact ⟨⟨w.name.1, Int.lt_add_one_iff.2 w.name.2⟩, w.exits.1.trans a, Int.lt_add_one_iff.2 (b.trans w.exits.2.2)⟩)
    rw [List.map_map] at this
    exact this.trans (by omega)
  · have e : P.unit n 0 = P.c * lg n ^ P.e := by unfold Price.unit; ring
    rw [e]
    set w := (L.map fun q => G.row.weight 0 q.i q.x₀ q.x₁ q.runs).sum with hw
    have ew : (L.map fun q => q.runs.length + vary (fun x => G.ω true q.i x - G.ω false q.i x) q.x₀ q.x₁).sum = w := rfl
    rw [ew]
    have a : (κ + 1) * (φ + 1) * (L.length + w + 2 * k + k + 1) ≤ (κ + 1) * (φ + 1) * (3 * (1 + L.length + w + k)) := Nat.mul_le_mul_left _ (by omega)
    calc _ ≤ P.c * lg n ^ P.e * ((κ + 1) * (φ + 1) * (3 * (1 + L.length + w + k)) + 3 * PG) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring

end RangeLIS.Curve.Text
