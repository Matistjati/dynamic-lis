module

public import RangeLIS.LowerWhole.MasksVotes

/-!
# Error bound for a prescribed readout

A trial reports masked bits, which need not equal the original product until we combine
them. The splitting of votes below generalises `randTile_out` to any readout.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small RangeLIS.Lower.Final
open RangeLIS.Lower.Rand Finset

namespace Voting

section Output

variable {P : Prog} {arr : Block → Vector → List ℤ} {observe : Block → Vector → List Bool}
  (final : ∀ b v₀ v, after (arr b v₀) (P.ops b v) = arr b v)
  (read : ∀ b v₀ v, P.read b ((lengths (arr b v₀) (P.ops b v)).map P.mod) = observe b v)
  (kb : ℕ) (D : RWLStruct) (h k : ℕ) (ω : Fin k → D.Coin h) (Bpre : ℕ → ℕ)
  (Brun : ℕ → ℕ → ℕ → ℕ)

include final read in
theorem accurate : ∀ (vs : List Vector) (v₀ : Vector) (st : Copies D k),
    (∀ g < nReport (P.all st.b vs), some (vote D k P.mod st.bud st.cps (P.all st.b vs) g) =
      ((lengths (arr st.b v₀) (P.all st.b vs))[g]?).map P.mod) →
    ((randTile kb P D h k ω Bpre Brun).runFrom st vs).1 =
      vs.map (fun v => observe st.b v)
  | [], _, _, _ => rfl
  | v :: vs, v₀, st, hv => by
    have e : P.all st.b (v :: vs) = P.ops st.b v ++ P.all st.b vs := List.flatMap_cons
    rw [e] at hv
    set o₁ := P.ops st.b v
    set o₂ := P.all st.b vs
    set cps' : Fin k → Option D.State × ℕ := fun i =>
      (cutW D st.bud (st.cps i).1 (st.cps i).2 o₁).1
    have hlen : (lengths (arr st.b v₀) o₁).length = nReport o₁ := lengths_length _ _
    have hL : lengths (arr st.b v₀) (o₁ ++ o₂) =
        lengths (arr st.b v₀) o₁ ++ lengths (arr st.b v) o₂ := by
      rw [lengths_append, final]
    -- the first vector
    have h1 : ∀ g < nReport o₁, some (vote D k P.mod st.bud st.cps o₁ g) =
        ((lengths (arr st.b v₀) o₁)[g]?).map P.mod := by
      intro g hg
      have := hv g (by rw [nReport_append]; omega)
      rw [hL, List.getElem?_append_left (by omega)] at this
      rw [← this]
      unfold vote
      congr 3
      funext i
      rw [cutW_append]
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by rw [cutW_length]; exact hg)]
    -- the others
    have h2 : ∀ g < nReport o₂, some (vote D k P.mod st.bud cps' o₂ g) =
        ((lengths (arr st.b v) o₂)[g]?).map P.mod := by
      intro g hg
      have := hv (nReport o₁ + g) (by rw [nReport_append]; omega)
      rw [hL, List.getElem?_append_right (by omega), hlen, Nat.add_sub_cancel_left] at this
      rw [← this]
      unfold vote
      congr 3
      funext i
      rw [cutW_append]
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by rw [cutW_length]; omega), cutW_length,
        Nat.add_sub_cancel_left]
    have ih := accurate vs v ⟨st.b, st.bud, cps'⟩ h2
    refine congrArg₂ List.cons ?_ ih
    change P.read st.b ((List.range (nReport o₁)).map (vote D k P.mod st.bud st.cps o₁)) =
      observe st.b v
    rw [← read st.b v₀ v]
    congr 1
    apply List.ext_getElem?
    intro g
    rw [List.getElem?_map, List.getElem?_map]
    by_cases hg : g < nReport o₁
    · rw [List.getElem?_range hg]
      exact h1 g hg
    · rw [List.getElem?_eq_none (by rw [List.length_range]; omega),
        List.getElem?_eq_none (by rw [hlen]; omega)]
      rfl

end Output

/-- The tile and budgets in both variants, with a variable number of voters. -/
def team (P : Prog) (kb : ℕ) (D : RWLStruct) (n h m cP : ℕ) (KP cU a b : ℚ)
    (ω : Fin (2 * m) → D.Coin h) : TileAlg :=
  randTile kb P D h (2 * m) ω (budPreQ cP KP)
    (fun N A R => budPreQ cP KP N + budRunQ cU a b n N A R)

def output (T : TileAlg) (B : Block) (vs : List Vector) :=
  (T.runFrom (T.pre B).1 vs).1

theorem error {P : Prog} {arr : Block → Vector → List ℤ} {observe : Block → Vector → List Bool}
    (init : ∀ B, P.init B = arr B Block.zeros)
    (final : ∀ B v₀ v, after (arr B v₀) (P.ops B v) = arr B v)
    (read : ∀ B v₀ v, P.read B ((lengths (arr B v₀) (P.ops B v)).map P.mod) = observe B v)
    (kb : ℕ) (D : RWLStruct) (n h m : ℕ) {cP : ℕ} {KP cU a b : ℚ}
    (hc : 0 ≤ cU) (ha : 0 ≤ a) (hb : 0 ≤ b) (B : Block) (vs : List Vector)
    (nums : nAssign (P.all B vs) ≤ n * P.nA B.C.toNat B.B.toNat ∧
      nReport (P.all B vs) ≤ n * P.nR B.C.toNat B.B.toNat)
    (hon : On D h P.mod (P.init B) (P.all B vs) cP KP
      (fun N => (cU : ℝ) * (N : ℝ) ^ (a : ℝ)) (fun N => (cU : ℝ) * (N : ℝ) ^ (b : ℝ))) :
    pr (fun ω => output (team P kb D n h m cP KP cU a b ω) B vs ≠ vs.map (observe B)) ≤
      (n : ℝ) * P.nR B.C.toNat B.B.toNat * (35 / 36) ^ m := by
  classical
  let O := P.all B vs
  let A := P.nA B.C.toNat B.B.toNat
  let R := P.nR B.C.toNat B.B.toNat
  let N := (P.init B).length
  let bp := budPreQ cP KP N
  let br := bp + budRunQ cU a b n N A R
  let fail := fun g => Fails D h P.mod bp br (P.init B) O g
  let bad := fun g (ω : Fin (2 * m) → D.Coin h) => m ≤ (univ.filter (fun i => fail g (ω i))).card
  have bound : ∀ g ∈ range (nReport O), pr (bad g) ≤ (35 / 36) ^ m := by
    intro g hg
    exact Counting.majority_error (fail g) m
      (fail_bound hon hc ha hb n A R nums.1 nums.2 g (mem_range.mp hg))
  refine (Counting.mono ?_).trans ((Counting.union_le _ _ bound).trans ?_)
  · intro ω hw
    by_contra hn
    apply hw
    refine accurate final read kb D h (2 * m) ω (budPreQ cP KP)
      (fun N A R => budPreQ cP KP N + budRunQ cU a b n N A R) vs Block.zeros _ ?_
    intro g hg
    have hlt : (univ.filter (fun i => fail g (ω i))).card < m :=
      lt_of_not_ge fun hb => hn ⟨g, mem_range.mpr hg, hb⟩
    change _ = ((lengths (arr B Block.zeros) O)[g]?).map P.mod
    rw [← init]
    exact vote_right D h P.mod m ω bp br _ O g hg hlt
  · rw [card_range]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast nums.2) (by positivity)

/-- Bounds for all scripts of a tile. The same calculation holds after masking. -/
theorem inside {P : Prog} {arr : Block → Vector → List ℤ} (hp : P.Good arr)
    (z : Sizes) (n : ℕ) (M : ℕ → ℕ → Bool) (x y : ℕ) (vs : List Vector)
    (hs : z.c * z.c ≤ z.b) (hl : vs.length = n) :
    let B := tileBlock n z M x y
    let O := P.all B vs
    let h := horizonW P z n
    (P.init B).length ≤ h ∧ O.length ≤ h ∧
      nAssign O ≤ n * P.nA z.c z.b ∧ nReport O ≤ n * P.nR z.c z.b := by
  intro B O h
  have hs' : B.C * B.C ≤ B.B := by
    change (z.c : ℤ) * z.c ≤ z.b
    exact_mod_cast hs
  have hc : B.C.toNat = z.c := Int.toNat_natCast _
  have hb : B.B.toNat = z.b := Int.toNat_natCast _
  have hsz := hp.size B rfl hs'
  have hn := all_nums hp B rfl hs' vs
  rw [hc, hb] at hsz hn
  rw [hl] at hn
  refine ⟨hsz.trans (Nat.le_add_right _ _), ?_, hn⟩
  rw [length_eq_nums]
  unfold h horizonW
  rw [Nat.mul_add]
  exact (Nat.add_le_add hn.1 hn.2).trans (Nat.le_add_left _ _)

theorem sizes_ok {x y H n : ℕ} (ht : TileExps x y H) (hn : 1 ≤ n) :
    let z := sizes x y H n
    z.c * z.c ≤ z.b ∧ z.c * z.b ≤ n ∧ z.c ≤ n := by
  intro z
  obtain ⟨hx, hxy, hH⟩ := ht
  have ht := root_pos H n
  have hr : z.c * z.b ≤ n := by
    change root H n ^ x * root H n ^ y ≤ n
    rw [← pow_add]
    exact (Nat.pow_le_pow_right ht hH).trans (root_pow_le (by omega) hn)
  refine ⟨?_, hr, (Nat.le_mul_of_pos_right _ z.hb).trans hr⟩
  change root H n ^ x * root H n ^ x ≤ root H n ^ y
  rw [← pow_add]; exact Nat.pow_le_pow_right ht (by omega)

end Voting
end RangeLIS.Lower.Whole
