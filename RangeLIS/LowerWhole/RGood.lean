module

public import RangeLIS.LowerWhole.RCut
public import RangeLIS.LowerWhole.Total

/-!
# Whole-array lower bound: error probability

* `good_boundW`: a copy fails a report (`Fails`) with probability at most `5/12`.
* `runs_inside`: for `2x ≤ y` every run is inside the hypotheses about the structure.
* `prog_rcorrect`: with `2·copiesHalf n` copies all votes in all tiles are right with probability at
  least `2/3`: at most `16n⁴` votes, each wrong with probability at most `(35/36)^copiesHalf n`.
  The operations of a tile do not depend on answers, so all sequences are fixed in advance.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small RangeLIS.Lower.Final
open RangeLIS.Lower.Rand Finset

theorem ex_mono {Ω : Type*} [Fintype Ω] {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) : ex f ≤ ex g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun ω _ => h ω)) (Nat.cast_nonneg _)

open Classical in
theorem good_boundW (D : RWLStruct) {cP KP cU a b : ℝ} {f : ℕ → ℕ} (hD : D.RCorrectUpTo f)
    (hcost : D.RCostW cP KP (fun N => cU * (N : ℝ) ^ a) (fun N => cU * (N : ℝ) ^ b))
    (hcU : 0 ≤ cU) (h n A R : ℕ) (arr : List ℤ) (O : List WOp) (harr : arr ≠ [])
    (hsm : SmallArr arr) (hah : arr.length ≤ h) (hOh : O.length ≤ h) (hv : WholeOps arr.length O)
    (hA : nAssign O ≤ n * A) (hR : nReport O ≤ n * R) (Bp Br : ℕ)
    (hBp : 24 * (KP * (arr.length : ℝ) ^ cP) ≤ Bp)
    (hBr : 24 * (KP * (arr.length : ℝ) ^ cP + (((arr.length : ℝ) + n * A) *
      (cU * (arr.length : ℝ) ^ a) + ((arr.length : ℝ) + n * R) * (cU * (arr.length : ℝ) ^ b))) ≤ Br)
    (g : ℕ) (hg : g < nReport O) :
    ((univ.filter (Fails D h f Bp Br arr O g)).card : ℝ) ≤ 5 / 12 * Fintype.card (D.Coin h) := by
  set N := arr.length
  set S1 := univ.filter (fun x : D.Coin h => Bp < (D.build h x arr).2)
  set S2 := univ.filter (fun x : D.Coin h => Br < ((D.inst h x).exec (D.build h x arr).1 O).2.2)
  set S3 := univ.filter (fun x : D.Coin h =>
    ¬ (((D.inst h x).exec (D.build h x arr).1 O).2.1[g]?).map f = ((lengths arr O)[g]?).map f)
  have hsub : univ.filter (Fails D h f Bp Br arr O g) ⊆ S1 ∪ S2 ∪ S3 := by
    intro x hx
    simp only [Fails, mem_filter, mem_univ, true_and, not_and_or, not_le] at hx
    simp only [S1, S2, S3, mem_union, mem_filter, mem_univ, true_and]
    tauto
  have hc : (0 : ℝ) < Fintype.card (D.Coin h) := by exact_mod_cast Fintype.card_pos
  have hpre : ex (fun x : D.Coin h => ((D.build h x arr).2 : ℝ)) ≤ KP * (N : ℝ) ^ cP := by
    have := hcost h arr [] harr hsm hah (Nat.zero_le _) (fun p y hp => by cases hp)
    simpa only [WLStruct.exec, nAssign, nReport, Nat.cast_zero, zero_mul, add_zero] using this
  have h1 : (S1.card : ℝ) ≤ Fintype.card (D.Coin h) / 24 :=
    markov_card (fun x => ((D.build h x arr).2 : ℝ)) (fun _ => Nat.cast_nonneg _) _
      hpre _ (fun x hx => lt_of_le_of_lt hBp (by exact_mod_cast hx))
  have hU : 0 ≤ cU * (N : ℝ) ^ a := mul_nonneg hcU (by positivity)
  have hQ' : 0 ≤ cU * (N : ℝ) ^ b := mul_nonneg hcU (by positivity)
  have hE2 := hcost h arr O harr hsm hah hOh hv
  have hAr : (nAssign O : ℝ) ≤ n * A := by exact_mod_cast hA
  have hQr : (nReport O : ℝ) ≤ n * R := by exact_mod_cast hR
  have h2 : (S2.card : ℝ) ≤ Fintype.card (D.Coin h) / 24 := by
    refine markov_card (fun x => (((D.inst h x).exec (D.build h x arr).1 O).2.2 : ℝ))
      (fun _ => Nat.cast_nonneg _)
      (KP * (N : ℝ) ^ cP + (((N : ℝ) + n * A) * (cU * (N : ℝ) ^ a) +
        ((N : ℝ) + n * R) * (cU * (N : ℝ) ^ b))) ?_ _
      (fun x hx => lt_of_le_of_lt hBr (by exact_mod_cast hx))
    have hE3 := (ex_mono (fun x : D.Coin h => le_add_of_nonneg_left
      (Nat.cast_nonneg (α := ℝ) (D.build h x arr).2))).trans hE2
    refine hE3.trans ?_
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_right hAr hU
    have := mul_le_mul_of_nonneg_right hQr hQ'
    have := mul_nonneg hN0 hU
    have := mul_nonneg hN0 hQ'
    linarith
  have h3 : (S3.card : ℝ) ≤ Fintype.card (D.Coin h) / 3 := by
    have hp := hD h arr O harr hsm hah hOh hv g hg
    rw [pr_eq, le_div_iff₀ hc] at hp
    have hsum := card_filter_add_card_filter_not (s := (univ : Finset (D.Coin h)))
      (fun x : D.Coin h => (((D.inst h x).exec (D.build h x arr).1 O).2.1[g]?).map f =
        ((lengths arr O)[g]?).map f)
    rw [card_univ] at hsum
    have hsum' : ((univ.filter (fun x : D.Coin h =>
        (((D.inst h x).exec (D.build h x arr).1 O).2.1[g]?).map f =
          ((lengths arr O)[g]?).map f)).card : ℝ) + S3.card = Fintype.card (D.Coin h) := by
      exact_mod_cast hsum
    have hp' : 2 / 3 * (Fintype.card (D.Coin h) : ℝ) ≤ ((univ.filter (fun x : D.Coin h =>
        (((D.inst h x).exec (D.build h x arr).1 O).2.1[g]?).map f =
          ((lengths arr O)[g]?).map f)).card : ℝ) := hp
    linarith
  have hu := card_le_card hsub
  have hu2 := card_union_le (S1 ∪ S2) S3
  have hu1 := card_union_le S1 S2
  have : ((univ.filter (Fails D h f Bp Br arr O g)).card : ℝ) ≤ S1.card + S2.card + S3.card := by
    exact_mod_cast hu.trans (hu2.trans (by omega))
  linarith

section Correct

variable {P : Prog} {arr : Block → Vector → List ℤ} (hP : P.Good arr) (kb : ℕ) (D : RWLStruct)
include hP

/-- **No run leaves the promise.** For `2x ≤ y`: in every tile the array is non-empty with values in
`{1, …, 2N}`, the assignments for all vectors are inside it with such values, and the length of the
array and the number of operations are at most `horizonW`, the bound that every copy is given. -/
theorem runs_inside {x y : ℕ} (hxy : 2 * x ≤ y) (H n : ℕ) (M : ℕ → ℕ → Bool)
    (vs : List (ℕ → Bool)) (hvs : vs.length = n) (i j : ℕ) :
    let z := sizes x y H n
    let b := tileBlock n z M i j
    let O := P.all b (vs.map (fun v => tileVec n z v j))
    P.init b ≠ [] ∧ SmallArr (P.init b) ∧ WholeOps (P.init b).length O ∧
      (P.init b).length ≤ horizonW P z n ∧ O.length ≤ horizonW P z n := by
  intro z b O
  have hsqN : z.c * z.c ≤ z.b := by
    change root H n ^ x * root H n ^ x ≤ root H n ^ y
    rw [← pow_add]; exact Nat.pow_le_pow_right (root_pos H n) (by omega)
  have hsq : b.C * b.C ≤ b.B := by
    change ((z.c : ℕ) : ℤ) * ((z.c : ℕ) : ℤ) ≤ ((z.b : ℕ) : ℤ)
    exact_mod_cast hsqN
  have hc : b.C.toNat = z.c := Int.toNat_natCast _
  have hb : b.B.toNat = z.b := Int.toNat_natCast _
  have h1 := hP.size b rfl hsq
  have h2 := all_nums hP b rfl hsq (vs.map (fun v => tileVec n z v j))
  rw [hc, hb] at h1
  rw [List.length_map, hvs, hc, hb] at h2
  refine ⟨hP.ne b, hP.small b, all_small hP b _, h1.trans (Nat.le_add_right _ _), ?_⟩
  have e : horizonW P z n = P.sz z.c z.b + (n * P.nA z.c z.b + n * P.nR z.c z.b) := by
    rw [← Nat.mul_add]; rfl
  rw [length_eq_nums, e]
  change nAssign O + nReport O ≤ _
  exact (Nat.add_le_add h2.1 h2.2).trans (Nat.le_add_left _ _)

theorem prog_rcorrect {x y H : ℕ} (hxy : 2 * x ≤ y) (hH : x + y ≤ H) (hH1 : 1 ≤ H)
    (hR4 : ∀ c b, 1 ≤ c → c * c ≤ b → P.nR c b ≤ 4 * (c * b))
    {cP : ℕ} {KP cU a b : ℚ} (hcU : 0 ≤ cU) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hD : D.RCorrectUpTo P.mod)
    (hcost : D.RCostW (cP : ℝ) (KP : ℝ) (fun N => (cU : ℝ) * (N : ℝ) ^ (a : ℝ))
      (fun N => (cU : ℝ) * (N : ℝ) ^ (b : ℝ))) :
    ROMvCorrect (rprogAlg kb x y H P D cP KP cU a b) := by
  classical
  intro n M vs hn hvs
  set z := sizes x y H n with hz
  set m := copiesHalf n
  set h := horizonW P z n
  set X := nBlk n z.c
  set Y := nBlk n (z.c * z.b)
  set Ω := Fin (2 * m) → D.Coin h
  have ht := root_pos H n
  have hsqN : z.c * z.c ≤ z.b := by
    change root H n ^ x * root H n ^ x ≤ root H n ^ y
    rw [← pow_add]; exact Nat.pow_le_pow_right ht (by omega)
  have hcbn : z.c * z.b ≤ n := by
    change root H n ^ x * root H n ^ y ≤ n
    rw [← pow_add]
    exact (Nat.pow_le_pow_right ht hH).trans (root_pow_le hH1 hn)
  have hcn : z.c ≤ n := (Nat.le_mul_of_pos_right _ z.hb).trans hcbn
  -- the tiles
  set B : ℕ → ℕ → Block := fun i j => tileBlock n z M i j
  set V : ℕ → List Vector := fun j => vs.map (fun v => tileVec n z v j)
  have hVl : ∀ j, (V j).length = n := fun j => by rw [List.length_map, hvs]
  have hsq : ∀ i j, (B i j).C * (B i j).C ≤ (B i j).B := fun i j => by
    change ((z.c : ℕ) : ℤ) * ((z.c : ℕ) : ℤ) ≤ ((z.b : ℕ) : ℤ)
    exact_mod_cast hsqN
  have hc : ∀ i j, (B i j).C.toNat = z.c := fun i j => Int.toNat_natCast _
  have hb' : ∀ i j, (B i j).B.toNat = z.b := fun i j => Int.toNat_natCast _
  set O : ℕ → ℕ → List WOp := fun i j => P.all (B i j) (V j)
  have hnums : ∀ i j, nAssign (O i j) ≤ n * P.nA z.c z.b ∧ nReport (O i j) ≤ n * P.nR z.c z.b := by
    intro i j
    have := all_nums hP (B i j) rfl (hsq i j) (V j)
    rwa [hVl, hc, hb'] at this
  have hsz : ∀ i j, (P.init (B i j)).length ≤ P.sz z.c z.b := by
    intro i j
    have := hP.size (B i j) rfl (hsq i j)
    rwa [hc, hb'] at this
  set Bp : ℕ → ℕ → ℕ := fun i j => budPreQ cP KP (P.init (B i j)).length
  set Br : ℕ → ℕ → ℕ := fun i j =>
    budPreQ cP KP (P.init (B i j)).length +
      budRunQ cU a b n (P.init (B i j)).length (P.nA z.c z.b) (P.nR z.c z.b)
  -- one vote
  set bad : ℕ × ℕ × ℕ → Finset Ω := fun q => univ.filter (fun ω => m ≤ (univ.filter
    (fun i => Fails D h P.mod (Bp q.1 q.2.1) (Br q.1 q.2.1) (P.init (B q.1 q.2.1))
      (O q.1 q.2.1) q.2.2 (ω i))).card)
  set W : ℝ := (Fintype.card (D.Coin h) : ℝ) ^ (2 * m)
  have hW : 0 < W := pow_pos (by exact_mod_cast Fintype.card_pos) _
  set p : ℝ := (35 / 36) ^ m
  have hbad : ∀ i j g, g < nReport (O i j) → ((bad (i, j, g)).card : ℝ) ≤ p * W := by
    intro i j g hg
    obtain ⟨hA, hR⟩ := hnums i j
    refine amplify (Fails D h P.mod (Bp i j) (Br i j) (P.init (B i j)) (O i j) g) m ?_
    refine good_boundW D hD hcost (by exact_mod_cast hcU) h n (P.nA z.c z.b) (P.nR z.c z.b)
      _ _ (hP.ne _) (hP.small _) ((hsz i j).trans (Nat.le_add_right _ _)) ?_
      (all_small hP _ _) hA hR _ _ (budPreQ_ge _) ?_ g hg
    swap
    · have h1 := budPreQ_ge (cP := cP) (KP := KP) (P.init (B i j)).length
      have h2 := budRunQ_ge hcU ha hb n (P.init (B i j)).length (P.nA z.c z.b) (P.nR z.c z.b)
      simp only [Br]
      push_cast
      linarith
    rw [length_eq_nums]
    have e : h = P.sz z.c z.b + (n * P.nA z.c z.b + n * P.nR z.c z.b) := by
      rw [← Nat.mul_add]; rfl
    change nAssign (O i j) + nReport (O i j) ≤ h
    omega
  -- all votes
  set I := (range X ×ˢ range Y ×ˢ range (n * P.nR z.c z.b)).filter
    (fun q => q.2.2 < nReport (O q.1 q.2.1))
  set Bad := I.biUnion bad
  have hIc : (I.card : ℝ) ≤ 16 * (n : ℝ) ^ 4 := by
    have h1 : I.card ≤ X * (Y * (n * P.nR z.c z.b)) := by
      refine (card_filter_le _ _).trans (le_of_eq ?_)
      rw [card_product, card_product, card_range, card_range, card_range]
    have h2 := tiles_le hcn hcbn
    have h3 := hR4 z.c z.b z.hc hsqN
    have h4 : X * (Y * (n * P.nR z.c z.b)) ≤ 16 * n ^ 4 := by
      calc X * (Y * (n * P.nR z.c z.b)) ≤ X * (Y * (n * (4 * (z.c * z.b)))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h3))
        _ = 4 * n * ((X * Y) * (1 * (z.c * z.b))) := by ring
        _ ≤ 4 * n * ((X * Y) * (z.c * (z.c * z.b))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ z.hc))
        _ ≤ 4 * n * (4 * n ^ 2) := Nat.mul_le_mul_left _ h2
        _ = 16 * n ^ 3 := by ring
        _ ≤ 16 * n ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (by omega))
    exact_mod_cast h1.trans h4
  have hBad : (Bad.card : ℝ) ≤ W / 3 := by
    have h1 : (Bad.card : ℝ) ≤ ∑ q ∈ I, ((bad q).card : ℝ) := by exact_mod_cast card_biUnion_le
    have h2 : ∑ q ∈ I, ((bad q).card : ℝ) ≤ I.card * (p * W) := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum (fun q hq => hbad q.1 q.2.1 q.2.2 (mem_filter.mp hq).2)
    have h3 := copies_err n
    have hp0 : 0 ≤ p := by positivity
    calc (Bad.card : ℝ) ≤ I.card * (p * W) := h1.trans h2
      _ ≤ 16 * (n : ℝ) ^ 4 * (p * W) := mul_le_mul_of_nonneg_right hIc (by positivity)
      _ = W / 3 * (p * (48 * (n : ℝ) ^ 4)) := by ring
      _ ≤ W / 3 * 1 := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = W / 3 := mul_one _
  -- outside `Bad` the output is right
  have hgood : ∀ ω : Ω, ω ∉ Bad →
      (((rprogAlg kb x y H P D cP KP cU a b).alg n ω).runFrom
        (((rprogAlg kb x y H P D cP KP cU a b).alg n ω).pre n M).1 vs).1 = vs.map (mv n M) := by
    intro ω hω
    refine tiled_correct kb (sizes x y H) _ n hn M vs (fun i hi j hj => ?_)
    refine randTile_out hP kb D h (2 * m) ω _ _ (V j) Block.zeros _ ?_
    intro g hg
    have hq : ω ∉ bad (i, j, g) := fun hb => hω (mem_biUnion.mpr
      ⟨(i, j, g), mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr hi, mem_product.mpr
        ⟨mem_range.mpr hj, mem_range.mpr (lt_of_lt_of_le hg (hnums i j).2)⟩⟩, hg⟩, hb⟩)
    have hlt := not_le.mp (fun hle => hq (mem_filter.mpr ⟨mem_univ _, hle⟩))
    have hv := vote_right D h P.mod m ω (Bp i j) (Br i j) (P.init (B i j)) (O i j) g hg hlt
    have ea : arr (B i j) Block.zeros = P.init (B i j) := (hP.init _).symm
    change _ = ((lengths (arr (B i j) Block.zeros) (O i j))[g]?).map P.mod
    rw [ea, ← hv]
    simp only [randTile, Br, B, hz]
    rfl
  -- probability
  have hΩ : Fintype.card Ω = Fintype.card (D.Coin h) ^ (2 * m) := by
    rw [Fintype.card_fun, Fintype.card_fin]
  have hWc : (Fintype.card Ω : ℝ) = W := by rw [hΩ]; push_cast; rfl
  have key : (2 / 3 : ℝ) * W ≤ ((univ.filter (fun ω : Ω =>
      (((rprogAlg kb x y H P D cP KP cU a b).alg n ω).runFrom
        (((rprogAlg kb x y H P D cP KP cU a b).alg n ω).pre n M).1 vs).1 =
          vs.map (mv n M))).card : ℝ) := by
    have h1 : univ \ Bad ⊆ univ.filter (fun ω : Ω =>
        (((rprogAlg kb x y H P D cP KP cU a b).alg n ω).runFrom
          (((rprogAlg kb x y H P D cP KP cU a b).alg n ω).pre n M).1 vs).1 =
            vs.map (mv n M)) := fun ω hω =>
      mem_filter.mpr ⟨mem_univ _, hgood ω (mem_sdiff.mp hω).2⟩
    have h2 := card_le_card h1
    have h3 : (univ \ Bad).card + Bad.card = Fintype.card Ω := by
      rw [card_sdiff_add_card_eq_card (subset_univ _), card_univ]
    have h3' : ((univ \ Bad).card : ℝ) + Bad.card = W := by rw [← hWc]; exact_mod_cast h3
    have h2' := (Nat.cast_le (α := ℝ)).mpr h2
    linarith
  have hfin : (2 / 3 : ℝ) ≤ pr (fun ω : Ω =>
      (((rprogAlg kb x y H P D cP KP cU a b).alg n ω).runFrom
        (((rprogAlg kb x y H P D cP KP cU a b).alg n ω).pre n M).1 vs).1 = vs.map (mv n M)) := by
    rw [pr_eq, le_div_iff₀ (by rw [hWc]; exact hW), hWc]
    exact key
  exact hfin

end Correct

end RangeLIS.Lower.Whole
