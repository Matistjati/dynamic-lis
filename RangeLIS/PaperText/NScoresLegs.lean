import RangeLIS.PaperText.DScores
import RangeLIS.PaperText.NSide

/-! # (F2) for the program, for any structure of one side of a layer

The same as `DScoresLegs.lean`, `DScoresLegsSpec.lean`, for any side `O : SideOps σ` with the contract `SideGood`; it is used for `legsT`. "The first legs are second legs in the block that is turned
by `180` degrees": `legOps O` of the library makes the structure `O` for the block and for the turned block. A layer without pivots stores nothing.

One thing is simpler than in `DScoresLegs.lean`: no search tree over the positions is kept beside the layer, because the structure of a side finds itself whether the point appears (the event of
`legOps` does not read the sign that it gets). -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText Steps DynLIS WaveLIS DynLIS.CubeOuter DynLIS.CubeBlock

variable {σ : Type} (O : SideOps σ) (inv : ℕ → ℕ → ℕ → ℤ → ℤ → (ℤ → ℤ) → List Point → σ → DirectLIS.Grid → ℕ → Prop)

/-- The first leg `ch((0,x),p)` of the pivot number `j`. The state is `none` for a layer without pivots. -/
def readFirstT (S M Y : ℕ) (s : Option (K9.Face σ)) (j x : ℕ) : Steps ℤ := match s with
  | none => do tick; return 0
  | some f => (legOps O S (M + Y) 0 M).readF f j x

/-- The second leg `ch(p,(M,z))` of the pivot number `i`. -/
def readSecondT (S M Y : ℕ) (s : Option (K9.Face σ)) (i z : ℕ) : Steps ℤ := match s with
  | none => do tick; return 0
  | some f => (legOps O S (M + Y) 0 M).readB f i z

/-- The build, from the points of the window by increasing position and the pivots by increasing key. (The scale is not used.) -/
def buildLT (S M Y : ℕ) (l : List (ℕ × ℕ)) (W : ℕ × ℕ) (_D : ℕ) : List (ℕ × ℕ) → Steps (Option (K9.Face σ))
  | [] => do tick; return none
  | p :: R => do
    let Z ← mapL cz l
    let ps ← mapL cz (p :: R)
    let f ← (legOps O S (M + Y) 0 M).build (wz W 0) Z ps
    return some f

/-- The point `c` appears or disappears: the new structure, the intervals of the first legs, those of the second legs. -/
def eventLT (S M Y : ℕ) (s : Option (K9.Face σ)) (c : ℕ × ℕ) : Steps (Option (K9.Face σ) × List (ℕ × ℕ) × Array (ℕ × ℕ)) := match s with
  | none => do tick; return (none, [], #[])
  | some f => do
    let o ← (legOps O S (M + Y) 0 M).event f (cz c) true
    let I ← mapL (fun e => spanA e.1) o.2.2
    let J ← mapL (fun e => spanB Y e.2) o.2.2
    let H ← toArrayL J
    return (some o.2.1, I, H)

/-- `s` is the structure for the legs of the pivots `R` in the window `W` of scale `D` and the points of `P`; at most `a` events since the build. -/
def IsLT (S M Y : ℕ) (P : Finset (ℕ × ℕ)) (W : ℕ × ℕ) (D : ℕ) (R : Array (ℕ × ℕ)) (a : ℕ) (s : Option (K9.Face σ)) : Prop :=
  IsPts M Y (inWin P W) ∧ W.2 ≤ Y ∧ IsScale S M D ∧ (∀ i < R.size, W.1 < R[i]!.2 ∧ R[i]!.2 ≤ W.2 ∧ R[i]!.1 ≤ M) ∧ match s with
    | none => R.size = 0
    | some f => ∃ a' ≤ a, K9.legInv inv S (M + Y) 0 M f (wz W (Nat.log 2 (D / S))) (gz (inWin P W)) (R.toList.map cz) a'

/-- (F2) for the program with the price `Q`: `u = c·(lg n)^e`, `n = M+Y`, for all blocks, windows and layers. The values in both legs, an event, the build. -/
def LegsLT (Q : Price) : Prop := ∀ S M Y : ℕ, 1 ≤ S →
    (∀ {P W D R a s}, IsLT inv S M Y P W D R a s →
      (∀ j < R.size, ∀ x, W.1 ≤ x → x < R[j]!.2 → (readFirstT O S M Y s j x).val = ch P (0, x) R[j]! ∧ (readFirstT O S M Y s j x).cost ≤ Q.unit (M + Y) 0) ∧
      ∀ i < R.size, ∀ z, R[i]!.2 ≤ z → z ≤ W.2 → (readSecondT O S M Y s i z).val = ch P R[i]! (M, z) ∧ (readSecondT O S M Y s i z).cost ≤ Q.unit (M + Y) 0) ∧
    (∀ {P P' W D R a s c}, IsLT inv S M Y P W D R a s → a < S → IsPts M Y P → IsPts M Y P' → Toggle c P P' → W.1 < c.2 → c.2 ≤ W.2 →
      let out := eventLT O S M Y s c
      IsLT inv S M Y P' W D R (a+1) out.val.1 ∧
      (out.val.2.1.length = R.size ∧ ∀ i < R.size, ∀ x, W.1 ≤ x → x < R[i]!.2 →
        (ch P' (0, x) R[i]! ≠ ch P (0, x) R[i]! ↔ out.val.2.1[i]!.1 ≤ x ∧ x ≤ out.val.2.1[i]!.2)) ∧
      F2b M P P' W R out.val.2.2 ∧ out.cost ≤ Q.unit (M + Y) 0 * (S + (R.size + 1) * (1 + D / S))) ∧
    ∀ {P W D l R}, IsPts M Y P → W.2 ≤ Y → l.toFinset = inWin P W → l.Pairwise (fun a b => a.1 < b.1) → IsScale S M D → len (inWin P W) ≤ 800 * D →
      R.Pairwise (fun a b => a.2 < b.2 ∧ b.1 < a.1) → (∀ p ∈ R, p ∈ inWin P W) → R.length * D ≤ #(inWin P W) →
      IsLT inv S M Y P W D R.toArray 0 (buildLT O S M Y l W D R).val ∧ (buildLT O S M Y l W D R).cost ≤ Q.unit (M + Y) 0 * (#(inWin P W) + 1)

/-- **(F2) for the program**, for any side with the contract `SideGood`. -/
theorem legsLT_spec {R₀ : Price} (hO : SideGood O inv R₀) : ∃ Q : Price, LegsLT O inv Q := by
  obtain ⟨R0, hR⟩ := faceLegs O R₀
  have hR := hR inv hO
  obtain ⟨Q, hQ⟩ := units R0 R0 8 1 8
  refine ⟨Q, fun S M Y hS => ?_⟩
  have hQ := hQ (M + Y)
  have hR := hR S (M + Y) 0 M hS
  simp only [LegReads] at hR
  generalize R0.unit (M + Y) 0 = u at *
  generalize Q.unit (M + Y) 0 = v at *
  obtain ⟨r1, r2, r3⟩ := hR
  refine ⟨?_, ?_, ?_⟩
  · rintro P W D R a s ⟨hP, hW, hD, hp, hs⟩
    rcases s with _ | f
    · dsimp only at hs
      exact ⟨fun j hj => by omega, fun j hj => by omega⟩
    obtain ⟨a', -, hs⟩ := hs
    constructor
    · intro j hj x x1 x2
      obtain ⟨p1, p2, p3⟩ := hp j hj
      obtain ⟨g1, g2⟩ := (r1 _ _ _ _ _ hs j _ (get_cz hj)).1 x (by unfold cz; dsimp only; omega) (wz_covers.2 ⟨by omega, by unfold cz; dsimp only; omega⟩)
      exact ⟨g1.trans (first_gz hP x1 x2.le p2), g2.trans (by omega)⟩
    · intro j hj z z1 z2
      obtain ⟨p1, p2, p3⟩ := hp j hj
      obtain ⟨g1, g2⟩ := (r1 _ _ _ _ _ hs j _ (get_cz hj)).2 z (by unfold cz; dsimp only; omega) (wz_covers.2 ⟨by unfold cz; dsimp only; omega, by omega⟩)
      exact ⟨g1.trans (second_gz hP p3 p1.le z1 z2), g2.trans (by omega)⟩
  · rintro P P' W D R a s c ⟨pA, hW, hD, hp, hs⟩ ha hP hP' ht h1 h2
    have pA' := inWin_pts (W := W) hP'
    have v1 : 1 ≤ v * (S + (R.size + 1) * (1 + D / S)) := Nat.mul_pos (by omega) (Nat.lt_of_lt_of_le hS (Nat.le_add_right _ _))
    rcases s with _ | f
    · dsimp only at hs
      exact ⟨⟨pA', hW, hD, hp, hs⟩, ⟨hs.symm, fun i hi => by omega⟩, ⟨hs.symm, fun i hi => by omega⟩, v1⟩
    obtain ⟨a', ha', hs⟩ := hs
    have fc : Fit (M + Y) (cz c).2 := by unfold Fit cz; dsimp only; omega
    have hh : (wz W (Nat.log 2 (D / S))).Holds (cz c).2 := wz_holds.2 (by unfold cz; dsimp only; omega)
    have ev := r3 f _ _ _ _ (gz (inWin P' W)) (cz c) (decide (c ∉ inWin P W)) hs (by omega) hh fc
    have g : if decide (c ∉ inWin P W) then Grew (gz (inWin P W)) (gz (inWin P' W)) (cz c) 0 M else Grew (gz (inWin P' W)) (gz (inWin P W)) (cz c) 0 M := by
      rcases ht.inWin h1 h2 with ⟨hc, e⟩ | ⟨hc, e⟩
      · rw [decide_eq_true hc, e]; exact grew_gz hc (e ▸ pA')
      · have t : c ∈ inWin P W := by rw [e]; exact mem_insert_self _ _
        rw [decide_eq_false (not_not.2 t), e]; exact grew_gz hc (e ▸ pA)
    obtain ⟨-, w2, w3, w4, w5⟩ := ev g
    simp only [eventLT, val_bind, val_pure, cost_bind, cost_pure, val_mapL, cost_mapL, val_toArrayL, cost_toArrayL, List.length_map]
    change (((legOps O S (M + Y) 0 M).event f (cz c) true).cost ≤ _) at w5
    change K9.legInv inv S (M + Y) 0 M ((legOps O S (M + Y) 0 M).event f (cz c) true).val.2.1 _ _ _ _ at w2
    change ((legOps O S (M + Y) 0 M).event f (cz c) true).val.2.2.length = _ at w3
    change ∀ (t : ℕ) (p : Point) o, _ → ((legOps O S (M + Y) 0 M).event f (cz c) true).val.2.2[t]? = some o → _ at w4
    generalize (legOps O S (M + Y) 0 M).event f (cz c) true = out at *
    rw [List.length_map, Array.length_toList] at w3 w5
    have told : ∀ i < R.size, ∃ o, out.val.2.2[i]? = some o := fun i hi => ⟨_, List.getElem?_eq_getElem (by omega)⟩
    refine ⟨⟨pA', hW, hD, hp, a' + 1, by omega, w2⟩, ⟨w3, fun i hi x x1 x2 => ?_⟩, ⟨by simpa using w3, fun i hi z z1 z2 => ?_⟩, ?_⟩
    · obtain ⟨p1, p2, p3⟩ := hp i hi
      obtain ⟨o, ho⟩ := told i hi
      have := (w4 i _ o (get_cz hi) ho).1 x (by unfold cz; dsimp only; omega) (wz_covers.2 ⟨by omega, by unfold cz; dsimp only; omega⟩)
      have e : (out.val.2.2.map fun e => spanA e.1)[i]! = spanA o.1 := by
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_map, ho]; rfl
      rw [e, ← spanA_spec, ← this]
      have q1 := first_gz pA x1 x2.le p2; have q2 := first_gz pA' x1 x2.le p2
      cases decide (c ∉ inWin P W) <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> rw [q1, q2]
      exact ne_comm
    · obtain ⟨p1, p2, p3⟩ := hp i hi
      obtain ⟨o, ho⟩ := told i hi
      have := bump_ne ((w4 i _ o (get_cz hi) ho).2 z (by unfold cz; dsimp only; omega) (wz_covers.2 ⟨by unfold cz; dsimp only; omega, by omega⟩))
      have e : (out.val.2.2.map fun e => spanB Y e.2).toArray[i]! = spanB Y o.2 := by
        rw [List.getElem!_toArray, List.getElem!_eq_getElem?_getD, List.getElem?_map, ho]; rfl
      rw [e, ← spanB_spec _ (by omega), ← this]
      have q1 := second_gz pA p3 p1.le z1 z2; have q2 := second_gz pA' p3 p1.le z1 z2
      cases decide (c ∉ inWin P W) <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> rw [q1, q2]
      exact ne_comm
    · have hk := (scale_pow hS hD).1
      change out.cost ≤ u * (S + (R.size + 1) * (1 + 2 ^ Nat.log 2 (D / S))) at w5
      rw [hk] at w5
      have n1 : R.size + 1 ≤ S + (R.size + 1) * (1 + D / S) :=
        (Nat.le_mul_of_pos_right _ (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_add_right 1 _))).trans (Nat.le_add_left _ _)
      generalize S + (R.size + 1) * (1 + D / S) = N at *
      have q := Nat.mul_le_mul_right N hQ
      have q1 : (8 * u + 1 * u + 8) * N = 8 * (u * N) + u * N + 8 * N := by ring
      have q2 : u * 1 ≤ u * N := Nat.mul_le_mul_left _ (by omega)
      omega
  · intro P W D l R hP hW e hl hD hlen hR hmem hr
    obtain ⟨k1, k2, k3⟩ := scale_pow hS hD
    have pA := inWin_pts (W := W) hP
    have hv : ∀ i < R.toArray.size, W.1 < R.toArray[i]!.2 ∧ R.toArray[i]!.2 ≤ W.2 ∧ R.toArray[i]!.1 ≤ M := fun i hi => by
      have h1 : R.toArray[i]! ∈ inWin P W := hmem _ (by rw [getElem!_pos R.toArray i hi, List.getElem_toArray]; exact List.getElem_mem _)
      obtain ⟨-, h2, h3⟩ := mem_filter.1 h1
      exact ⟨h2, h3, (pA.pos _ h1).2⟩
    rcases R with _ | ⟨p, R⟩
    · refine ⟨⟨pA, hW, hD, hv, rfl⟩, ?_⟩
      change 1 + 0 ≤ _
      exact Nat.mul_pos (by omega) (Nat.succ_pos _)
    have hlist := list_gz pA e hl
    have hcard : l.length = #(inWin P W) := by rw [← length_gz, ← hlist, List.length_map]
    have hpts := pts_gz pA (Nat.log 2 (D / S))
    have few : (gz (inWin P W)).length ≤ M + Y := by
      rw [length_gz]
      have := card_le_card_of_injOn (s := inWin P W) (t := Icc 1 M) Prod.fst (fun c hc => mem_coe.2 (mem_Icc.2 (pA.pos c hc))) fun a ha b hb h => pA.inj_pos a ha b hb h
      rw [Nat.card_Icc] at this; omega
    have low : Low S (wz W (Nat.log 2 (D / S))) (gz (inWin P W)) 0 M := by
      unfold Low; rw [hpts]
      change _ ≤ 800 * (S * 2 ^ Nat.log 2 (D / S))
      rw [k2]; exact (lis_gz pA).trans hlen
    obtain ⟨a, b⟩ := r2 (wz W (Nat.log 2 (D / S))) (gz (inWin P W)) ((p :: R).map cz) (gz_sorted pA) (small_gz pA) low
      (List.pairwise_map.2 (hR.imp fun h => ⟨by unfold cz; dsimp only; omega, by unfold cz; dsimp only; omega⟩))
      (fun q hq => by obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq; rw [hpts]; exact mem_gz.2 (hmem q' hq')) (by rw [hpts]; exact few)
    rw [hpts] at a b
    rw [length_gz, List.length_map] at b
    simp only [buildLT, val_bind, cost_bind, val_pure, cost_pure, val_mapL, cost_mapL, hlist]
    refine ⟨⟨pA, hW, hD, hv, 0, le_rfl, a⟩, ?_⟩
    change ((legOps O S (M + Y) 0 M).build (wz W 0) (gz (inWin P W)) ((p :: R).map cz)).cost ≤ u * (_ + (_ + 1) * (1 + 2 ^ Nat.log 2 (D / S))) at b
    rw [hcard]
    -- `rD ≤ m` and `1 ≤ r`, so `(r+1)(1+D/S) ≤ 4m`
    have hr1 : 1 ≤ (p :: R).length := by simp
    have hD1 : 2 ^ Nat.log 2 (D / S) ≤ D := by
      calc 2 ^ Nat.log 2 (D / S) ≤ S * 2 ^ Nat.log 2 (D / S) := Nat.le_mul_of_pos_left _ hS
        _ = D := k2
    generalize 2 ^ Nat.log 2 (D / S) = E at *
    generalize (p :: R).length = r at *
    generalize #(inWin P W) = m at *
    have c1 : (r + 1) * (1 + E) ≤ 4 * m := by
      calc (r + 1) * (1 + E) ≤ (2 * r) * (2 * D) := Nat.mul_le_mul (by omega) (by omega)
        _ = 4 * (r * D) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hr
    have c2 : r * 1 ≤ r * D := Nat.mul_le_mul_left _ k3
    have q := Nat.mul_le_mul_right (m + 1) hQ
    have e1 : (8 * u + 1 * u + 8) * (m + 1) = 8 * (u * (m + 1)) + u * (m + 1) + 8 * m + 8 := by ring
    have e2 : u * (m + (r + 1) * (1 + E)) ≤ u * (5 * (m + 1)) := Nat.mul_le_mul_left _ (by omega)
    have e3 : u * (5 * (m + 1)) = 5 * (u * (m + 1)) := by ring
    omega

end RangeLIS.PaperText.Cube
