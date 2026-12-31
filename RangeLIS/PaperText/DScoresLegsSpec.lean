import RangeLIS.PaperText.DScoresLegs

/-! # (F2) for the program: what the structure of a layer returns, and in how many steps -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText Steps DynLIS WaveLIS DynLIS.CubeOuter DynLIS.CubeBlock

/-- **(F2) for the program**: there is one price `u = c·(lg n)^e`, `n = M+Y`, for all blocks, windows and layers. -/
theorem legs_spec : ∃ Q : Price, ∀ S M Y : ℕ, 1 ≤ S →
    (∀ {P W D R a s}, Is2 S M Y P W D R a s →
      (∀ j < R.size, ∀ x, W.1 ≤ x → x < R[j]!.2 → (readA S M Y s j x).val = ch P (0, x) R[j]! ∧ (readA S M Y s j x).cost ≤ Q.unit (M + Y) 0) ∧
      ∀ i < R.size, ∀ z, R[i]!.2 ≤ z → z ≤ W.2 → (readB S M Y s i z).val = ch P R[i]! (M, z) ∧ (readB S M Y s i z).cost ≤ Q.unit (M + Y) 0) ∧
    (∀ {P P' W D R a s c}, Is2 S M Y P W D R a s → a < S → IsPts M Y P → IsPts M Y P' → Toggle c P P' → W.1 < c.2 → c.2 ≤ W.2 →
      let out := event2 S M Y s c
      Is2 S M Y P' W D R (a+1) out.val.1 ∧
      (out.val.2.1.length = R.size ∧ ∀ i < R.size, ∀ x, W.1 ≤ x → x < R[i]!.2 →
        (ch P' (0, x) R[i]! ≠ ch P (0, x) R[i]! ↔ out.val.2.1[i]!.1 ≤ x ∧ x ≤ out.val.2.1[i]!.2)) ∧
      F2b M P P' W R out.val.2.2 ∧ out.cost ≤ Q.unit (M + Y) 0 * (S + (R.size + 1) * (1 + D / S))) ∧
    ∀ {P W D l R}, IsPts M Y P → W.2 ≤ Y → l.toFinset = inWin P W → l.Pairwise (fun a b => a.1 < b.1) → IsScale S M D → len (inWin P W) ≤ 800 * D →
      R.Pairwise (fun a b => a.2 < b.2 ∧ b.1 < a.1) → (∀ p ∈ R, p ∈ inWin P W) → R.length * D ≤ #(inWin P W) →
      Is2 S M Y P W D R.toArray 0 (build2 S M Y l W D R).val ∧ (build2 S M Y l W D R).cost ≤ Q.unit (M + Y) 0 * (#(inWin P W) + 1) := by
  obtain ⟨R0, hR⟩ := faceLegs Legs.legsProg sideGood'.1
  have hR := hR sideInv sideGood'.2.choose_spec
  obtain ⟨R', hT⟩ := tag_spec
  obtain ⟨Q, hQ⟩ := units R0 R' 8 1 8
  refine ⟨Q, fun S M Y hS => ?_⟩
  have hQ := hQ (M + Y)
  have hR := hR S (M + Y) 0 M hS
  obtain ⟨t1, t2⟩ := hT (M + Y)
  simp only [LegsGoodS, LegReads] at hR
  generalize R0.unit (M + Y) 0 = u at *
  generalize R'.unit (M + Y) 0 = u' at *
  generalize Q.unit (M + Y) 0 = v at *
  obtain ⟨r1, r2, r3⟩ := hR
  refine ⟨?_, ?_, ?_⟩
  · rintro P W D R a s ⟨hP, hW, hD, hp, hs⟩
    rcases s with _ | ⟨f, m⟩
    · dsimp only at hs
      exact ⟨fun j hj => by omega, fun j hj => by omega⟩
    obtain ⟨-, a', -, hs⟩ := hs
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
    rcases s with _ | ⟨f, m⟩
    · dsimp only at hs
      exact ⟨⟨pA', hW, hD, hp, hs⟩, ⟨hs.symm, fun i hi => by omega⟩, ⟨hs.symm, fun i hi => by omega⟩, v1⟩
    obtain ⟨hm, a', ha', hs⟩ := hs
    dsimp only at hm hs
    obtain ⟨e1, e2, e3⟩ := t1 (by omega : M ≤ M + Y) hm pA pA' (ht.inWin h1 h2)
    have fc : Fit (M + Y) (cz c).2 := by unfold Fit cz; dsimp only; omega
    have hh : (wz W (Nat.log 2 (D / S))).Holds (cz c).2 := wz_holds.2 (by unfold cz; dsimp only; omega)
    have ev := r3 f _ _ _ _ (gz (inWin P' W)) (cz c) (tagS m c).val.1 hs (by omega) hh fc
    have g : if (tagS m c).val.1 then Grew (gz (inWin P W)) (gz (inWin P' W)) (cz c) 0 M else Grew (gz (inWin P' W)) (gz (inWin P W)) (cz c) 0 M := by
      rcases ht.inWin h1 h2 with ⟨hc, e⟩ | ⟨hc, e⟩
      · rw [e1.2 hc, e]; exact grew_gz hc (e ▸ pA')
      · have t : (tagS m c).val.1 = false := by rw [← Bool.not_eq_true, e1, not_not, e]; exact mem_insert_self _ _
        rw [t, e]; exact grew_gz hc (e ▸ pA)
    obtain ⟨-, w2, w3, w4, w5⟩ := ev g
    simp only [event2, val_bind, val_pure, cost_bind, cost_pure, val_mapL, cost_mapL, val_toArrayL, cost_toArrayL, List.length_map]
    change (((legProg S M Y).event f (cz c) (tagS m c).val.1).cost ≤ _) at w5
    change K9.legInv sideInv S (M + Y) 0 M ((legProg S M Y).event f (cz c) (tagS m c).val.1).val.2.1 _ _ _ _ at w2
    change ((legProg S M Y).event f (cz c) (tagS m c).val.1).val.2.2.length = _ at w3
    change ∀ (t : ℕ) (p : Point) o, _ → ((legProg S M Y).event f (cz c) (tagS m c).val.1).val.2.2[t]? = some o → _ at w4
    generalize (legProg S M Y).event f (cz c) (tagS m c).val.1 = out at *
    rw [List.length_map, Array.length_toList] at w3 w5
    have told : ∀ i < R.size, ∃ o, out.val.2.2[i]? = some o := fun i hi => ⟨_, List.getElem?_eq_getElem (by omega)⟩
    refine ⟨⟨pA', hW, hD, hp, e2, a' + 1, by omega, w2⟩, ⟨w3, fun i hi x x1 x2 => ?_⟩, ⟨by simpa using w3, fun i hi z z1 z2 => ?_⟩, ?_⟩
    · obtain ⟨p1, p2, p3⟩ := hp i hi
      obtain ⟨o, ho⟩ := told i hi
      have := (w4 i _ o (get_cz hi) ho).1 x (by unfold cz; dsimp only; omega) (wz_covers.2 ⟨by omega, by unfold cz; dsimp only; omega⟩)
      have e : (out.val.2.2.map fun e => spanA e.1)[i]! = spanA o.1 := by
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_map, ho]; rfl
      rw [e, ← spanA_spec, ← this]
      have q1 := first_gz pA x1 x2.le p2; have q2 := first_gz pA' x1 x2.le p2
      cases (tagS m c).val.1 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> rw [q1, q2]
      exact ne_comm
    · obtain ⟨p1, p2, p3⟩ := hp i hi
      obtain ⟨o, ho⟩ := told i hi
      have := bump_ne ((w4 i _ o (get_cz hi) ho).2 z (by unfold cz; dsimp only; omega) (wz_covers.2 ⟨by unfold cz; dsimp only; omega, by omega⟩))
      have e : (out.val.2.2.map fun e => spanB Y e.2).toArray[i]! = spanB Y o.2 := by
        rw [List.getElem!_toArray, List.getElem!_eq_getElem?_getD, List.getElem?_map, ho]; rfl
      rw [e, ← spanB_spec _ (by omega), ← this]
      have q1 := second_gz pA p3 p1.le z1 z2; have q2 := second_gz pA' p3 p1.le z1 z2
      cases (tagS m c).val.1 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> rw [q1, q2]
      exact ne_comm
    · have hk := (scale_pow hS hD).1
      change out.cost ≤ u * (S + (R.size + 1) * (1 + 2 ^ Nat.log 2 (D / S))) at w5
      rw [hk] at w5
      have n1 : R.size + 1 ≤ S + (R.size + 1) * (1 + D / S) :=
        (Nat.le_mul_of_pos_right _ (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_add_right 1 _))).trans (Nat.le_add_left _ _)
      generalize S + (R.size + 1) * (1 + D / S) = N at *
      have q := Nat.mul_le_mul_right N hQ
      have q1 : (8 * u + 1 * u' + 8) * N = 8 * (u * N) + u' * N + 8 * N := by ring
      have q2 : u' * 1 ≤ u' * N := Nat.mul_le_mul_left _ (by omega)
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
    obtain ⟨m1, m2⟩ := t2 (by omega : M ≤ M + Y) pA e
    rw [hpts] at a b
    rw [length_gz, List.length_map] at b
    simp only [build2, val_bind, cost_bind, val_pure, cost_pure, val_mapL, cost_mapL, hlist] at m1 m2 ⊢
    refine ⟨⟨pA, hW, hD, hv, m1, 0, le_rfl, a⟩, ?_⟩
    change ((legProg S M Y).build (wz W 0) (gz (inWin P W)) ((p :: R).map cz)).cost ≤ u * (_ + (_ + 1) * (1 + 2 ^ Nat.log 2 (D / S))) at b
    rw [hcard] at m2 ⊢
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
    have e1 : (8 * u + 1 * u' + 8) * (m + 1) = 8 * (u * (m + 1)) + u' * (m + 1) + 8 * m + 8 := by ring
    have e2 : u * (m + (r + 1) * (1 + E)) ≤ u * (5 * (m + 1)) := Nat.mul_le_mul_left _ (by omega)
    have e3 : u * (5 * (m + 1)) = 5 * (u * (m + 1)) := by ring
    omega

end RangeLIS.PaperText.Cube
