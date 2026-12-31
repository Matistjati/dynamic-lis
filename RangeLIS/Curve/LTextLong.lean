import RangeLIS.Curve.LTextScreens
import RangeLIS.Curve.LTextParts

/-!
# The text word for word, §9: **`lem_compress`** (lem:compress, Long lists)

**Paper:** `lem:compress`.

`F i z`: the pair is feasible.  A box may contain pairs that are not feasible, and also its corners need not be feasible.  A number of a screen is right for the feasible pairs of the box, and values are asked at feasible points only.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Text

open Steps
open RangeLIS.BelowHalf.Meet (Mat Shape)

/-- `t` is a *screen* of `D` for the boxes in the rectangle `S`: "For every box it returns a number that is the value of `D` on all feasible pairs of the box, or it flags the box."  "All lists have polynomial length": at most `n`. -/
def ScreensOn (n : ℕ) (t : List Box → Steps (List (Option ℤ))) (S : Shape) (F : ℤ → ℤ → Prop) (D : Mat) (price : ℕ → ℕ) (flags : ℕ) : Prop := ∀ bs : List Box, (∀ b ∈ bs, b.In S) → Ordered bs → bs.length ≤ n →
  List.Forall₂ (fun b o => ∀ c ∈ o, ∀ i z, b.Has i z → F i z → D i z = c) bs (t bs).val ∧ (t bs).val.countP Option.isNone ≤ flags ∧ (t bs).cost ≤ price bs.length

/-- `v` is a service for the values of `g` on ordered feasible points. -/
def ValuesOn (n : ℕ) (v : List (ℤ × ℤ) → Steps (List ℤ)) (S : Shape) (F : ℤ → ℤ → Prop) (g : Mat) (price : ℕ → ℕ) : Prop := ∀ ps : List (ℤ × ℤ), (∀ x ∈ ps, S.Feas x.1 x.2 ∧ F x.1 x.2) → OrderedPts ps → ps.length ≤ n →
  (v ps).val = ps.map (fun x => g x.1 x.2) ∧ (v ps).cost ≤ price ps.length

/-- "`g²` is `g¹` plus the number." -/
def plusT (read : ℤ → ℤ → Steps ℤ) (x : Pack × Option ℤ) : Steps (Pack × Option ℤ) :=
  match x.2 with
  | some c => do
    let a ← read x.1.1.r₁ x.1.1.c₁
    return (x.1, some (a + c))
  | none => return (x.1, none)

/-- **The new service**: "take the points as boxes"; "the at most `k` other points are asked in one call of the old service". -/
def longValues (test : List Box → Steps (List (Option ℤ))) (e : ℕ) (read : ℤ → ℤ → Steps ℤ) (v : List (ℤ × ℤ) → Steps (List ℤ)) (ps : List (ℤ × ℤ)) : Steps (List ℤ) := do
  let B ← mapL (fun x : ℤ × ℤ => (⟨x.1, x.1, x.2, x.2⟩ : Box)) ps
  let T ← partsT test e B
  let X ← zipT (fun (b : Box) (o : Option ℤ) => (((b, 1), o) : Pack × Option ℤ)) B T
  let P ← filterL (fun x => x.2.isNone) X
  let Z ← mapL (fun x => (x.1.1.r₁, x.1.1.c₁)) P
  let V ← v Z
  let V' ← mapL some V
  let Y ← traverseL (plusT read) X
  let R ← fillT Y V'
  mapL (fun x => x.2.getD 0) R

/-- The sum: `e + 1 ≤ L²` depths, each with one call of the old services. -/
theorem long_sum (l a q k P m : ℕ) (h6 : 6 ≤ l) (hq : 1 ≤ q) :
    thinκ l * (m + 1) + thinρ l (l ^ a * q + (l ^ a + 2)) k (l ^ a * (1 + P)) + (l ^ a + 2) * (m + 1) ≤ l ^ (a + 6) * (1 + m + q * (1 + k) + P) := by
  have w : 1 ≤ l ^ a := Nat.one_le_pow _ _ (by omega)
  obtain ⟨T, hT⟩ : ∃ T, T = l ^ a := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = q * (1 + k) := ⟨_, rfl⟩
  have u1 : 1 + k ≤ U := by rw [hU]; exact Nat.le_mul_of_pos_left _ hq
  rw [← hT] at w ⊢
  -- the price of a box, times the number of hulls
  have k1 : (T * q + (T + 2)) * (1 + k) ≤ 4 * T * U := by
    have : (T * q + (T + 2)) * (1 + k) = T * U + (T + 2) * (1 + k) := by rw [hU]; ring
    have h2 : (T + 2) * (1 + k) ≤ 3 * T * U := Nat.mul_le_mul (by omega) u1
    calc _ = _ := this
      _ ≤ T * U + 3 * T * U := by omega
      _ = _ := by ring
  have k2 : (T * q + (T + 2)) * (2 * k + 2) ≤ 8 * T * U := by
    calc _ = 2 * ((T * q + (T + 2)) * (1 + k)) := by ring
      _ ≤ 2 * (4 * T * U) := Nat.mul_le_mul_left _ k1
      _ = _ := by ring
  have k3 : (T * q + (T + 2)) * ((l + 1) * k + 1) ≤ (l + 1) * (4 * T * U) := by
    calc _ ≤ (T * q + (T + 2)) * ((l + 1) * (1 + k)) := Nat.mul_le_mul_left _ (by nlinarith)
      _ = (l + 1) * ((T * q + (T + 2)) * (1 + k)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ k1
  have t1 : U ≤ T * U := Nat.le_mul_of_pos_left _ w
  obtain ⟨X, hX⟩ : ∃ X, X = T * (1 + m + U + P) := ⟨_, rfl⟩
  have x1 : T * U ≤ X := by rw [hX]; exact Nat.mul_le_mul_left _ (by omega)
  have x2 : T * (1 + P) ≤ X := by rw [hX]; exact Nat.mul_le_mul_left _ (by omega)
  have x3 : T * (m + 1) ≤ X := by rw [hX]; exact Nat.mul_le_mul_left _ (by omega)
  have x4 : m + 1 ≤ X := (Nat.le_mul_of_pos_left _ w).trans x3
  have r1 : thinρ l (T * q + (T + 2)) k (T * (1 + P)) ≤ (l + 1) * (38 * X) + 2 * X := by
    unfold thinρ
    have y1 : (l + 1) * ((T * q + (T + 2)) * (2 * k + 2) + T * (1 + P) + 16 * k + 13) ≤ (l + 1) * (25 * X + 5 * X) := Nat.mul_le_mul_left _ (by nlinarith)
    have y2 : (l + 1) * (4 * T * U) ≤ (l + 1) * (4 * X) := Nat.mul_le_mul_left _ (by nlinarith)
    have y3 : (l + 1) * (38 * X) = (l + 1) * (25 * X + 5 * X) + 2 * ((l + 1) * (4 * X)) := by ring
    omega
  have r2 : thinκ l * (m + 1) ≤ thinκ l * X := Nat.mul_le_mul_left _ x4
  have r3 : (T + 2) * (m + 1) ≤ 3 * X := by nlinarith
  have r4 : thinκ l + (l + 1) * 38 + 5 ≤ l ^ 6 := by
    unfold thinκ
    have p2 : 36 ≤ l * l := Nat.mul_le_mul h6 h6
    have p4 : 1296 ≤ (l * l) * (l * l) := Nat.mul_le_mul p2 p2
    have p6 : 1296 * (l * l) ≤ (l * l) * (l * l) * (l * l) := Nat.mul_le_mul_right _ p4
    have : l ^ 6 = (l * l) * (l * l) * (l * l) := by ring
    rw [this]; nlinarith
  calc _ ≤ thinκ l * X + ((l + 1) * (38 * X) + 2 * X) + 3 * X := Nat.add_le_add (Nat.add_le_add r2 r1) r3
    _ = (thinκ l + (l + 1) * 38 + 5) * X := by ring
    _ ≤ l ^ 6 * X := Nat.mul_le_mul_right _ r4
    _ = _ := by rw [hX, hT, hU, pow_add]; ring

theorem pairs_zip : ∀ (B : List Box) (T : List (Option ℤ)), B.length = T.length → let X := List.zipWith (fun (b : Box) (o : Option ℤ) => (((b, 1), o) : Pack × Option ℤ)) B T
    X.map (fun x => x.1.1) = B ∧ X.map Prod.snd = T
  | [], [], _ => ⟨rfl, rfl⟩
  | b :: B, o :: T, h => by
    obtain ⟨h1, h2⟩ := pairs_zip B T (by simpa using h)
    exact ⟨by simpa using h1, by simpa using h2⟩
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-- The new service is right; `φ` bounds the flags. -/
theorem values_on {n r φ κ ρ e C : ℕ} {S : Shape} {F : ℤ → ℤ → Prop} {g₁ g₂ : Mat} {test : List Box → Steps (List (Option ℤ))} {read : ℤ → ℤ → Steps ℤ} {v : List (ℤ × ℤ) → Steps (List ℤ)} {price : ℕ → ℕ}
    (hr : ∀ i z, S.Feas i z → F i z → (read i z).val = g₁ i z ∧ (read i z).cost ≤ r) (ht : FlagsOn n (partsT test e) S (fun b c => ∀ i z, b.Has i z → F i z → g₂ i z - g₁ i z = c) κ φ ρ) (hv : ValuesOn n v S F g₂ price) (hp : ∀ m ≤ φ, price m ≤ C) :
    ValuesOn n (longValues test e read v) S F g₂ (fun ℓ => κ * (ℓ + 1) + ρ + C + (r + 9) * (ℓ + 1)) := by
  intro ps hF o hn
  obtain ⟨B, hB⟩ : ∃ B, B = ps.map fun x : ℤ × ℤ => (⟨x.1, x.1, x.2, x.2⟩ : Box) := ⟨_, rfl⟩
  have bl : B.length = ps.length := by rw [hB, List.length_map]
  have bF : ∀ b ∈ B, (S.Feas b.r₁ b.c₁ ∧ F b.r₁ b.c₁) ∧ b.Has b.r₁ b.c₁ := fun b hb => by
    rw [hB] at hb; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb
    exact ⟨hF x hx, ⟨le_rfl, le_rfl⟩, le_rfl, le_rfl⟩
  have bI : ∀ b ∈ B, b.In S := fun b hb => by
    rw [hB] at hb; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb
    refine ⟨⟨le_rfl, le_rfl⟩, fun p j h => ?_⟩
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    dsimp only at h1 h2 h3 h4
    rw [show p = x.1 by omega, show j = x.2 by omega]; exact (hF x hx).1
  have bO : Ordered B := by rw [hB]; exact List.pairwise_map.2 o
  obtain ⟨t1, t2, t3⟩ := ht B bI bO (by omega)
  have tl := t1.length_eq
  obtain ⟨z1, z2⟩ := zipT_spec (fun (b : Box) (o : Option ℤ) => (((b, 1), o) : Pack × Option ℤ)) B (partsT test e B).val
  obtain ⟨X, hX⟩ : ∃ X, X = (zipT (fun (b : Box) (o : Option ℤ) => (((b, 1), o) : Pack × Option ℤ)) B (partsT test e B).val).val := ⟨_, rfl⟩
  obtain ⟨x1, x2⟩ := pairs_zip B (partsT test e B).val tl
  rw [← z1, ← hX] at x1 x2
  have xl : X.length = ps.length := by rw [← bl, ← x1, List.length_map]
  have xa : ∀ x ∈ X, x.1.1 ∈ B ∧ ∀ c ∈ x.2, ∀ i z, x.1.1.Has i z → F i z → g₂ i z - g₁ i z = c := by
    generalize (partsT test e B).val = T at t1 x2
    rw [← x1, ← x2] at t1
    have := List.forall₂_same.1 (List.forall₂_map_right_iff.1 (List.forall₂_map_left_iff.1 t1))
    exact fun x hx => ⟨by rw [← x1]; exact List.mem_map_of_mem hx, this x hx⟩
  have xn : (X.filter fun x => x.2.isNone).length ≤ φ := by
    rw [← x2, List.countP_map] at t2
    rw [← List.countP_eq_length_filter]; exact t2
  have xo : X.Pairwise fun x y => Before x.1.1 y.1.1 := List.pairwise_map.1 (by rw [x1]; exact bO)
  -- the points without a number
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = (X.filter fun x => x.2.isNone).map fun x => (x.1.1.r₁, x.1.1.c₁) := ⟨_, rfl⟩
  have zl : Z.length = (X.filter fun x => x.2.isNone).length := by rw [hZ, List.length_map]
  have zx : (X.filter fun x => x.2.isNone).length ≤ X.length := List.length_filter_le _ _
  obtain ⟨v1, v2⟩ := hv Z (fun x hx => by
      rw [hZ] at hx; obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact (bF _ (xa y (List.mem_of_mem_filter hy)).1).1) (by
      rw [hZ]
      refine List.pairwise_map.2 ((xo.sublist List.filter_sublist).imp_of_mem fun {x y} hx hy h => ?_)
      have := (bI _ (xa x (List.mem_of_mem_filter hx)).1).1
      exact ⟨this.1.trans h.1, this.2.trans h.2⟩) (by omega)
  have v3 := v2.trans (hp _ (by omega))
  -- the numbers
  obtain ⟨Y, hY⟩ : ∃ Y, Y = X.map fun x => (x.1, x.2.map fun c => g₁ x.1.1.r₁ x.1.1.c₁ + c) := ⟨_, rfl⟩
  have pv : ∀ x ∈ X, (plusT read x).val = (x.1, x.2.map fun c => g₁ x.1.1.r₁ x.1.1.c₁ + c) ∧ (plusT read x).cost ≤ r := fun x hx => by
    obtain ⟨h1, h2⟩ := (bF _ (xa x hx).1).1
    unfold plusT
    cases x.2 with
    | none => exact ⟨rfl, Nat.zero_le _⟩
    | some c => simp only [val_bind, cost_bind, val_pure, cost_pure, (hr _ _ h1 h2).1]; exact ⟨rfl, (hr _ _ h1 h2).2⟩
  obtain ⟨y1, y2⟩ := each_spec (plusT read) X fun x hx => (pv x hx).2
  rw [List.map_congr_left fun x hx => (pv x hx).1, ← hY] at y1
  have yl : Y.length = X.length := by rw [hY, List.length_map]
  have fs := (fill_spec (G := fun b o => o = some (g₂ b.r₁ b.c₁)) Y (Z.map fun x => some (g₂ x.1 x.2))) (by
    have : (Y.filter fun x => x.2.isNone).map (fun x => x.1.1) = (X.filter fun x => x.2.isNone).map fun x => x.1.1 := by
      rw [hY, List.filter_map, List.map_map]
      simp only [Function.comp_def, Option.isNone_map]
    rw [this, hZ, List.map_map]
    exact List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun x _ => rfl)))
  obtain ⟨⟨f1, f2⟩, -, f4⟩ := fs
  have right : ∀ x ∈ (fillT Y (Z.map fun x => some (g₂ x.1 x.2))).val, x.2.getD 0 = g₂ x.1.1.r₁ x.1.1.c₁ := fun x hx => by
    rcases f2 x hx with ⟨h1, h2⟩ | h1
    · rw [hY] at h1; obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h1
      dsimp only at h2 ⊢
      cases e : y.2 with
      | none => rw [e] at h2; cases h2
      | some c =>
        obtain ⟨h3, h4⟩ := bF _ (xa y hy).1
        have := (xa y hy).2 c (by rw [e]; rfl) _ _ h4 h3.2
        simp only [Option.map_some, Option.getD_some]; omega
    · rw [h1]; rfl
  have fl : (fillT Y (Z.map fun x => some (g₂ x.1 x.2))).val.length = ps.length := by rw [← List.length_map (f := Prod.fst), f1, List.length_map, yl, xl]
  have vm : (v Z).val.map some = Z.map fun x => some (g₂ x.1 x.2) := by rw [v1, List.map_map]; rfl
  have vl : (v Z).val.length = Z.length := by rw [v1, List.length_map]
  simp only [longValues, val_bind, cost_bind, val_mapL, cost_mapL, val_filterL, cost_filterL, ← hB, ← hX, ← hZ, y1, vm, vl, fl]
  constructor
  · rw [List.map_congr_left right]
    have e1 : ∀ R : List (Pack × Option ℤ), R.map (fun x => g₂ x.1.1.r₁ x.1.1.c₁) = (R.map Prod.fst).map fun p : Pack => g₂ p.1.r₁ p.1.c₁ := fun R => by rw [List.map_map]; rfl
    have e2 : ∀ R : List (Pack × Option ℤ), R.map (fun x => g₂ x.1.1.r₁ x.1.1.c₁) = (R.map fun x => x.1.1).map fun b : Box => g₂ b.r₁ b.c₁ := fun R => by rw [List.map_map]; rfl
    have e3 : Y.map Prod.fst = X.map Prod.fst := by rw [hY, List.map_map]; rfl
    rw [e1, f1, e3, ← e1, e2, x1, hB, List.map_map]; rfl
  · have e : (r + 9) * (ps.length + 1) = (r + 1) * (ps.length + 1) + 8 * (ps.length + 1) := by ring
    rw [bl] at t3 z2
    rw [yl, xl] at f4
    rw [xl] at y2
    rw [e]
    omega

/-- **lem:compress (Long lists).**  "Let `Δ = g² - g¹` for two ordered scores, let `g¹` be read directly, and let `q ≥ 1`.  Suppose a screen of `Δ` flags at most `k` boxes of any ordered list and takes `≲ 1 + qℓ + P` time on `ℓ` boxes, and that the values of `g²` on `ℓ` ordered points take `≲ 1 + qℓ + P` time.  Then there is a screen of `Δ`, and a service for the values of `g²` on ordered points, that take `≲ 1 + ℓ + q(1 + k) + P` time.  The new screen flags at most `≲ k` boxes."

Here at most `k`.  That the scores are ordered is not needed, and `F` can be any set of pairs. -/
theorem lem_compress (a : ℕ) : ∃ b, ∀ (n : ℕ) (r₀ r₁ c₀ c₁ : ℤ) (F : ℤ → ℤ → Prop) (g₁ g₂ : Mat) (test : List Box → Steps (List (Option ℤ))) (read : ℤ → ℤ → Steps ℤ) (v : List (ℤ × ℤ) → Steps (List ℤ)) (k q P : ℕ), let S := full r₀ r₁ c₀ c₁
    1 ≤ q → (∀ i z, S.Feas i z → F i z → (read i z).val = g₁ i z ∧ (read i z).cost ≤ L n ^ a) →
    ScreensOn n test S F (fun i z => g₂ i z - g₁ i z) (fun ℓ => L n ^ a * (1 + q * ℓ + P)) k → ValuesOn n v S F g₂ (fun ℓ => L n ^ a * (1 + q * ℓ + P)) →
    ScreensOn n (partsT test (L n)) S F (fun i z => g₂ i z - g₁ i z) (fun ℓ => L n ^ b * (1 + ℓ + q * (1 + k) + P)) k ∧
      ValuesOn n (longValues test (L n) read v) S F g₂ (fun ℓ => L n ^ b * (1 + ℓ + q * (1 + k) + P)) := by
  refine ⟨a + 8, ?_⟩
  intro n r₀ r₁ c₀ c₁ F g₁ g₂ test read v k q P S hq hr ht hv
  have six := six_le n
  have one := one_le_pow n a
  have old : FlagsOn n test S (fun b c => ∀ i z, b.Has i z → F i z → g₂ i z - g₁ i z = c) (L n ^ a * q + (L n ^ a + 2)) k (L n ^ a * (1 + P)) := fun bs hb o hn => by
    obtain ⟨a1, a2, a3⟩ := ht bs hb o hn
    refine ⟨a1, a2, a3.trans ?_⟩
    beta_reduce
    nlinarith [Nat.zero_le (L n ^ a * q), Nat.zero_le (L n ^ a * bs.length)]
  have new := parts_on (W := fun b c => ∀ i z, b.Has i z → F i z → g₂ i z - g₁ i z = c) (fun b b' c h g i z h1 h2 => g i z (h i z h1) h2) old (by have := lt_L n; omega : n ≤ 2 ^ L n)
  have big : L n ^ (a + 6) * 64 ≤ L n ^ (a + 8) * 2 := by
    have : L n ^ (a + 8) = L n ^ (a + 6) * (L n * L n) := by ring
    rw [this, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by nlinarith)
  refine ⟨fun bs hb o hn => ?_, ?_⟩
  · obtain ⟨a1, a2, a3⟩ := new bs hb o hn
    exact ⟨a1, a2, a3.trans (((Nat.le_add_right _ _).trans (long_sum (L n) a q k P bs.length six hq)).trans (Nat.mul_le_mul_right _ (pow_mono n (by omega))))⟩
  · intro ps hp o hn
    obtain ⟨b1, b2⟩ := values_on (C := L n ^ a * (1 + q * k + P)) hr new hv (fun m hm => by beta_reduce; gcongr) ps hp o hn
    refine ⟨b1, b2.trans ?_⟩
    have s := long_sum (L n) a q k P ps.length six hq
    have p6 := pow_mono n (show a ≤ a + 6 by omega)
    have c1 : L n ^ a * (1 + q * k + P) ≤ L n ^ (a + 6) * (1 + ps.length + q * (1 + k) + P) := Nat.mul_le_mul p6 (by nlinarith)
    have c2 : (L n ^ a + 9) * (ps.length + 1) ≤ 10 * (L n ^ (a + 6) * (1 + ps.length + q * (1 + k) + P)) := by
      calc _ ≤ (10 * L n ^ (a + 6)) * (1 + ps.length + q * (1 + k) + P) := Nat.mul_le_mul (by omega) (by omega)
        _ = _ := by ring
    have c3 : 12 * (L n ^ (a + 6) * (1 + ps.length + q * (1 + k) + P)) ≤ L n ^ (a + 8) * (1 + ps.length + q * (1 + k) + P) := by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
    beta_reduce
    have s' := (Nat.le_add_right _ _).trans s
    omega

end RangeLIS.Curve.Text
