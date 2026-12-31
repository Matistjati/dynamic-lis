import RangeLIS.Curve.KBirthBorn

/-!
# D4, the birth of a high cell: the ways and the zero profiles

**Paper:** `lem:high-step`.

"At birth with a known set of names, first build independent geometry and static profiles."  "They have one fixed initial oracle, the static reads at birth."

| program | value | cost |
|---|---|---|
| `trailT` | `trailT_spec`: the route and its cuts | `4 · route + h (b + 4) + 6` |
| `waysT` (inside `flankT`) | `way_get` | |
| `zerosT` | `zerosT_spec`: the change zero at each cut of each name | `≲ s` for a name with at most `s` cuts |
| `gainT` at the birth | `gain_zero` | `≲ 1` |
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Tall

open Steps
open WaveLIS (Point)
open RangeLIS.BelowHalf.Store (Table tableGood vecGood)
open RangeLIS.Curve.Net (Role)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (first Cheap)

variable {A : Maker}

/-! ### The ways -/

/-- The way of the name `i` with the slot `s`. -/
def trail {m : ℕ} (N : Pass.Nest m) (s i : ℤ) : Trail := ⟨N.route i, (s :: (N.route i).map Role.y).toArray⟩

theorem trailT_spec {W : Pass.Field} {F b h : ℕ} (hF : F ≤ 2 ^ b) {N : Pass.Nest h} {w y lo hi : ℤ} (ok : N.Ok W w y lo hi) (hB : N.Below F) (hw : N.width < 2 ^ b) (s i : ℤ) (h1 : lo ≤ i) (h2 : i ≤ hi) :
    (trailT b N s i).val = trail N s i ∧ (trailT b N s i).cost ≤ 3 * (N.width + h * F) + h * (b + 4) + 4 := by
  obtain ⟨a1, a2⟩ := routeT_spec hF N ok hB hw i h1 h2 []
  rw [List.append_nil] at a1
  have l := Pass.Nest.route_length N hB i
  refine ⟨by simp only [trailT, val_bind, val_pure, val_mapL, val_toArrayL, a1]; rfl, ?_⟩
  simp only [trailT, cost_bind, cost_pure, cost_mapL, cost_toArrayL, val_mapL, a1, List.length_cons, List.length_map]
  omega

theorem trail_size {F h : ℕ} {N : Pass.Nest h} (hB : N.Below F) (s i : ℤ) : (trail N s i).cuts.size ≤ N.width + h * F + 1 := by
  have := Pass.Nest.route_length N hB i
  simp only [trail, List.size_toArray, List.length_cons, List.length_map]; omega

theorem countT_val : ∀ (m : ℕ) (k : ℤ), (countT m k).val = (List.range m).map fun j : ℕ => k + j
  | 0, _ => rfl
  | m + 1, k => by
    simp only [countT, val_bind, val_pure, countT_val m (k + 1), List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    · simp
    · exact List.map_congr_left fun j _ => by simp only [Function.comp, Nat.succ_eq_add_one]; push_cast; ring

/-- Number `i - n₀` of the array of all names. -/
theorem way_get {n₀ n₁ : ℤ} (g : ℤ → Trail) {i : ℤ} (h1 : n₀ ≤ i) (h2 : i ≤ n₁) : ((countT (n₁ + 1 - n₀).toNat n₀).val.map g).toArray.getD (i - n₀).toNat ⟨[], #[]⟩ = g i := by
  have : (i - n₀).toNat < (n₁ + 1 - n₀).toNat := by omega
  rw [countT_val]
  simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map, List.getElem?_range this, Option.map_some, Option.getD_some]
  congr 1; omega

/-! ### The change zero -/

/-- The profiles of a way at the birth. -/
def zeros (J : Place) (w : Trail) : Array Stripe := (w.cuts.toList.map fun _ => (Stripe.zeroT J.d J.e).val).toArray

theorem zeros_size (J : Place) (w : Trail) : (zeros J w).size = w.cuts.size := by simp [zeros]

theorem zeros_get {J : Place} (h : J.d ≤ J.e) {w : Trail} {k : ℕ} {X : Stripe} (e : (zeros J w)[k]? = some X) : X.IsFor J.d J.e fun _ => 0 := by
  simp only [zeros, List.getElem?_toArray, List.getElem?_map, Option.map_eq_some_iff] at e
  obtain ⟨_, _, rfl⟩ := e
  exact (zeroT_spec (n := (J.e - J.d).toNat) vecGood.2 h (by omega)).1

/-- **The table of the profiles at the birth.** -/
theorem zerosT_spec {J : Place} {n s : ℕ} {n₀ n₁ : ℤ} (hJ : J.d ≤ J.e) (hn : J.e - J.d ≤ n) (h₀ : n₀ ≤ n₁) (h₁ : n₁ - n₀ ≤ n) : ∀ (L : List Trail) (i : ℤ) (T : Table (Array Stripe)) (G : ℤ → Option (Array Stripe)),
    Table.Is n₀ n₁ T G → n₀ ≤ i → i + L.length ≤ n₁ + 1 → (∀ w ∈ L, w.cuts.size ≤ s) →
    (∃ G', Table.Is n₀ n₁ (zerosT J i L T).val G' ∧ (∀ j < i, G' j = G j) ∧ ∀ (k : ℕ) (w : Trail), L[k]? = some w → G' (i + k) = some (zeros J w)) ∧
      (zerosT J i L T).cost ≤ L.length * (s * (2 * vecGood.1.unit n 0 + 2) + tableGood.1.unit n 0 + 3) + 1
  | [], i, T, G, hT, _, _, _ => ⟨⟨G, hT, fun _ _ => rfl, fun k w e => by simp at e⟩, by simp only [zerosT, cost_bind, cost_tick, cost_pure]; omega⟩
  | w :: L, i, T, G, hT, h1, h2, hs => by
    rw [List.length_cons] at h2; push_cast at h2
    obtain ⟨p1, p2⟩ := ((tableGood.2 (Array Stripe) n n₀ n₁ h₀ h₁).2 T G hT i h1 (by omega)).2 (zeros J w)
    obtain ⟨⟨G', g1, g2, g3⟩, g4⟩ := zerosT_spec hJ hn h₀ h₁ L (i + 1) _ _ p1 (by omega) (by omega) fun w' h' => hs w' (List.mem_cons_of_mem _ h')
    have e : (zerosT J i (w :: L) T).val = (zerosT J (i + 1) L (T.put i (zeros J w)).val).val := by simp only [zerosT, val_bind, val_traverseL, val_toArrayL]; rfl
    have ec : (zerosT J i (w :: L) T).cost = 1 + ((traverseL (fun _ : ℤ => Stripe.zeroT J.d J.e) w.cuts.toList).cost + ((w.cuts.size + 1) + ((T.put i (zeros J w)).cost + (zerosT J (i + 1) L (T.put i (zeros J w)).val).cost))) := by
      simp only [zerosT, cost_bind, cost_tick, val_bind, val_traverseL, val_toArrayL, cost_toArrayL, List.length_map, Array.length_toList]; rfl
    have z := (zeroT_spec (n := n) vecGood.2 hJ hn).2
    have t := cost_traverseL_le (fun _ : ℤ => Stripe.zeroT J.d J.e) w.cuts.toList _ fun _ _ => z
    have hw := hs w List.mem_cons_self
    refine ⟨⟨G', by rw [e]; exact g1, fun j hj => ?_, fun k w' hk => ?_⟩, ?_⟩
    · rw [g2 j (by omega), if_neg (by omega)]
    · cases k with
      | zero =>
        rw [List.getElem?_cons_zero, Option.some_inj] at hk; subst hk
        rw [Nat.cast_zero, add_zero, g2 i (by omega), if_pos rfl]
      | succ k =>
        rw [List.getElem?_cons_succ] at hk
        have := g3 k w' hk
        rwa [show i + 1 + (k : ℤ) = i + ((k + 1 : ℕ) : ℤ) by push_cast; ring] at this
    · rw [ec]
      rw [Array.length_toList] at t
      have := Nat.mul_le_mul_right (2 * vecGood.1.unit n 0 + 2) hw
      rw [List.length_cons]
      nlinarith

/-- The price of a zero change. -/
def gainC (n : ℕ) : ℕ := tableGood.1.unit n 0 + (lg n + 1) + vecGood.1.unit n 0

/-- **Reading a zero profile.** -/
theorem gain_zero {F : Flank A} {v : Ver} {n : ℕ} {G : ℤ → Option (Array Stripe)} {i : ℤ} (hJ : F.J.d ≤ F.J.e) (hn : F.J.e - F.J.d ≤ n) (h₁ : F.n₁ - F.n₀ ≤ n) (hT : Table.Is F.n₀ F.n₁ v.prof G) (h1 : F.n₀ ≤ i) (h2 : i ≤ F.n₁)
    (hG : ∀ P, G i = some P → ∀ (k : ℕ) (X : Stripe), P[k]? = some X → X.IsFor F.J.d F.J.e fun _ => 0) (hs : (F.way i).cuts.size ≤ n) {x : ℤ} (hx : F.J.d ≤ x ∧ x ≤ F.J.e) (c : ℤ) : (F.gainT v c i x).val = 0 ∧ (F.gainT v c i x).cost ≤ gainC n := by
  obtain ⟨⟨a1, a2⟩, -⟩ := (tableGood.2 (Array Stripe) n F.n₀ F.n₁ (h1.trans h2) h₁).2 _ G hT i h1 h2
  have b2 := DynLIS.CubeBlock.K3.first_cost_le (p := fun k : ℤ => (return decide (c ≤ (F.way i).cuts.getD k.toNat 0) : Steps Bool)) (lo := 0) (hi := ((F.way i).cuts.size : ℤ) - 1) (N := n) (κ := 0) (by omega) fun k _ _ => le_rfl
  have ev : (F.gainT v c i x) = (do
      let L ← v.prof.get i
      let k ← first 0 (((F.way i).cuts.size : ℤ) - 1) fun k => return decide (c ≤ (F.way i).cuts.getD k.toNat 0)
      match L.bind fun L : Array Stripe => L[k.toNat]? with
      | none => return 0
      | some W => W.getT x) := rfl
  rw [ev]
  simp only [val_bind, cost_bind, a1]
  generalize (first 0 (((F.way i).cuts.size : ℤ) - 1) fun k => (return decide (c ≤ (F.way i).cuts.getD k.toNat 0) : Steps Bool)) = f at b2 ⊢
  unfold gainC
  split
  · refine ⟨rfl, ?_⟩; rw [cost_pure]; omega
  · next X e =>
    obtain ⟨P, e1, e2⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨g1, g2⟩ := getT_spec vecGood.2 hn (hG P e1 _ X e2) hx.1 hx.2
    exact ⟨g1, by omega⟩

end RangeLIS.Curve.Ind.Tall
