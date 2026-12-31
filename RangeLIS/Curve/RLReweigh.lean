import RangeLIS.Curve.RLRefit

/-!
# R5, a new input family and the birth: `reweighGood`, `birthGood`

**Paper:** `lem:layer-solvers`.

"For an update of `u` intervals this costs `≲ 1 + u` over affected names."  The change of the weights of one name is a stripe for the screen of R3 (`plusRows`); the second leg does not change.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps
open RangeLIS.BelowHalf (Dual.sign Dual.Roots Dual.Is Dual.start Dual.liveGood)
open RangeLIS.BelowHalf.Meet (Shape Mat Rising Top)
open RangeLIS.BelowHalf.Store (Table Vec VecGood vecGood tableGood TableGood)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (Cheap)

theorem zeroScreen_good (S : Shape) : zeroScreen.Good S (fun _ _ => 0) 1 0 0 := by
  refine ⟨fun L _ _ => ⟨rfl, by simp only [zeroScreen, cost_mapL]; omega⟩, fun L _ _ => ⟨?_, ?_, by simp only [zeroScreen, cost_mapL]; omega⟩⟩
  · simp only [zeroScreen, val_mapL, List.forall₂_map_right_iff]
    exact List.forall₂_same.2 fun b _ c hc p j _ => by simpa using hc
  · simp only [zeroScreen, val_mapL, List.countP_map]
    exact (List.countP_eq_zero.2 fun b _ => by simp).le

/-- The number of unit intervals and of names in the list. -/
def unitCount (U : List (ℤ × List (Bool × ℤ × ℤ))) : ℕ := (U.map fun u => u.2.length + 1).sum

theorem nameLine_append (i x : ℤ) (V W : List Shift) : nameLine (V ++ W) i x = nameLine V i x + nameLine W i x := by
  simp only [nameLine, List.map_append, List.sum_append]

theorem nameLine_units (a i x : ℤ) (ws : List (Bool × ℤ × ℤ)) : nameLine (ws.map fun w => ((a, w.2.1, w.2.2, Dual.sign w.1) : Shift)) i x = if a = i then total ws x else 0 := by
  induction ws with
  | nil => simp [nameLine, total]
  | cons w ws ih =>
    rw [total_cons]
    simp only [nameLine, List.map_cons, List.sum_cons] at *
    rw [ih]
    by_cases e : a = i
    · simp only [e, true_and, if_true]
    · simp only [e, false_and, if_false, add_zero]

theorem unitShiftsT_spec : ∀ U : List (ℤ × List (Bool × ℤ × ℤ)),
    (∀ v ∈ (unitShiftsT U).val, ∃ u ∈ U, u.1 = v.1) ∧ (U.Pairwise (fun u v => u.1 ≠ v.1) → ∀ u ∈ U, ∀ x, nameLine (unitShiftsT U).val u.1 x = total u.2 x) ∧
      (∀ i x, (∀ u ∈ U, u.1 ≠ i) → nameLine (unitShiftsT U).val i x = 0) ∧ (unitShiftsT U).val.length ≤ unitCount U ∧ (unitShiftsT U).cost ≤ 3 * unitCount U + 1
  | [] => ⟨fun v hv => absurd hv List.not_mem_nil, fun _ u hu => absurd hu List.not_mem_nil, fun _ _ _ => rfl, Nat.zero_le _, by simp [unitShiftsT]⟩
  | w :: U => by
    obtain ⟨a1, a2, a3, a4, a5⟩ := unitShiftsT_spec U
    have ev : (unitShiftsT (w :: U)).val = (w.2.map fun z => ((w.1, z.2.1, z.2.2, Dual.sign z.1) : Shift)) ++ (unitShiftsT U).val := rfl
    have ec : unitCount (w :: U) = w.2.length + 1 + unitCount U := by simp only [unitCount, List.map_cons, List.sum_cons]
    refine ⟨fun v hv => ?_, fun hp u hu x => ?_, fun i x h => ?_, ?_, ?_⟩
    · rw [ev] at hv
      rcases List.mem_append.1 hv with hv | hv
      · obtain ⟨z, -, rfl⟩ := List.mem_map.1 hv; exact ⟨w, List.mem_cons_self, rfl⟩
      · obtain ⟨u, hu, e⟩ := a1 v hv; exact ⟨u, List.mem_cons_of_mem _ hu, e⟩
    · rw [ev, nameLine_append, nameLine_units]
      rw [List.pairwise_cons] at hp
      rcases List.mem_cons.1 hu with rfl | hu
      · rw [if_pos rfl, a3 _ x fun v hv e => hp.1 v hv e.symm, add_zero]
      · rw [if_neg (hp.1 u hu), a2 hp.2 u hu x, zero_add]
    · rw [ev, nameLine_append, nameLine_units, if_neg (h w List.mem_cons_self), a3 i x fun v hv => h v (List.mem_cons_of_mem _ hv), zero_add]
    · rw [ev, List.length_append, List.length_map]; omega
    · simp only [unitShiftsT, cost_bind, cost_tick, cost_mapL, cost_appendL, val_mapL, List.length_map]; omega

/-- The affected names. -/
theorem reweighNamesT_spec {P₁ P₃ : Price} (h₁ : VecGood Vec.Is P₁) (h₃ : NameGood P₃) {n κ : ℕ} {K : Birth} {O : Origin} {s : LayerSolver} {f f' A C : Mat} {rf ra rc : Entry} (hK : K.Good O n κ)
    (hs : s.Is K O f A C) (h1 : rf.Reads K.X.left f κ) (h2 : ra.Reads K.X.right A κ) (h4 : rc.Reads K.right C κ) (hC : Rising K.right C) :
    ∀ (U : List (ℤ × List (Bool × ℤ × ℤ))) (L : Table Dual.Roots) (F : ℤ → Option Dual.Roots), Table.Is K.X.i₀ K.X.i₁ L F →
      (∀ u ∈ U, (K.X.i₀ ≤ u.1 ∧ u.1 ≤ K.X.i₁) ∧ ∀ x, f' u.1 x = f u.1 x + total u.2 x) →
      (∃ F', Table.Is K.X.i₀ K.X.i₁ (reweighNamesT K s rf ra rc U L).val F' ∧ (∀ i, (∃ u ∈ U, u.1 = i) → ∃ R, F' i = some R ∧ NameIs K O f' A C i R) ∧ ∀ i, (∀ u ∈ U, u.1 ≠ i) → F' i = F i) ∧
        (reweighNamesT K s rf ra rc U L).cost ≤ (4 * P₁.unit n 0 + 4 + 3 * P₃.unit n (κ + (3 * P₁.unit n 0 + 2))) * unitCount U + 1
  | [], L, F, hL, _ => ⟨⟨F, hL, fun i ⟨u, hu, _⟩ => absurd hu List.not_mem_nil, fun _ _ => rfl⟩, by simp [reweighNamesT]⟩
  | u :: U, L, F, hL, hU => by
    obtain ⟨⟨i1, i2⟩, hf⟩ := hU u List.mem_cons_self
    have hX := hK.slab
    obtain ⟨z1, z2⟩ := zeroT_spec h₁ hX.sites.1 hX.sites.2.1
    set P := u.2.map fun x : Bool × ℤ × ℤ => ((x.2.1, x.2.2, Dual.sign x.1) : Piece) with eP
    obtain ⟨w1, w2⟩ := addAll_spec h₁ hX.sites.1 hX.sites.2.1 1 P _ _ z1
    set W := ((Stripe.zeroT K.X.x₀ K.X.x₁).val.addAllT 1 P)
    have lP : P.length = u.2.length := List.length_map ..
    have ew : (fun x => 0 + rSumOf 1 P x) = total u.2 := by funext x; rw [zero_add]; exact sumOf_total u.2 x
    rw [ew] at w1
    have q1 := plusRows_good h₁ (zeroScreen_good K.X.right) (fun p h => row_full.1 h) hX.sites.2.1 w1
    have v := vary_total K.X.x₀ K.X.x₁ u.2
    have ef : f' u.1 = fun x => f u.1 x + total u.2 x := funext hf
    obtain ⟨R', W', G', r1, r2, r3⟩ := h₃ n (κ + (3 * P₁.unit n 0 + 2)) (0 + u.2.length) (2 * u.2.length) 0 0 0 0 K O s f A C f' A C rf ra rc (zeroScreen.plusRows W.val) zeroScreen u.1 (hK.mono (by omega)) hs
      (h1.mono (by omega)) (h2.mono (by omega)) (h4.mono (by omega)) i1 i2 ((q1.mono (by omega) (by omega)).congr fun x p _ => by simp only [change, hf x]; ring)
      (by rw [ef]; exact weighted_path (.refl hs.legs) (f u.1) u.2) (((zeroScreen_good K.right).mono (by omega) le_rfl).congr fun p j _ => sub_self _) (.refl hC)
    obtain ⟨a1, a2⟩ := r3 L F hL
    obtain ⟨⟨F', b1, b2, b3⟩, b4⟩ := reweighNamesT_spec h₁ h₃ hK hs h1 h2 h4 hC U _ _ a1 fun w hw => hU w (List.mem_cons_of_mem _ hw)
    refine ⟨⟨F', b1, fun i ⟨w, hw, e⟩ => ?_, fun i h => ?_⟩, ?_⟩
    · by_cases c : ∃ w ∈ U, w.1 = i
      · exact b2 i c
      · have c' : ∀ w ∈ U, w.1 ≠ i := fun w hw e => c ⟨w, hw, e⟩
        rcases List.mem_cons.1 hw with rfl | hw
        · subst e
          exact ⟨R', (b3 _ c').trans (if_pos rfl), W', G', r1, r2⟩
        · exact absurd e (c' w hw)
    · rw [b3 i fun w hw => h w (List.mem_cons_of_mem _ hw)]
      exact if_neg fun e => h u List.mem_cons_self e.symm
    · have ec : (reweighNamesT K s rf ra rc (u :: U) L).cost = 1 + ((Stripe.zeroT K.X.x₀ K.X.x₁).cost + ((u.2.length + 1) + (W.cost + ((nameT K s rf ra rc (zeroScreen.plusRows W.val) zeroScreen L u.1).cost +
          (reweighNamesT K s rf ra rc U (nameT K s rf ra rc (zeroScreen.plusRows W.val) zeroScreen L u.1).val).cost)))) := rfl
      rw [ec]
      rw [lP] at w2
      have eU : unitCount (u :: U) = u.2.length + 1 + unitCount U := by simp only [unitCount, List.map_cons, List.sum_cons]
      rw [eU]
      set p₁ := P₁.unit n 0
      set p₃ := P₃.unit n (κ + (3 * p₁ + 2))
      have e1 : (4 * p₁ + 4 + 3 * p₃) * (u.2.length + 1 + unitCount U) = (4 * p₁ + 4 + 3 * p₃) * unitCount U + (2 * p₁ + 1) * u.2.length + 2 * (p₁ * u.2.length) + 3 * u.2.length + p₃ * (3 * u.2.length + 3) + 4 * p₁ + 4 := by ring
      have e2 : p₃ * (0 + u.2.length + 2 * u.2.length + 0 + 0 + 0 + 0 + 1) ≤ p₃ * (3 * u.2.length + 3) := Nat.mul_le_mul_left _ (by omega)
      omega

/-- **R5, a new input family.** -/
def reweighGood : {P // ReweighGood P} := by
  obtain ⟨P₁, h₁⟩ := vecGood
  obtain ⟨P₃, h₃⟩ := nameGood
  obtain ⟨P₄, h₄⟩ := jointGood
  obtain ⟨P, hP⟩ : Cheap fun n κ => 4 * P₁.unit n 0 + 4 + 3 * P₃.unit n (κ + (3 * P₁.unit n 0 + 2)) + 5 + P₄.unit n κ := by cheap
  refine ⟨P, fun n κ K O s f f' A C rf rf' ra rc U hK hs hf' h1 h1' h2 h4 hd hU hr => ?_⟩
  have hn := hP n κ
  beta_reduce at hn
  have hX := hK.slab
  obtain ⟨F₀, t0, live⟩ := hs.live
  have hC : Rising K.right C := by obtain ⟨R, W, G, -, -, k⟩ := live K.X.i₀ le_rfl hX.names.1; exact k.rising
  obtain ⟨⟨F', b1, b2, b3⟩, b4⟩ := reweighNamesT_spec h₁ h₃ hK hs h1 h2 h4 hC U s.L F₀ t0 hU
  obtain ⟨v1, v2, v3, v4, v5⟩ := unitShiftsT_spec U
  have j := (h₄ n κ K.X K.pick O.f O.A hX hK.pick hK.names hK.legs).2 s.J f A rf ra hs.joint hs.names hs.legs h1 h2 |>.2 f' A rf' ra (unitShiftsT U).val [] (fun v hv => by
      obtain ⟨u, hu, e⟩ := v1 v hv; rw [← e]; exact (hU u hu).1) (fun _ h => absurd h List.not_mem_nil) hf' hs.legs h1' h2
    (fun i x _ => by
      by_cases c : ∃ u ∈ U, u.1 = i
      · obtain ⟨u, hu, rfl⟩ := c; rw [v2 hd u hu x]; exact (hU u hu).2 x
      · have c' : ∀ w ∈ U, w.1 ≠ i := fun w hw e => c ⟨w, hw, e⟩
        rw [hr i c', v3 i x c', add_zero]) (fun x p _ => by simp only [nameLine, List.map_nil, List.sum_nil, add_zero])
  have ec : (reweighT K s rf rf' ra rc U).cost = (reweighNamesT K s rf ra rc U s.L).cost + ((unitShiftsT U).cost + ((jointSetT K.pick K.X rf' ra s.J (unitShiftsT U).val []).cost + 0)) := rfl
  show (reweighT K s rf rf' ra rc U).val.Is K O f' A C ∧ (reweighT K s rf rf' ra rc U).cost ≤ P.unit n κ * (unitCount U + 1)
  refine ⟨⟨hf', hs.legs, j.1, F', b1, fun i i1 i2 => ?_⟩, ?_⟩
  · by_cases c : ∃ u ∈ U, u.1 = i
    · obtain ⟨R, r1, W, G, r2, r3⟩ := b2 i c; exact ⟨R, W, G, r1, r2, r3⟩
    · have c' : ∀ w ∈ U, w.1 ≠ i := fun w hw e => c ⟨w, hw, e⟩
      obtain ⟨R, W, G, r1, r2, r3⟩ := live i i1 i2
      exact ⟨R, W, G, (b3 i c').trans r1, by rw [hr i c']; exact r2, r3⟩
  · rw [ec]
    have c1 := j.2
    have c2 : P₄.unit n κ * ((unitShiftsT U).val.length + ([] : List Shift).length + 1) ≤ P₄.unit n κ * (unitCount U + 1) := Nat.mul_le_mul_left _ (by simp only [List.length_nil]; omega)
    have c3 := Nat.mul_le_mul_right (unitCount U + 1) hn
    refine le_trans ?_ c3
    set p := 4 * P₁.unit n 0 + 4 + 3 * P₃.unit n (κ + (3 * P₁.unit n 0 + 2))
    have c4 : (p + 5 + P₄.unit n κ) * (unitCount U + 1) = p * unitCount U + p + 5 * unitCount U + 5 + P₄.unit n κ * (unitCount U + 1) := by ring
    rw [c4]; omega

/-! ### The birth -/

theorem birthGo_spec {P₁ P₂ : Price} (h₁ : TableGood Table.Is P₁) (h₂ : RangeLIS.BelowHalf.Dual.LiveGood P₂) {n κ : ℕ} {K : Birth} {O : Origin} (hK : K.Good O n κ) :
    ∀ (k : ℕ) (i : ℤ) (L : Table Dual.Roots) (F : ℤ → Option Dual.Roots), Table.Is K.X.i₀ K.X.i₁ L F → K.X.i₀ ≤ i → i + k = K.X.i₁ + 1 → (∀ j, K.X.i₀ ≤ j → j < i → ∃ R, F j = some R ∧ NameIs K O O.f O.A O.C j R) →
      (∃ F', Table.Is K.X.i₀ K.X.i₁ (birthT.go K k i L).val F' ∧ ∀ j, K.X.i₀ ≤ j → j ≤ K.X.i₁ → ∃ R, F' j = some R ∧ NameIs K O O.f O.A O.C j R) ∧ (birthT.go K k i L).cost ≤ (P₁.unit n 0 + P₂.unit n 0 + 1) * k + 1
  | 0, i, L, F, hL, _, hk, hF => ⟨⟨F, hL, fun j j1 j2 => hF j j1 (by omega)⟩, by simp [birthT.go]⟩
  | k + 1, i, L, F, hL, hi, hk, hF => by
    have i2 : i ≤ K.X.i₁ := by omega
    obtain ⟨b1, b2, b3, b4⟩ := hK.axes i
    have st := (h₂ n κ (K.base i) K.right O.C (O.b i) (O.G i) (O.g i) (O.u i) (hK.base i hi i2) (by rw [b1, b2]; exact hK.slab.pivots.2) (by rw [b3, b4]; exact hK.ends.2)).1
    have a := ((h₁ Dual.Roots n K.X.i₀ K.X.i₁ hK.slab.names.1 hK.slab.names.2).2 L F hL i hi i2).2 (Dual.start (K.base i)).val
    have b := birthGo_spec h₁ h₂ hK k (i + 1) _ _ a.1 (by omega) (by push_cast at hk; omega) fun j j1 j2 => by
      by_cases e : j = i
      · subst e; exact ⟨_, if_pos rfl, O.b j, O.G j, hK.first j hi i2, st.1⟩
      · obtain ⟨R, q⟩ := hF j j1 (by omega)
        exact ⟨R, (if_neg e).trans q.1, q.2⟩
    refine ⟨b.1, ?_⟩
    have := a.2; have := b.2; have := st.2
    have e : (P₁.unit n 0 + P₂.unit n 0 + 1) * (k + 1) = (P₁.unit n 0 + P₂.unit n 0 + 1) * k + (P₁.unit n 0 + P₂.unit n 0 + 1) := by ring
    simp only [birthT.go, cost_bind, cost_tick]; omega

/-- **The first version.** -/
def birthGood : {P // BirthGood P} := by
  obtain ⟨P₁, h₁⟩ := tableGood
  obtain ⟨P₂, h₂⟩ := Dual.liveGood
  obtain ⟨P, hP⟩ : Cheap fun n _ => 2 * P₁.unit n 0 + P₂.unit n 0 + 2 := by cheap
  refine ⟨P, fun n κ K O hK => ?_⟩
  have hn := hP n 0
  beta_reduce at hn
  have t0 := (h₁ Dual.Roots n K.X.i₀ K.X.i₁ hK.slab.names.1 hK.slab.names.2).1
  obtain ⟨⟨F, f1, f2⟩, f3⟩ := birthGo_spec h₁ h₂ hK K.names K.X.i₀ _ _ t0.1 le_rfl (by have := hK.slab.names; unfold Birth.names; omega) fun j j1 j2 => by omega
  have ec : (birthT K).cost = (Table.start (α := Dual.Roots) K.X.i₀ K.X.i₁).cost + ((birthT.go K K.names K.X.i₀ (Table.start K.X.i₀ K.X.i₁).val).cost + 0) := rfl
  refine ⟨⟨hK.names, hK.legs, fun _ _ _ _ _ _ => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩, F, f1, fun i i1 i2 => by obtain ⟨R, r1, W, G, r2, r3⟩ := f2 i i1 i2; exact ⟨R, W, G, r1, r2, r3⟩⟩, ?_⟩
  rw [ec]
  have := t0.2
  have c3 := Nat.mul_le_mul_right (K.names + 1) hn
  refine le_trans ?_ c3
  have c4 : (2 * P₁.unit n 0 + P₂.unit n 0 + 2) * (K.names + 1) = (P₁.unit n 0 + P₂.unit n 0 + 1) * K.names + (P₁.unit n 0 + 1) * K.names + 2 * P₁.unit n 0 + P₂.unit n 0 + 2 := by ring
  rw [c4]; omega

end RangeLIS.Curve
