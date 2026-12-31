import RangeLIS.Curve.RLName
import RangeLIS.Curve.RIndexGood

/-!
# R5, a leg adoption: `refitGood`

**Paper:** `lem:layer-solvers`.

"Install R1 separately on these two differences for `≲ 1 + r c`. For each name keep the weights frozen while first calculating the change in `W_i` … R2 then repairs the shared first solver to `A'` for `≲ 1 + r c`."

* `Upto`: the version is right for a part of the names; `namesT_spec`: all names in a row, for any price of one name.
* `leg_screen`: R1 for the change of one leg gives the screen of R3 and R4.
* **`refitGood`**.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps
open RangeLIS.BelowHalf (Dual.Roots Dual.Is)
open RangeLIS.BelowHalf.Meet (Shape Mat Rising Top)
open RangeLIS.BelowHalf.Store (Table)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (Cheap)

/-- The live maximum `R` of the name `i` is right for `f`, `A`, `C`. -/
def NameIs (K : Birth) (O : Origin) (f A C : Mat) (i : ℤ) (R : Dual.Roots) : Prop :=
  ∃ W G, Top K.X.right (f i) A W ∧ Dual.Is (K.base i) K.right (O.b i) (O.G i) (O.g i) (O.u i) R C W G

/-- All names, each at the price `c`. -/
theorem namesT_spec {K : Birth} {s : LayerSolver} {rf ra rc : Entry} {Q₁ Q₂ : Screen} {Φ : ℤ → Dual.Roots → Prop} {c : ℕ}
    (h : ∀ i, K.X.i₀ ≤ i → i ≤ K.X.i₁ → ∃ R', Φ i R' ∧ ∀ L F, Table.Is K.X.i₀ K.X.i₁ L F → Table.Is K.X.i₀ K.X.i₁ (nameT K s rf ra rc Q₁ Q₂ L i).val (fun j => if j = i then some R' else F j) ∧
      (nameT K s rf ra rc Q₁ Q₂ L i).cost ≤ c) :
    ∀ (k : ℕ) (i : ℤ) (L : Table Dual.Roots) (F : ℤ → Option Dual.Roots), Table.Is K.X.i₀ K.X.i₁ L F → K.X.i₀ ≤ i → i + k = K.X.i₁ + 1 → (∀ j, K.X.i₀ ≤ j → j < i → ∃ R, F j = some R ∧ Φ j R) →
      (∃ F', Table.Is K.X.i₀ K.X.i₁ (namesT K s rf ra rc Q₁ Q₂ k i L).val F' ∧ ∀ j, K.X.i₀ ≤ j → j ≤ K.X.i₁ → ∃ R, F' j = some R ∧ Φ j R) ∧ (namesT K s rf ra rc Q₁ Q₂ k i L).cost ≤ (c + 1) * k + 1
  | 0, i, L, F, hL, _, hk, hF => ⟨⟨F, hL, fun j j1 j2 => hF j j1 (by omega)⟩, by simp [namesT]⟩
  | k + 1, i, L, F, hL, hi, hk, hF => by
    obtain ⟨R', r1, r2⟩ := h i hi (by omega)
    have a := r2 L F hL
    have b := namesT_spec h k (i + 1) _ _ a.1 (by omega) (by push_cast at hk; omega) fun j j1 j2 => by
      by_cases e : j = i
      · subst e; exact ⟨R', if_pos rfl, r1⟩
      · obtain ⟨R, q⟩ := hF j j1 (by omega)
        exact ⟨R, (if_neg e).trans q.1, q.2⟩
    refine ⟨b.1, ?_⟩
    have := a.2; have := b.2
    have e : (c + 1) * (k + 1) = (c + 1) * k + (c + 1) := by ring
    simp only [namesT, cost_bind, cost_tick]; omega

/-- **R1 for one leg.**  `rs` are the changes as rectangles, `c` the number of events. -/
theorem leg_screen {P₁ P₂ : Price} (h₁ : RectGood P₁) (h₂ : ComparisonGood P₂) {n c u : ℕ} {r₀ r₁ c₀ c₁ : ℤ} (hr : r₀ ≤ r₁) (hn : r₁ - r₀ ≤ n) (hc : c₀ ≤ c₁) (hn' : c₁ - c₀ ≤ n) {rs : List Rect} {M M' : Mat}
    (hs : ∀ x ∈ rs, x.1.r₁ ≤ x.1.r₂ ∧ x.1.c₁ ≤ x.1.c₂) (e : ∀ p j, (full r₀ r₁ c₀ c₁).Feas p j → M' p j - M p j = rectSum rs p j) (h : Path (full r₀ r₁ c₀ c₁) c M M') (h1 : 1 ≤ c) (hu : rs.length ≤ u) :
    let A := rectsT r₀ r₁ c₀ c₁ rs
    A.cost ≤ P₁.unit (n + u) 0 * (rs.length + 1) ∧ Exact A.val.testT (full r₀ r₁ c₀ c₁) (fun p j => M' p j - M p j) (P₁.unit (n + u) 0) ∧
      (sumScreen [A.val.testT]).Good (full r₀ r₁ c₀ c₁) (fun p j => M' p j - M p j) (P₂.unit (n + u) 0) (2 * c) (P₂.unit (n + u) 0 * c) := by
  obtain ⟨a1, -, a3⟩ := h₁ n r₀ r₁ c₀ c₁ rs hr hn hc hn' hs
  have b := h₂ n u r₀ r₁ c₀ c₁ [(rs, c)] hr hn hc hn' fun C hC => by
    obtain rfl := List.mem_singleton.1 hC
    exact ⟨hu, hs, h.masks.congr fun p j f => (e p j f).symm, h1⟩
  have g := unit_grow P₁ (show n + rs.length ≤ n + u by omega)
  refine ⟨a1.trans (Nat.mul_le_mul_right _ g), fun b hb => ⟨fun v => ((a3 b hb).1 v).trans ⟨fun k p j f => (e p j (hb.2 p j f)).trans (k p j f), fun k p j f => (e p j (hb.2 p j f)).symm.trans (k p j f)⟩, (a3 b hb).2.trans g⟩, ?_⟩
  simp only [countSum, matSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at b
  exact b.congr fun p j f => (e p j f).trans (by simp only [matSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero])

theorem Cold.Reads.mono' {C : RangeLIS.BelowHalf.Store.Cold} {κ κ' : ℕ} {lo hi : ℤ} {f : ℤ → ℤ} (h : C.Reads κ lo hi f) (hk : κ ≤ κ') : C.Reads κ' lo hi f :=
  ⟨h.val, fun i a b => (h.cost i a b).trans hk, fun l r a b c => (h.least_cost l r a b c).trans hk⟩

theorem Birth.Good.mono {K : Birth} {O : Origin} {n κ κ' : ℕ} (h : K.Good O n κ) (hk : κ ≤ κ') : K.Good O n κ' :=
  { h with
    pick := h.pick.mono hk
    base := fun i a b => { h.base i a b with
      adm := fun z k => ⟨((h.base i a b).adm z k).1, ((h.base i a b).adm z k).2.trans hk⟩
      coldB := Cold.Reads.mono' (h.base i a b).coldB hk
      coldG := Cold.Reads.mono' (h.base i a b).coldG hk
      coldU := Cold.Reads.mono' (h.base i a b).coldU hk
      coldZ := ⟨Cold.Reads.mono' (h.base i a b).coldZ.1 hk, (h.base i a b).coldZ.2⟩ } }

theorem price_grow (P : Price) {n n' κ κ' : ℕ} (h : n ≤ n') (h' : κ ≤ κ') : P.unit n κ ≤ P.unit n' κ' := by
  unfold Price.unit
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (DynLIS.CubeBlock.K3.lg_mono h) _)) (by omega)

/-- **R5, a leg adoption.** -/
def refitGood : {P // RefitGood P} := by
  obtain ⟨P₁, h₁⟩ := rectGood
  obtain ⟨P₂, h₂⟩ := comparisonGood
  obtain ⟨P₃, h₃⟩ := nameGood
  obtain ⟨P₄, h₄⟩ := jointGood
  obtain ⟨P, hP⟩ : Cheap fun n κ => 2 * P₁.unit n 0 + 6 + (P₃.unit n (κ + P₂.unit n 0) * (7 + 2 * P₂.unit n 0) + 2) + P₄.unit n κ := by cheap
  refine ⟨P, fun n κ c w K O s f A C A' C' rf ra ra' rc VA VC hK hs h1 h2 h3 h4 hv hv' hA hC pA pC hc hw => ?_⟩
  set N := n + w * (K.marks * c) with hN
  have hn := hP N κ
  beta_reduce at hn
  have hX := hK.slab
  set RA : List Rect := VA.map fun v => (⟨v.2.1, v.2.2.1, v.1, v.1⟩, v.2.2.2) with eA
  set RC : List Rect := VC.map fun v => (⟨v.1, v.1, v.2.1, v.2.2.1⟩, v.2.2.2) with eC
  have lA : RA.length = VA.length := List.length_map ..
  have lC : RC.length = VC.length := List.length_map ..
  have sA : ∀ x p, K.X.right.Feas x p → A' x p - A x p = rectSum RA x p := fun x p k => by
    rw [hA x p k, add_sub_cancel_left]
    simp only [nameLine, rectSum, eA, List.map_map]
    congr 1
    refine List.map_congr_left fun v _ => ?_
    simp only [Function.comp]
    exact if_congr (by omega) rfl rfl
  have sC : ∀ p j, K.right.Feas p j → C' p j - C p j = rectSum RC p j := fun p j k => by
    rw [hC p j k, add_sub_cancel_left]
    simp only [nameLine, rectSum, eC, List.map_map]
    congr 1
    refine List.map_congr_left fun v _ => ?_
    simp only [Function.comp]
    exact if_congr (by omega) rfl rfl
  have a := leg_screen (u := w * (K.marks * c)) h₁ h₂ hX.sites.1 hX.sites.2.1 hX.pivots.1 hX.pivots.2 (rs := RA) (fun x hx => by
    obtain ⟨v, hv1, rfl⟩ := List.mem_map.1 hx
    exact ⟨hv v (List.mem_append_left _ hv1), le_rfl⟩) sA pA hc (by omega)
  have b := leg_screen (u := w * (K.marks * c)) h₁ h₂ hX.pivots.1 hX.pivots.2 hK.ends.1 hK.ends.2 (rs := RC) (fun x hx => by
    obtain ⟨v, hv1, rfl⟩ := List.mem_map.1 hx
    exact ⟨le_rfl, hv v (List.mem_append_right _ hv1)⟩) sC pC hc (by omega)
  rw [← hN] at a b
  set IA := rectsT K.X.x₀ K.X.x₁ K.X.p₀ K.X.p₁ RA
  set IC := rectsT K.X.p₀ K.X.p₁ K.z₀ K.z₁ RC
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  set S₂ := P₂.unit N 0
  set T := 2 * (c + 2 * c + S₂ * c) + 1 with hT
  have one : ∀ i, K.X.i₀ ≤ i → i ≤ K.X.i₁ → ∃ R', NameIs K O f A' C' i R' ∧ ∀ L F, Table.Is K.X.i₀ K.X.i₁ L F →
      Table.Is K.X.i₀ K.X.i₁ (nameT K s rf ra rc (sumScreen [IA.val.testT]) (sumScreen [IC.val.testT]) L i).val (fun j => if j = i then some R' else F j) ∧
        (nameT K s rf ra rc (sumScreen [IA.val.testT]) (sumScreen [IC.val.testT]) L i).cost ≤ P₃.unit N (κ + S₂) * T := fun i i1 i2 => by
    obtain ⟨R', W', G', r1, r2, r3⟩ := h₃ n (κ + S₂) c (2 * c) (S₂ * c) c (2 * c) (S₂ * c) K O s f A C f A' C' rf ra rc (sumScreen [IA.val.testT]) (sumScreen [IC.val.testT]) i (hK.mono (by omega)) hs
      (h1.mono (by omega)) (h2.mono (by omega)) (h4.mono (by omega)) i1 i2 ((a3.mono (by omega) le_rfl).congr fun x p _ => by simp only [change]; ring) (pA.weigh (f i)) (b3.mono (by omega) le_rfl) pC
    refine ⟨R', ⟨W', G', r1, r2⟩, fun L F hL => ⟨(r3 L F hL).1, (r3 L F hL).2.trans (Nat.mul_le_mul (price_grow P₃ (by omega) le_rfl) (by omega))⟩⟩
  obtain ⟨F₀, t0, -⟩ := hs.live
  have ns := namesT_spec one K.names K.X.i₀ s.L F₀ t0 le_rfl (by have := hX.names; unfold Birth.names; omega) fun j j1 j2 => by omega
  have j := (h₄ n κ K.X K.pick O.f O.A hX hK.pick hK.names hK.legs).2 s.J f A rf ra hs.joint hs.names hs.legs h1 h2 |>.2 f A' rf ra' [] VA (fun _ h => absurd h List.not_mem_nil) hv' hs.names pA.rising.2 h1 h3
    (fun i x _ => by simp only [nameLine, List.map_nil, List.sum_nil, add_zero]) hA
  have ev : (refitT K s rf ra ra' rc VA VC).val = (⟨(jointSetT K.pick K.X rf ra' s.J [] VA).val, (namesT K s rf ra rc (sumScreen [IA.val.testT]) (sumScreen [IC.val.testT]) K.names K.X.i₀ s.L).val⟩, IA.val, IC.val) := rfl
  have ec : (refitT K s rf ra ra' rc VA VC).cost = (VA.length + 1) + (IA.cost + ((VC.length + 1) + (IC.cost + ((namesT K s rf ra rc (sumScreen [IA.val.testT]) (sumScreen [IC.val.testT]) K.names K.X.i₀ s.L).cost +
      ((jointSetT K.pick K.X rf ra' s.J [] VA).cost + 0))))) := rfl
  have g1 : P₁.unit N 0 ≤ P.unit N κ := by omega
  show (refitT K s rf ra ra' rc VA VC).val.1.Is K O f A' C' ∧ Exact (refitT K s rf ra ra' rc VA VC).val.2.1.testT _ _ _ ∧ Exact (refitT K s rf ra ra' rc VA VC).val.2.2.testT _ _ _ ∧ (refitT K s rf ra ra' rc VA VC).cost ≤ _
  rw [ev, ec]
  refine ⟨⟨hs.names, pA.rising.2, j.1, ?_⟩, fun b hb => ⟨(a2 b hb).1, (a2 b hb).2.trans g1⟩, fun b hb => ⟨(b2 b hb).1, (b2 b hb).2.trans g1⟩, ?_⟩
  · obtain ⟨F, f1, f2⟩ := ns.1
    exact ⟨F, f1, fun i i1 i2 => by obtain ⟨R, r1, W, G, r2, r3⟩ := f2 i i1 i2; exact ⟨R, W, G, r1, r2, r3⟩⟩
  · set H := (w + 1) * ((1 + K.names + K.marks) * c) with hH
    have v1 : VA.length + VC.length + 1 ≤ H := by
      have : (w + 1) * ((1 + K.names + K.marks) * c) = w * (K.marks * c) + w * ((1 + K.names) * c) + (K.names + K.marks) * c + c := by ring
      omega
    have v2 : K.names * c ≤ H := by
      have : (w + 1) * ((1 + K.names + K.marks) * c) = K.names * c + (w * ((1 + K.names + K.marks) * c) + (1 + K.marks) * c) := by ring
      omega
    have v3 : K.names ≤ H := (Nat.le_mul_of_pos_right _ (by omega)).trans v2
    have c1 : P₁.unit N 0 * (RA.length + 1) + P₁.unit N 0 * (RC.length + 1) ≤ 2 * P₁.unit N 0 * H := by
      have : P₁.unit N 0 * (RA.length + 1) + P₁.unit N 0 * (RC.length + 1) = P₁.unit N 0 * (RA.length + RC.length + 2) := by ring
      rw [this, show 2 * P₁.unit N 0 * H = P₁.unit N 0 * (2 * H) by ring]
      exact Nat.mul_le_mul_left _ (by omega)
    have c2 : (P₃.unit N (κ + S₂) * T + 1) * K.names ≤ (P₃.unit N (κ + S₂) * (7 + 2 * S₂) + 1) * H := by
      have t : T ≤ (7 + 2 * S₂) * c := by
        have : (7 + 2 * S₂) * c = 7 * c + 2 * (S₂ * c) := by ring
        omega
      calc (P₃.unit N (κ + S₂) * T + 1) * K.names = P₃.unit N (κ + S₂) * T * K.names + K.names := by ring
        _ ≤ P₃.unit N (κ + S₂) * ((7 + 2 * S₂) * c) * K.names + K.names := by gcongr
        _ = P₃.unit N (κ + S₂) * (7 + 2 * S₂) * (K.names * c) + K.names := by ring
        _ ≤ P₃.unit N (κ + S₂) * (7 + 2 * S₂) * H + H := by gcongr
        _ = _ := by ring
    have c3 : P₄.unit n κ * (([] : List Shift).length + VA.length + 1) ≤ P₄.unit N κ * H := Nat.mul_le_mul (price_grow P₄ (by omega) le_rfl) (by simp only [List.length_nil]; omega)
    have c4 := j.2
    have c5 := ns.2
    have c6 := Nat.mul_le_mul_right H hn
    have c7 : (2 * P₁.unit N 0 + 6 + (P₃.unit N (κ + S₂) * (7 + 2 * S₂) + 2) + P₄.unit N κ) * H = 2 * P₁.unit N 0 * H + 7 * H + (P₃.unit N (κ + S₂) * (7 + 2 * S₂) + 1) * H + P₄.unit N κ * H := by ring
    have c8 : P.unit N κ * (w + 1) * ((1 + K.names + K.marks) * c) = P.unit N κ * H := by rw [hH]; ring
    rw [c8]
    refine le_trans ?_ c6
    rw [c7]
    omega

end RangeLIS.Curve
