import RangeLIS.Curve.KAdoptTurn
import RangeLIS.Curve.KBirthProf

/-!
# D4, one adoption: the new direct profiles

**Paper:** `lem:high-step`.

| text | here |
|---|---|
| "The previous direct cut profiles", with the changes since the birth for each cut | `ProfOk`: one name at one date (as in `Flank.Own.prof`) |
| "Install the resulting signed interval changes … by persistent range additions" | `addsT_spec`: one name; `movesT_spec`: all names |
| "No evaluation follows a chain back" | `gain_spec`, `score_spec`: one table, one search among the cuts, one stripe |
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Tall

open Steps
open RangeLIS.BelowHalf.Store (Table tableGood vecGood)
open RangeLIS.Curve.Net (Role)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (first)

variable {A : Maker} {F : Flank A} {W : Truth}

/-- The profiles of the name `i` at the date `t`: for each cut of its way the change since the birth. -/
def ProfOk (F : Flank A) (W : Truth) (t : ℕ) (i : ℤ) (o : Option (Array Stripe)) : Prop := ∃ P : Array Stripe, o = some P ∧ P.size = (F.way i).cuts.size ∧
  ∀ (k : ℕ) (X : Stripe) (c : ℤ), P[k]? = some X → (F.way i).cuts[k]? = some c → ∃ w, X.IsFor F.J.d F.J.e w ∧ ∀ x, (F.at_ i).2 ≤ x → x ≤ F.J.e → w x = F.kept W t c i x - F.kept W F.J.D₀ c i x

/-! ### Installing the changes -/

theorem addsT_spec {d e : ℤ} {n : ℕ} (hlo : d ≤ e) (hn : e - d ≤ n) {P : Array Stripe} (hP : ∀ (k : ℕ) (X : Stripe), P[k]? = some X → ∃ w, X.IsFor d e w) : ∀ (V : List (List Piece)) (k : ℕ), k + V.length ≤ P.size → let r := addsT P k V
    r.val.length = V.length ∧ (∀ (j : ℕ) (X : Stripe) (w : ℤ → ℤ), j < V.length → P[k + j]? = some X → X.IsFor d e w → ∃ Y, r.val[j]? = some Y ∧ Y.IsFor d e fun x => w x + rSumOf 1 (V.getD j []) x) ∧
      r.cost ≤ (V.map fun L => (2 * vecGood.1.unit n 0 + 1) * L.length + 2).sum + 1
  | [], k, _ => ⟨rfl, fun j X w hj => absurd hj (Nat.not_lt_zero _), le_rfl⟩
  | L :: V, k, hk => by
    rw [List.length_cons] at hk
    have hk' : k < P.size := by omega
    have e0 : P[k]? = some P[k] := Array.getElem?_eq_getElem hk'
    obtain ⟨w₀, h₀⟩ := hP k _ e0
    obtain ⟨a1, a2, a3⟩ := addsT_spec hlo hn hP V (k + 1) (by omega)
    have ev : (addsT P k (L :: V)).val = (P[k].addAllT 1 L).val :: (addsT P (k + 1) V).val := by simp only [addsT, val_bind, e0]; rfl
    have ec : (addsT P k (L :: V)).cost = 1 + ((P[k].addAllT 1 L).cost + (addsT P (k + 1) V).cost) := by simp only [addsT, cost_bind, cost_tick, e0, cost_pure, Nat.add_zero]
    refine ⟨by rw [ev, List.length_cons, a1, List.length_cons], fun j X w hj hX hw => ?_, ?_⟩
    · rw [ev]
      cases j with
      | zero =>
        rw [Nat.add_zero, e0, Option.some_inj] at hX; subst hX
        exact ⟨_, rfl, (addAll_spec vecGood.2 hlo hn 1 L _ w hw).1⟩
      | succ j => exact a2 j X w (by rw [List.length_cons] at hj; omega) (by rw [← hX]; congr 1; omega) hw
    · have := (addAll_spec vecGood.2 hlo hn 1 L _ w₀ h₀).2
      rw [ec, List.map_cons, List.sum_cons]; omega

/-- **One name**: the changes from `π` to `t` on top of the profiles at `π`. -/
theorem ProfOk.add {π t : ℕ} {i : ℤ} {P : Array Stripe} {V : List (List Piece)} {n : ℕ} (h : ProfOk F W π i (some P)) (hlo : F.J.d ≤ F.J.e) (hn : F.J.e - F.J.d ≤ n) (hV : V.length = (F.way i).cuts.size)
    (hr : ∀ (k : ℕ) (c : ℤ), (F.way i).cuts[k]? = some c → Runs (fun x => F.kept W t c i x - F.kept W π c i x) (F.at_ i).2 F.J.e (V.getD k [])) : ProfOk F W t i (some (addsT P 0 V).val.toArray) ∧
      (addsT P 0 V).cost ≤ (V.map fun L => (2 * vecGood.1.unit n 0 + 1) * L.length + 2).sum + 1 := by
  obtain ⟨P', e, s, h⟩ := h
  obtain rfl : P = P' := Option.some_inj.1 e
  obtain ⟨a1, a2, a3⟩ := addsT_spec hlo hn (fun k X hX => by
    have hk : k < (F.way i).cuts.size := by rw [← s]; exact (Array.getElem?_eq_some_iff.1 hX).1
    obtain ⟨w, hw, -⟩ := h k X _ hX (Array.getElem?_eq_getElem hk)
    exact ⟨w, hw⟩) V 0 (by omega)
  refine ⟨⟨_, rfl, by rw [List.size_toArray, a1, hV], fun k Y c hY hc => ?_⟩, a3⟩
  have hk : k < (F.way i).cuts.size := (Array.getElem?_eq_some_iff.1 hc).1
  have e0 : P[k]? = some P[k] := Array.getElem?_eq_getElem (by omega)
  obtain ⟨w, hw, hw'⟩ := h k _ c e0 hc
  obtain ⟨Y', b1, b2⟩ := a2 k _ w (by omega) (by rw [Nat.zero_add]; exact e0) hw
  rw [List.getElem?_toArray, b1, Option.some_inj] at hY
  subst hY
  refine ⟨_, b2, fun x h1 h2 => ?_⟩
  show w x + rSumOf 1 (V.getD k []) x = _
  rw [hw' x h1 h2, (sumOf_splits 1 (hr k c hc).1).1 x h1 h2]; ring

/-- The steps of one name in `movesT`. -/
def moveC (F : Flank A) (n b π t : ℕ) (i : ℤ) : ℕ := let V := (F.passT b π t i).val
  (F.passT b π t i).cost + (V.map fun L => (2 * vecGood.1.unit n 0 + 1) * L.length + 2).sum + V.length + 2 * tableGood.1.unit n 0 + 3

/-- **All names, one after the other.** -/
theorem movesT_spec {n b π t : ℕ} (hlo : F.J.d ≤ F.J.e) (hn : F.J.e - F.J.d ≤ n) (h₀ : F.n₀ ≤ F.n₁) (h₁ : F.n₁ - F.n₀ ≤ n) : ∀ (I : List ℤ) (T : Table (Array Stripe)) (G : ℤ → Option (Array Stripe)), I.Nodup → Table.Is F.n₀ F.n₁ T G →
    (∀ i ∈ I, (F.n₀ ≤ i ∧ i ≤ F.n₁) ∧ ProfOk F W π i (G i) ∧ (F.passT b π t i).val.length = (F.way i).cuts.size ∧
      ∀ (k : ℕ) (c : ℤ), (F.way i).cuts[k]? = some c → Runs (fun x => F.kept W t c i x - F.kept W π c i x) (F.at_ i).2 F.J.e ((F.passT b π t i).val.getD k [])) → let r := F.movesT b π t I T
    ∃ G', Table.Is F.n₀ F.n₁ r.val.1 G' ∧ (∀ i ∈ I, ProfOk F W t i (G' i)) ∧ (∀ i, i ∉ I → G' i = G i) ∧ r.val.2 = I.map (fun i => (i, (F.passT b π t i).val)) ∧ r.cost ≤ (I.map (moveC F n b π t)).sum + 1
  | [], T, G, _, hT, _ => ⟨G, hT, fun i h => absurd h List.not_mem_nil, fun _ _ => rfl, rfl, le_rfl⟩
  | i :: I, T, G, nd, hT, h => by
    rw [List.nodup_cons] at nd
    obtain ⟨⟨i1, i2⟩, p, l, r⟩ := h i List.mem_cons_self
    obtain ⟨⟨g1, g2⟩, g3⟩ := (tableGood.2 (Array Stripe) n F.n₀ F.n₁ h₀ h₁).2 T G hT i i1 i2
    have p' := p
    obtain ⟨P, e, -⟩ := p'
    rw [e] at p g1
    obtain ⟨q1, q2⟩ := p.add hlo hn l r
    obtain ⟨g4, g5⟩ := g3 (addsT P 0 (F.passT b π t i).val).val.toArray
    obtain ⟨G', a1, a2, a3, a4, a5⟩ := movesT_spec hlo hn h₀ h₁ I _ _ nd.2 g4 fun j hj => by
      obtain ⟨b1, b2, b3⟩ := h j (List.mem_cons_of_mem _ hj)
      have ne : j ≠ i := fun z => nd.1 (z ▸ hj)
      exact ⟨b1, by rw [if_neg ne]; exact b2, b3⟩
    set T' := (T.put i (addsT P 0 (F.passT b π t i).val).val.toArray).val with hT'
    have ev : (F.movesT b π t (i :: I) T).val = ((F.movesT b π t I T').val.1, (i, (F.passT b π t i).val) :: (F.movesT b π t I T').val.2) := by
      simp only [Flank.movesT, val_bind, val_pure, g1, val_toArrayL, Option.getD_some]; rfl
    have la : (addsT P 0 (F.passT b π t i).val).val.length = (F.passT b π t i).val.length := by
      obtain ⟨P', e', s, -⟩ := q1
      have := congrArg Array.size (Option.some_inj.1 e')
      rw [List.size_toArray] at this
      omega
    have ec : (F.movesT b π t (i :: I) T).cost = 1 + ((F.passT b π t i).cost + ((T.get i).cost + ((addsT P 0 (F.passT b π t i).val).cost + (((F.passT b π t i).val.length + 1) +
        ((T.put i (addsT P 0 (F.passT b π t i).val).val.toArray).cost + (F.movesT b π t I T').cost))))) := by
      simp only [Flank.movesT, cost_bind, cost_tick, cost_pure, g1, val_toArrayL, cost_toArrayL, Option.getD_some, la, Nat.add_zero]; rfl
    refine ⟨G', by rw [ev]; exact a1, fun j hj => ?_, fun j hj => ?_, by rw [ev, List.map_cons, a4], ?_⟩
    · rcases List.mem_cons.1 hj with rfl | hj
      · rw [a3 j nd.1, if_pos rfl]; exact q1
      · exact a2 j hj
    · rw [List.mem_cons, not_or] at hj
      rw [a3 j hj.2, if_neg hj.1]
    · rw [ec, List.map_cons, List.sum_cons]
      have mc : moveC F n b π t i = (F.passT b π t i).cost + ((F.passT b π t i).val.map fun L => (2 * vecGood.1.unit n 0 + 1) * L.length + 2).sum + (F.passT b π t i).val.length + 2 * tableGood.1.unit n 0 + 3 := rfl
      omega

/-! ### Reading a version -/

/-- **The change since the birth, at a cut.** -/
theorem gain_spec {v : Ver} {n t : ℕ} {G : ℤ → Option (Array Stripe)} {i : ℤ} (hn : F.J.e - F.J.d ≤ n) (h₁ : F.n₁ - F.n₀ ≤ n) (hT : Table.Is F.n₀ F.n₁ v.prof G) (hi : F.n₀ ≤ i ∧ i ≤ F.n₁) (hG : ProfOk F W t i (G i)) (hs : (F.way i).cuts.size ≤ n)
    (up : ∀ k k', k ≤ k' → k' < (F.way i).cuts.size → (F.way i).cuts.getD k 0 ≤ (F.way i).cuts.getD k' 0) {c : ℤ} (hc : c ∈ (F.way i).cuts.toList) {x : ℤ} (hd : F.J.d ≤ (F.at_ i).2) (hx : (F.at_ i).2 ≤ x ∧ x ≤ F.J.e) :
    (F.gainT v c i x).val = F.kept W t c i x - F.kept W F.J.D₀ c i x ∧ (F.gainT v c i x).cost ≤ gainC n := by
  obtain ⟨⟨a1, a2⟩, -⟩ := (tableGood.2 (Array Stripe) n F.n₀ F.n₁ (hi.1.trans hi.2) h₁).2 _ G hT i hi.1 hi.2
  obtain ⟨P, e, s, hP⟩ := hG
  set C := (F.way i).cuts with hC
  obtain ⟨j, hj, hjc⟩ := List.getElem_of_mem hc
  rw [Array.length_toList] at hj
  have jc : C.getD j 0 = c := by rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj, ← hjc]; rfl
  obtain ⟨⟨f1, f2, f3⟩, f4⟩ := DynLIS.CubeBlock.K5.first_does (p := fun k : ℤ => (return decide (c ≤ C.getD k.toNat 0) : Steps Bool)) (lo := 0) (hi := (C.size : ℤ) - 1) (N := n) (κ := 0) (G := fun k => c ≤ C.getD k.toNat 0) (by omega) (by omega)
    (fun k _ _ => ⟨by simp only [val_pure, decide_eq_true_eq], le_rfl⟩) fun k k' h1 h2 h3 h4 => h4.trans (up _ _ (by omega) (by omega))
  set f := (first 0 ((C.size : ℤ) - 1) fun k => (return decide (c ≤ C.getD k.toNat 0) : Steps Bool)) with hf
  have ge := (f3 j (by omega) (by omega)).2 (by rw [Int.toNat_natCast, jc])
  have lt : f.val.toNat < C.size := by omega
  have eq : C.getD f.val.toNat 0 = c := le_antisymm (by rw [← jc]; exact up _ _ (by omega) hj) ((f3 f.val f1 (by omega)).1 le_rfl)
  have ec : C[f.val.toNat]? = some c := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem lt] at eq
    rw [Array.getElem?_eq_getElem lt]; exact congrArg some eq
  have eP : P[f.val.toNat]? = some (P[f.val.toNat]'(by omega)) := Array.getElem?_eq_getElem _
  obtain ⟨w, hw, hw'⟩ := hP _ _ c eP ec
  obtain ⟨t1, t2⟩ := getT_spec vecGood.2 hn hw (hd.trans hx.1) hx.2
  have ev : (F.gainT v c i x) = (do
      let L ← v.prof.get i
      let k ← f
      match L.bind fun L : Array Stripe => L[k.toNat]? with
      | none => return 0
      | some W => W.getT x) := rfl
  rw [ev]
  simp only [val_bind, cost_bind, a1, e, Option.bind_some, eP]
  exact ⟨t1.trans (hw' x hx.1 hx.2), by unfold gainC; omega⟩

/-- **The score at an adoption date**: the static read and the change. -/
theorem score_spec {n m t κ : ℕ} {tms : ℕ → ℕ} {ver : ℕ → Ver} {G : ℤ → Option (Array Stripe)} {i c x : ℤ} (hL : F.log.Is n tms ver) (hm : m ≤ F.log.size) (hb : (F.bornT c i x).val = F.kept W F.J.D₀ c i x ∧ (F.bornT c i x).cost ≤ κ)
    (hg : (F.gainT (ver m) c i x).val = F.kept W t c i x - F.kept W F.J.D₀ c i x ∧ (F.gainT (ver m) c i x).cost ≤ gainC n) :
    (F.scoreT (tms m) c i x).val = F.kept W t c i x ∧ (F.scoreT (tms m) c i x).cost ≤ κ + 2 * Little.Log.price.1.unit n 0 + gainC n := by
  obtain ⟨l1, l2⟩ := hL.at_date hm
  simp only [Flank.scoreT, val_bind, cost_bind, l1, val_pure, cost_pure]
  exact ⟨by rw [hb.1, hg.1]; ring, by omega⟩

end RangeLIS.Curve.Ind.Tall
