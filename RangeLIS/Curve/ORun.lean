import RangeLIS.Curve.OEvent
import RangeLIS.Curve.CContracts

/-!
# The whole life

**Paper:** `lem:low-step`.

`run_spec`: all events of the span between two dates.  The work of the groups is kept as such; besides there is a search for each event and an opening for each complete period.  **An old opening stays what it was**: later states only append openings, with later dates.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Low

open Steps
open RangeLIS.Curve.Ind
open RangeLIS.PaperText.Below (Ev)

variable {A : Maker} {Y : Spec A} {W : Truth} {I : Ind.Place} {C : Box} {g g' : ℕ} {cut cut' : ℕ → ℤ} {M' : Ind.Num} {u now V S κ₀ K L H c κ D₁ D₂ nn : ℕ} {x : Cross A} {O : List Begin} {kl : Bool → List (Kid A)} {rs : Bool → ℕ → Script A}

theorem runT_append {σ : Type} (f : ℕ → Ev → σ → Steps σ) : ∀ (L L' : List (ℕ × Ev)) (s : σ), (Comp.runT f (L ++ L') s).val = (Comp.runT f L' (Comp.runT f L s).val).val ∧ (Comp.runT f (L ++ L') s).cost + 1 = (Comp.runT f L s).cost + (Comp.runT f L' (Comp.runT f L s).val).cost
  | [], L', s => ⟨rfl, by show _ = 1 + 0 + _; rw [List.nil_append]; exact Nat.add_comm _ _⟩
  | v :: L, L', s => by
    obtain ⟨a, b⟩ := runT_append f L L' (f v.1 v.2 s).val
    refine ⟨a, ?_⟩
    show 1 + ((f v.1 v.2 s).cost + (Comp.runT f (L ++ L') (f v.1 v.2 s).val).cost) + 1 = 1 + ((f v.1 v.2 s).cost + (Comp.runT f L (f v.1 v.2 s).val).cost) + _
    have : (Comp.runT f L' (Comp.runT f (v :: L) s).val).cost = (Comp.runT f L' (Comp.runT f L (f v.1 v.2 s).val).val).cost := rfl
    omega

theorem dated_split (J : Ind.Place) (h : D₁ ≤ D₂) {v : ℕ} (hv : v ≤ D₁) : J.dated W v D₂ = J.dated W v D₁ ++ J.dated W D₁ D₂ := by
  induction D₂, h using Nat.le_induction with
  | base => rw [Ind.Place.dated_birth, List.append_nil]
  | succ D h ih => rw [Ind.Place.dated_succ J (hv.trans h), ih, Ind.Place.dated_succ J h, List.append_assoc]

/-- One event of a low crossing, as `LowTool.event` calls it. -/
def ev₁ : ℕ → Ev → Cross A → Steps (Cross A) := fun D v x => x.eventT D v

/-- The price of an opening. -/
noncomputable def opU (W : Truth) (I : Ind.Place) (C : Box) (cut cut' : ℕ → ℤ) (u now S sv K g g' V nn : ℕ) : ℕ := openU nn K * (rowQ W I C cut cut' u now S sv K g g' + (1 + g + g') * (V + 1))

/-- **All events between two dates.** -/
theorem run_spec (h : Live Y W I C g g' cut cut' u V S κ₀ L H c κ (periodGood.1.unit nn 0) D₁ x O kl rs) (E : Env Y W I C g g' cut cut' M' u now V S κ₀ K) (hK : 1 ≤ K) (hM : M'.S = S ∧ 1 ≤ S ∧ 1 ≤ M'.save) (hH : 1 ≤ H) (hc : (span I C u).loc W now ≤ c)
    (hn : W.n ^ 4 ≤ nn ∧ W.n ≤ nn ∧ g ≤ nn ∧ g' ≤ nn) (hn' : c ≤ nn) (hκ : openGood.1.unit nn 0 ≤ κ) (hκ₀ : ap nn + tp nn + κ ≤ κ₀) (h12 : D₁ ≤ D₂) : D₂ ≤ now → let y := Comp.runT ev₁ ((span I C u).dated W D₁ D₂) x
    ∃ O' kl' rs', Live Y W I C g g' cut cut' u V S κ₀ L H c κ (periodGood.1.unit nn 0) D₂ y.val O' kl' rs' ∧ (∃ Z, O' = O ++ Z ∧ ∀ o ∈ Z, D₁ < o.date) ∧
      y.cost + allWk W g g' rs + (O.length - 1) * opU W I C cut cut' u now S M'.save K g g' V nn ≤ allWk W g g' rs' + (evU nn + 1) * ((span I C u).own W D₁ D₂).length + (O'.length - 1) * opU W I C cut cut' u now S M'.save K g g' V nn + 1 := by
  induction D₂, h12 using Nat.le_induction with
  | base =>
    intro _
    rw [Ind.Place.dated_birth]
    exact ⟨O, kl, rs, h, ⟨[], (List.append_nil _).symm, fun o ho => absurd ho List.not_mem_nil⟩, by show 1 + 0 + _ + _ ≤ _; omega⟩
  | succ D h12 ih =>
    intro hD
    obtain ⟨O₁, kl₁, rs₁, a1, ⟨Z₁, a2, a3⟩, a4⟩ := ih (by omega)
    have hD' : D + 1 ≤ W.es.length := hD.trans E.dates.2
    have sp : ((span I C u).own W D₁ (D + 1)).length = ((span I C u).own W D₁ D).length + ((span I C u).own W D (D + 1)).length := by rw [Ind.Place.own_split h12 (Nat.le_succ D), List.length_append]
    have us : u ≤ D := h.since.trans h12
    rw [Ind.Place.dated_succ _ h12]
    obtain ⟨p1, p2⟩ := runT_append (ev₁ (A := A)) ((span I C u).dated W D₁ D) (((span I C u).own W D (D + 1)).map fun v => (D + 1, v)) x
    set y := Comp.runT ev₁ ((span I C u).dated W D₁ D) x with ey
    have one : ((span I C u).own W D (D + 1)).length ≤ 1 := (List.length_filter_le _ _).trans evs_one
    rcases e : (span I C u).own W D (D + 1) with _ | ⟨v, _ | ⟨w, L⟩⟩
    rotate_right
    · rw [e] at one; simp at one
    ·
      obtain ⟨rs₂, b1, b2⟩ := a1.wait E hD' e
      rw [e] at p1 p2 sp
      refine ⟨O₁, kl₁, rs₂, by rw [p1]; exact b1, ⟨Z₁, a2, a3⟩, ?_⟩
      have p2 : _ + 1 = y.cost + (1 + 0) := p2
      simp only [List.length_nil, Nat.add_zero] at sp
      rw [b2, sp]
      omega
    ·
      have hl : (span I C u).loc W (D + 1) ≤ c := (Ind.Place.loc_mono (I := span I C u) (us.trans (Nat.le_succ D)) hD).trans hc
      obtain ⟨O₂, kl₂, rs₂, b1, ⟨Z₂, b2, b3⟩, b4⟩ := event_spec a1 E hK hM hD hH hl hn hn' hκ hκ₀ e
      rw [e] at p1 p2 sp
      refine ⟨O₂, kl₂, rs₂, by rw [p1]; exact b1, ⟨Z₁ ++ Z₂, by rw [b2, a2, List.append_assoc], fun o ho => (List.mem_append.1 ho).elim (a3 o) fun q => h12.trans_lt (b3 o q)⟩, ?_⟩
      have p2 : _ + 1 = y.cost + (1 + ((y.val.eventT (D + 1) v).cost + (1 + 0))) := p2
      have b4 : (y.val.eventT (D + 1) v).cost + allWk W g g' rs₁ + (O₁.length - 1) * opU W I C cut cut' u now S M'.save K g g' V nn ≤ allWk W g g' rs₂ + evU nn + (O₂.length - 1) * opU W I C cut cut' u now S M'.save K g g' V nn := b4
      rw [sp, List.length_singleton, Nat.mul_add, Nat.mul_one]
      omega

/-! ### The last opening until a date -/

/-- **`last` at a date `t`**: the greatest date of an opening until `t`, found by one search. -/
theorem last_spec {D : ℕ} {κ' : ℕ} (h : Live Y W I C g g' cut cut' u V S κ₀ L H c κ κ' D x O kl rs) (hn' : c ≤ nn) {t : ℕ} (ht : u ≤ t) : ∃ j, ∃ hj : j < O.length, (x.atT t).val = j ∧ (x.atT t).cost ≤ ap nn ∧ O[j].date ≤ t ∧ (∀ i (hi : i < O.length), j < i → t < O[i].date) ∧ (x.lastT t).val = O[j].date ∧ (x.lastT t).cost ≤ ap nn + tp nn := by
  obtain ⟨o, -, lo⟩ := h.some
  have bk := h.inv.book
  have h0 : O[0].date = u := by
    have e := h.first
    rw [List.head?_eq_getElem?, List.getElem?_map, List.getElem?_eq_getElem (by omega)] at e
    exact Option.some.inj e
  have ex : ∃ j, j < O.length ∧ (∀ hj : j < O.length, O[j].date ≤ t) ∧ ∀ i (hi : i < O.length), j < i → t < O[i].date := by
    classical
    have P0 : ∃ m, ∀ i (hi : i < O.length), m < i → t < O[i].date := ⟨O.length, fun i hi q => by omega⟩
    refine ⟨Nat.find P0, ?_, fun hj => ?_, Nat.find_spec P0⟩
    · have : Nat.find P0 ≤ O.length - 1 := Nat.find_min' P0 fun i hi q => by omega
      omega
    · by_contra q
      rcases Nat.eq_zero_or_pos (Nat.find P0) with e | e
      · refine q ?_
        have : O[Nat.find P0].date = u := by simp only [e]; exact h0
        rw [this]; exact ht
      · refine Nat.find_min P0 (m := Nat.find P0 - 1) (by omega) fun i hi l => ?_
        rcases Nat.lt_or_ge (Nat.find P0) i with l' | l'
        · exact Nat.find_spec P0 i hi l'
        · have : i = Nat.find P0 := by omega
          subst this; exact Nat.lt_of_not_ge q
  obtain ⟨j, hj, a, b⟩ := ex
  obtain ⟨p1, p2⟩ := atT_spec bk hn' hj (a hj) b
  have ln := bk.rep.len
  obtain ⟨q1, q2⟩ := bk.rep.get hn' (k := j) (by omega)
  rw [List.getElem?_eq_getElem hj] at q1
  have e1 : x.lastT t = (do let i ← x.atT t; let o ← x.opens.get i; return match o with | none => 0 | some o => o.date) := rfl
  refine ⟨j, hj, p1, p2, a hj, b, ?_, ?_⟩
  · rw [e1]; simp only [val_bind, val_pure, p1, q1]
  · rw [e1]; simp only [cost_bind, cost_pure, p1]; omega

/-- **Old openings stay what they were** (`Frame.same`): `last` at a date `t ≤ D₁` is the same in all later states. -/
theorem last_same {κ' : ℕ} {x' : Cross A} {O' Z : List Begin} {kl' : Bool → List (Kid A)} {rs' : Bool → ℕ → Script A} (h : Live Y W I C g g' cut cut' u V S κ₀ L H c κ κ' D₁ x O kl rs) (h' : Live Y W I C g g' cut cut' u V S κ₀ L H c κ κ' D₂ x' O' kl' rs') (e : O' = O ++ Z) (hZ : ∀ o ∈ Z, D₁ < o.date) {t : ℕ} (ht : u ≤ t) (ht' : t ≤ D₁) :
    (x'.lastT t).val = (x.lastT t).val := by
  obtain ⟨j, hj, -, -, a3, a4, a5, -⟩ := last_spec h (le_refl c) ht
  obtain ⟨j', hj', -, -, b3, b4, b5, -⟩ := last_spec h' (le_refl c) ht
  subst e
  have g1 : ∀ i (hi : i < O.length), (O ++ Z)[i]'(by rw [List.length_append]; omega) = O[i] := fun i hi => List.getElem_append_left hi
  have l' : j' < O.length := by
    by_contra q
    have : (O ++ Z)[j'] ∈ Z := by rw [List.getElem_append_right (by omega)]; exact List.getElem_mem _
    have := hZ _ this; omega
  have : j' = j := by
    rcases lt_trichotomy j' j with q | q | q
    · have := b4 j (by rw [List.length_append]; omega) q; rw [g1 j hj] at this; omega
    · exact q
    · have := a4 j' l' q; rw [g1 j' l'] at b3; omega
  subst this
  rw [a5, b5, g1 j' hj]

end RangeLIS.Curve.Low
