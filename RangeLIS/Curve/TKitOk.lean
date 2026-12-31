import RangeLIS.Curve.TKitTerms

/-!
# S2 for a group of the induction: `serve_ok`

**Paper:** `thm:two-dates`.

The services `serveT` of every touched term of a generation that lives through the two dates are right in the sense of the raw test (`TermOk`).
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat Rising)
open DynLIS.CubeOuter (Price lg)

variable {B : ℕ} {N : Num} {K : ℕ} {W : Truth} {I : Place} {M : Meaning} {Y : Depth} {T : TermKit} {L : LogKit} {D now w : ℕ} {g : Gen} {C : Term} {P₁ P₂ : Price}

/-- The price of the four lines, for one reading `v` of T2. -/
theorem lines_price {v K q p c x : ℕ} (hq : q ≤ K) (h : x ≤ v * (K + 1) * (K + 3) * (q + 1) ^ 2 * (p + 1 + c)) {κ : ℕ} (hκ : v * (K + 1) * (K + 3) * (K + 1) ^ 2 ≤ κ) : x ≤ dues κ p c := by
  refine h.trans ?_
  unfold dues
  rw [show p + 1 + c = p + c + 1 by ring]
  exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)).trans hκ)

/-- **A touched term of a generation that lives through the two dates.** -/
theorem serve_ok (h₁ : AcrossGood P₁) (h₂ : EdgesGood P₂) (h : Scene B N K W I M Y L T D now w) {s t : ℕ} (h1 : I.D₀ ≤ s) (h2 : s ≤ t) (h3 : t ≤ D) (hs : g ∈ M.G.V (I.loc W s)) (ht : g ∈ M.G.V (I.loc W t)) (hC : C ∈ g.terms)
    {lay : ℕ → Layer} (hlay : T.high C = true → ∀ (γ : ℕ) (l : StandLayer), (T.stand C)[γ]? = some l → lay (T.tag C γ) = layOf Y C l s t) :
    (serveT T s t C).cost ≤ serveK P₁ P₂ W.n K ∧ TermOk (I.raw W s t) lay (serveK P₁ P₂ W.n K) (K + 2) K C (M.PC C) ((M.G.stop (I.loc W D)).count C.dom (I.loc W s) (I.loc W t)) (serveT T s t C).val := by
  have tm := h.terms _ (Place.loc_mono h1 (h2.trans h3)) g hs C hC
  have ct := h.count' hs hC h1 h2 h3
  have sS := h.serving h1 (h2.trans h3) hs
  have sT := h.serving (h1.trans h2) h3 ht
  set c := (M.G.stop (I.loc W D)).count C.dom (I.loc W s) (I.loc W t) with hc
  have k1 : P₁.unit W.n K + 1 ≤ serveK P₁ P₂ W.n K := by unfold serveK; omega
  have k2 : K + 6 ≤ serveK P₁ P₂ W.n K := by unfold serveK; omega
  have k3 : P₂.unit W.n K * (K + 1) * (K + 3) * (K + 1) ^ 2 ≤ serveK P₁ P₂ W.n K := by unfold serveK; omega
  by_cases hi : T.high C = true
  · rw [if_pos hi] at tm
    obtain ⟨H, st⟩ := tm.stand
    have few : (T.stand C).length ≤ K := tm.few.1.1 ▸ tm.few.1.2
    obtain ⟨co, len, get⟩ := layersT_spec (T.tag C) s t (T.stand C) 0
    have ev : (serveT T s t C).val = .high ⟨C.dom, (layersT (T.tag C) s t 0 (T.stand C)).val, edgesT C.dom (T.stand C) s t⟩ := by simp only [serveT, val_bind, hi, if_true, val_pure]
    have ec : (serveT T s t C).cost = 1 + ((T.stand C).length + 1) := by simp only [serveT, cost_bind, cost_tick, hi, if_true, cost_pure, co, Nat.add_zero]
    refine ⟨by omega, ?_⟩
    rw [ev]
    refine ⟨rfl, ⟨h.cell h1 h2 h3 hs ht hC tm (hlay hi) _, by show List.length _ ≤ K; rw [len]; exact few⟩, fun l hl => ?_, fun e => ?_⟩
    · obtain ⟨i, hi', e⟩ := List.getElem_of_mem hl
      have i' : i < (T.stand C).length := len ▸ hi'
      have g1 := get i i'
      rw [List.getElem?_eq_getElem hi', Option.some.injEq, e, Nat.zero_add] at g1
      have hm : (T.stand C)[i] ∈ T.stand C := List.getElem_mem i'
      have hn : lay l.name = layOf Y C (T.stand C)[i] s t := by rw [g1]; exact hlay hi _ _ (List.getElem?_eq_getElem i')
      have e0 : l.p₀ = (T.stand C)[i].p₀ := by rw [g1]
      have e1 : l.p₁ = (T.stand C)[i].p₁ := by rw [g1]
      have e2 : l.first = legScreen (T.stand C)[i] (T.stand C)[i].A s t := by rw [g1]
      have e3 : l.last = legScreen (T.stand C)[i] (T.stand C)[i].C s t := by rw [g1]
      have fs := st.first_screen h₁ hm sS sT
      have ls := st.last_screen h₁ hm sS sT
      dsimp only at fs ls
      rw [min_eq_left h2, max_eq_right h2, ct] at fs ls
      have ρ : P₁.unit W.n K * (M.PC C + 1 + c) ≤ dues (serveK P₁ P₂ W.n K) (M.PC C) c := by
        unfold dues; rw [show M.PC C + 1 + c = M.PC C + c + 1 by ring]; exact Nat.mul_le_mul_right _ (by omega)
      rw [hn, e0, e1, e2, e3]
      refine ⟨fun x p f => f.2, ((fs.cut le_rfl le_rfl le_rfl le_rfl k1 ρ).congr fun x p f => ?_), ((ls.cut le_rfl le_rfl le_rfl le_rfl k1 ρ).congr fun p j f => ?_)⟩
      · have f' := feas_full.1 f
        have hF : (layOf Y C (T.stand C)[i] s t).FA x p := f'
        unfold onF; rw [if_pos hF]; rfl
      · have f' := feas_full.1 f
        have hF : (layOf Y C (T.stand C)[i] s t).FC p j := f'
        unfold onF; rw [if_pos hF]; rfl
    · obtain ⟨⟨a1, a2⟩, a3⟩ := h₂ W.n K K (M.PC C + 1) H _ _ _ _ C.dom (T.stand C) _ _ _ _ _ _ st s t sS.1 h2 sT.2 e
      rw [ct] at a3
      refine ⟨⟨a1, a2⟩, fun a => ⟨lines_price few (a3 a).2 k3, (a3 a).1.trans ?_⟩⟩
      unfold dues
      calc 2 * c + 1 ≤ 2 * (M.PC C + c + 1) := by omega
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  · rw [if_neg hi] at tm
    have ev : (serveT T s t C).val = .usual ⟨C.dom, T.across C s t⟩ := by simp only [serveT, val_bind, hi, if_false, val_pure, Bool.false_eq_true]
    have ec : (serveT T s t C).cost = 1 := by simp only [serveT, cost_bind, cost_tick, hi, if_false, cost_pure, Bool.false_eq_true]
    refine ⟨by omega, ?_⟩
    rw [ev]
    refine ⟨rfl, ?_⟩
    have ac := tm.across s t sS h2 sT
    have ce : ∑ u ∈ Finset.Ico s t, I.seen W C.dom u = c := ct
    dsimp only at ac
    rw [ce] at ac
    have ρ : K * (M.PC C + c) ≤ dues (serveK P₁ P₂ W.n K) (M.PC C) c := by unfold dues; exact Nat.mul_le_mul (by omega) (by omega)
    refine ((ac.cut le_rfl le_rfl le_rfl le_rfl (by omega : K ≤ serveK P₁ P₂ W.n K) ρ).congr fun x j f => ?_).mono le_rfl (Nat.mul_le_mul_right _ (by omega))
    have hx : C.dom.Has x j := feas_full.1 f
    have := h.inside hs hC s t hx
    unfold onF
    split_ifs with q1 q2 q2
    · rfl
    · exact absurd (this.1 q1) q2
    · exact absurd (this.2 q2) q1
    · rfl

end RangeLIS.Curve.Ind
