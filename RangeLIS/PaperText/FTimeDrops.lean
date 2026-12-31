import RangeLIS.PaperText.FTimeLow

/-!
# The loop of `Save`, and `LowQuery`: value and steps

"The next drop is found by binary search."  `Saves`: "the last state that was saved with a number `≤ x` is that for `ω_x`".
-/

namespace RangeLIS.PaperText.Below
open Finset RangeLIS.Steps
open RangeLIS.BelowHalf.Route (Kit KitInv Wave Shelf Frame)
open DynLIS.CubeOuter (lg)
open DynLIS.CubeBlock.K5 (first_does)

variable {ρ γ τ ν : Type} {n κ : ℕ} {P P₀ : Finset Pt} {D : LowData} {V : KitInv ρ γ τ ν} {K : Kit ρ γ τ ν} {cov : Frame → List Pt → List Pt → Prop} {vs vs₀ : ℤ × ℤ → γ}

/-- The saved states: the numbers increase, and "the last state that was saved with a number `≤ x` is that for `ω_x`". -/
def Saves (D : LowData) (V : KitInv ρ γ τ ν) (P : Finset Pt) (vs : ℤ × ℤ → γ) (l : List (ℤ × TState ρ γ ν)) : Prop :=
  l.Pairwise (fun p q => p.1 < q.1) ∧ ∀ i p, l[i]? = some p → ∀ x, p.1 ≤ x → x < D.μ → (∀ p', l[i + 1]? = some p' → x < p'.1) →
    StateSim D.fwd V P vs D.x₁ (art (qf P D.X D.μ) x) D.pathF.reverse p.2

/-- The price of one drop: a binary search and a wave. -/
def dropPrice (κ n g : ℕ) : ℕ := lg n * (κ + 1) + 3 + (2 * κ + 1) * g + κ

theorem art_eq {q : ℤ → ℤ} {x y : ℤ} (h : q x = q y) : art q x = art q y := by funext s; unfold art; rw [h]

theorem dropsT_spec (hD : D.Ok) (G : K.Good V cov n D.S κ) (hn : D.μ - D.x₁ ≤ n) (hg : ∀ L ∈ D.pathF.reverse, ∃ k, V.geo (vs L) (D.fwd.frame L) (D.fwd.lst L P) k) {q : ℤ → Steps ℤ}
    (hq : ∀ t, D.x₁ ≤ t → t ≤ D.μ → (q t).val = qf P D.X D.μ t ∧ (q t).cost ≤ κ) :
    ∀ (v : ℕ) (x₀ : ℤ) (s : TState ρ γ ν), D.x₁ ≤ x₀ → x₀ < D.μ → qf P D.X D.μ x₀ = v → StateSim D.fwd V P vs D.x₁ (art (qf P D.X D.μ) x₀) D.pathF.reverse s →
    let r := dropsT K q D.x₁ D.μ v x₀ s
    Saves D V P vs ((x₀, s) :: r.val) ∧ (∀ p ∈ r.val, x₀ < p.1) ∧ (r.val.length : ℤ) ≤ D.μ - 1 - x₀ ∧ r.val.length ≤ v ∧ r.cost ≤ (v + 1) * dropPrice κ n D.pathF.length
  | 0, x₀, s, a1, a2, a3, a4 => by
    have val : (dropsT K q D.x₁ D.μ 0 x₀ s).val = [] := by simp [dropsT]
    have co : (dropsT K q D.x₁ D.μ 0 x₀ s).cost = 1 := by simp [dropsT]
    intro r
    simp only [r]
    rw [val, co]
    refine ⟨⟨List.pairwise_singleton _ _, fun i p hp x h1 h2 _ => ?_⟩, by simp, by simp; omega, le_rfl, by unfold dropPrice; omega⟩
    rcases i with _ | i
    · obtain rfl : (x₀, s) = p := by simpa using hp
      have b1 : qf P D.X D.μ x ≤ qf P D.X D.μ x₀ := qf_anti h1
      have b2 : 0 ≤ qf P D.X D.μ x := by unfold qf; split_ifs <;> positivity
      rw [art_eq (show qf P D.X D.μ x = qf P D.X D.μ x₀ by push_cast at a3; omega)]; exact a4
    · simp at hp
  | v + 1, x₀, s, a1, a2, a3, a4 => by
    have hends := hD.ends
    obtain ⟨⟨f1, f2, f3⟩, f4⟩ := first_does (p := fun t => (do let a ← q t; return decide (a ≤ v) : Steps Bool)) (lo := x₀ + 1) (hi := D.μ - 1) (κ := κ) (N := n)
      (G := fun t => qf P D.X D.μ t ≤ v) (by omega) (by omega) (fun i i1 i2 => by
        obtain ⟨k1, k2⟩ := hq i (by omega) (by omega)
        exact ⟨by simp only [val_bind, val_pure, k1, decide_eq_true_eq], by simpa using k2⟩) (fun i j _ h _ hi => (qf_anti h).trans hi)
    set f := DynLIS.CubeBlock.K3.first (x₀ + 1) (D.μ - 1) (fun t => (do let a ← q t; return decide (a ≤ v) : Steps Bool)) with hf
    push_cast at a3
    have same : ∀ x, x₀ ≤ x → x < f.val → x < D.μ → qf P D.X D.μ x = qf P D.X D.μ x₀ := fun x x1 x2 x3 => by
      have := qf_anti (P := P) (X := D.X) (μ := D.μ) x1
      rcases x1.eq_or_lt with rfl | x1
      · rfl
      · have : ¬ qf P D.X D.μ x ≤ v := fun k => absurd ((f3 x (by omega) (by omega)).2 k) (by omega)
        omega
    intro r
    by_cases c : f.val < D.μ
    · obtain ⟨w1, w2⟩ := waveT_spec G ⟨false, D.x₁, f.val - 1⟩ a4 hg
      set s' := waveT K ⟨false, D.x₁, f.val - 1⟩ s with hs'
      have qr : qf P D.X D.μ f.val ≤ v := (f3 f.val f1 (by omega)).1 le_rfl
      have qr' : qf P D.X D.μ f.val = v := by
        have := qf_step (P := P) (X := D.X) (μ := D.μ) f.val
        rw [same (f.val - 1) (by omega) (by omega) (by omega)] at this; omega
      have st : StateSim D.fwd V P vs D.x₁ (art (qf P D.X D.μ) f.val) D.pathF.reverse s'.val := by
        obtain ⟨o, o1, o2⟩ := w1
        refine ⟨o, o1.input fun j j1 j2 => ?_, o2⟩
        have := BelowHalf.Route.level_drop (q := qf P D.X D.μ) (v := v) (x := f.val) (l := D.x₁) (b := D.z₂) (fun t t1 t2 => ?_) j1 j2
        · unfold BelowHalf.Route.level at this
          unfold art; rw [qr', a3]; exact this
        · refine ⟨fun k => (qf_anti k).trans qr, fun k => ?_⟩
          by_contra h
          rcases le_or_gt x₀ t with t3 | t3
          · have := same t t3 (by omega) (by omega); omega
          · have := qf_anti (P := P) (X := D.X) (μ := D.μ) t3.le; omega
      obtain ⟨⟨g1, g2⟩, g3, g4, g5, g6⟩ := dropsT_spec hD G hn hg hq v f.val s'.val (by omega) c qr' st
      have ev : r.val = (f.val, s'.val) :: (dropsT K q D.x₁ D.μ v f.val s'.val).val := by
        simp only [r, dropsT, val_bind, val_ite, ← hf, ite_eq_left c, ← hs', val_pure]
      have ec : r.cost = 1 + (f.cost + (s'.cost + (dropsT K q D.x₁ D.μ v f.val s'.val).cost)) := by
        simp only [r, dropsT, cost_bind, cost_tick, cost_ite, ← hf, ite_eq_left c, ← hs', cost_pure, add_zero]
      rw [ev, ec]
      set l := (dropsT K q D.x₁ D.μ v f.val s'.val).val with hl
      have up : ∀ p ∈ (f.val, s'.val) :: l, x₀ < p.1 := fun p hp => by
        rcases List.mem_cons.1 hp with rfl | hp
        · simp only; omega
        · have := g3 p hp; omega
      refine ⟨⟨List.pairwise_cons.2 ⟨up, g1⟩, fun i p hp x h1 h2 h3 => ?_⟩, up, by rw [List.length_cons]; push_cast; omega, by rw [List.length_cons]; omega, ?_⟩
      · rcases i with _ | i
        · obtain rfl : (x₀, s) = p := by simpa using hp
          rw [art_eq (same x h1 (h3 (f.val, s'.val) (by simp)) h2)]; exact a4
        · exact g2 i p (by simpa using hp) x h1 h2 fun p' h' => h3 p' (by simpa using h')
      · rw [Nat.succ_mul (v + 1)]
        rw [List.length_reverse] at w2
        unfold dropPrice at g6 ⊢
        omega
    · have ev : r.val = [] := by simp only [r, dropsT, val_bind, val_ite, ← hf, ite_eq_right c, val_pure]
      have ec : r.cost = 1 + f.cost := by simp only [r, dropsT, cost_bind, cost_tick, cost_ite, ← hf, ite_eq_right c, cost_pure, add_zero]
      rw [ev, ec]
      refine ⟨⟨List.pairwise_singleton _ _, fun i p hp x h1 h2 _ => ?_⟩, by simp, by simp; omega, Nat.zero_le _, ?_⟩
      · rcases i with _ | i
        · obtain rfl : (x₀, s) = p := by simpa using hp
          rw [art_eq (same x h1 (by simp only at h1; omega) h2)]; exact a4
        · simp at hp
      · rw [Nat.succ_mul (v + 1)]; unfold dropPrice; omega

/-- **`LowQuery(x,z)` is right**, if the saved states are right for the points `P₀` of the last date of `Save` and the log leads from there to the present points. -/
theorem queryT_spec (hD : D.Ok) (G : K.Good V cov n D.S κ) (hκ : 3 ≤ κ) (hP : OneEach P) {L : TLow ρ γ τ ν} {x z : ℤ} (h1 : D.x₁ ≤ x) (h2 : x < D.μ) (h3 : D.μ ≤ z) (h4 : z ≤ D.z₂)
    (hs : Saves D V P₀ vs₀ L.saved.toList) (first : ∃ s, L.saved.toList[0]? = some (D.x₁, s)) (size : L.saved.size ≤ n) (log : LogSim D V P₀ vs₀ L.log P vs) :
    let q := queryT K D.x₁ L x z
    q.val = tr P 0 D.X x z ∧ q.cost ≤ lg n + κ + 2 + L.log.length * roundPrice κ D.pathF.length := by
  obtain ⟨s₀, first⟩ := first
  obtain ⟨sorted, right⟩ := hs
  have hsz : 0 < L.saved.size := by
    rcases Nat.eq_zero_or_pos L.saved.size with h | h
    · rw [Array.getElem?_toList, Array.getElem?_eq_none (by omega)] at first; exact absurd first (by simp)
    · exact h
  have key : ∀ (i j : ℕ) (p q : ℤ × TState ρ γ ν), i < j → L.saved[i]? = some p → L.saved[j]? = some q → p.1 < q.1 := fun i j p q hij hi hj => by
    rw [← Array.getElem?_toList] at hi hj
    obtain ⟨i1, rfl⟩ := List.getElem?_eq_some_iff.1 hi
    obtain ⟨j1, rfl⟩ := List.getElem?_eq_some_iff.1 hj
    exact List.pairwise_iff_getElem.1 sorted i j i1 j1 hij
  obtain ⟨⟨f1, f2, f3⟩, f4⟩ := first_does (p := fun i => (return later L.saved x i : Steps Bool)) (lo := 0)
    (hi := (L.saved.size : ℤ) - 1) (κ := 0) (N := n) (G := fun i => ∀ p, L.saved[i.toNat]? = some p → x < p.1) (by omega) (by omega) (fun i i1 i2 => by
      have hi : i.toNat < L.saved.size := by omega
      refine ⟨?_, le_rfl⟩
      simp only [val_pure, later, Array.getElem?_eq_getElem hi, decide_eq_true_eq, Option.some.injEq, forall_eq']) (fun i j i1 h i2 hi p hp => by
      have hi' : i.toNat < L.saved.size := by omega
      have k := hi _ (Array.getElem?_eq_getElem hi')
      rcases h.eq_or_lt with rfl | h
      · exact hi p hp
      · exact k.trans (key i.toNat j.toNat _ _ (by omega) (Array.getElem?_eq_getElem hi') hp))
  set f := DynLIS.CubeBlock.K3.first 0 ((L.saved.size : ℤ) - 1) (fun i => (return later L.saved x i : Steps Bool)) with hf
  have f0 : 1 ≤ f.val := by
    by_contra h
    have := (f3 0 le_rfl (by omega)).1 (by omega) (D.x₁, s₀) (by rw [← Array.getElem?_toList]; exact first)
    simp only at this; omega
  have hi : (f.val - 1).toNat < L.saved.size := by omega
  set p := L.saved[(f.val - 1).toNat] with hp
  have pe : L.saved[(f.val - 1).toNat]? = some p := Array.getElem?_eq_getElem hi
  have px : p.1 ≤ x := by
    by_contra h
    have := (f3 (f.val - 1) (by omega) (by omega)).2 fun p' h' => by rw [pe] at h'; cases h'; omega
    omega
  have st := right (f.val - 1).toNat p (by rw [Array.getElem?_toList]; exact pe) x px h2 fun p' h' => by
    rw [Array.getElem?_toList] at h'
    have lt : (f.val - 1).toNat + 1 < L.saved.size := (Array.getElem?_eq_some_iff.1 h').1
    exact (f3 f.val (by omega) (by omega)).1 le_rfl p' (by rw [show f.val.toNat = (f.val - 1).toNat + 1 by omega]; exact h')
  obtain ⟨⟨o, o1, o2⟩, r2⟩ := replayT_spec hD G hκ h1 h2 log st
  set r := replayT K D.x₁ x L.log p.2 with hr
  have hz : D.x₁ ≤ z := h1.trans (h2.le.trans h3)
  obtain ⟨u1, u2⟩ := G.rd o2 hz h4
  have ne : D.pathF.reverse ≠ [] := fun k => by
    have := hD.pathsF
    rw [List.reverse_eq_nil_iff.1 k] at this
    exact hD.slots.ne this
  intro q
  have ev : q.val = (K.rd r.val.out z).val := by simp only [q, queryT, val_bind, ← hf, pe, ← hr]
  have ec : q.cost = f.cost + (r.cost + (K.rd r.val.out z).cost) := by simp only [q, queryT, cost_bind, ← hf, pe, ← hr]
  rw [ev, ec, u1, o1.value hP le_rfl (back_of_path hD.pathsF) ne z hz h4]
  refine ⟨?_, by omega⟩
  have := lem_artificial (P := P) hP hD.slots.le h1 h2 h3
  rw [out_coe hz] at this
  exact WithBot.coe_inj.1 this

end RangeLIS.PaperText.Below
