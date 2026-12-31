import RangeLIS.Curve.TKitServe

/-!
# Paper, §13: `lem:endpoints`, all in one

**Paper:** `lem:endpoints`.

`MTextAdopt` has the three parts for any layers whose screens have a price `loads` and flags `redsOf`. Here they are joined with `lem_adoptions`, for a high rectangle of the program (`HighTerm`: what every high cell of the induction keeps, `MTextKeep`).
-/

set_option autoImplicit false

namespace RangeLIS.Curve.MText

open Steps
open RangeLIS.Curve.Ind
open RangeLIS.PaperText.Below (bits)
open DynLIS.CubeOuter (Price lg)

/-- The list of the pairs `L` at the date `s`, from the end `side` of the life, at the date `v`. -/
def endListT (T : TermKit) (C : Term) (side : Bool) (v s : ℕ) (L : List (ℤ × ℤ)) : Steps (List (ℤ × List (Option ℤ))) := do
  let E ← T.endsT C side v s 0 (T.stand C)
  RangeLIS.Curve.layersT E L

variable {B : ℕ} {N : Ind.Num} {K : ℕ} {W : Truth} {I : Ind.Place} {M : Meaning} {Y : Ind.Depth} {T : TermKit} {D : ℕ} {g : Gen} {C : Term} {P₁ : Price}

/-- **`lem:endpoints`, the loads**: the screens of the legs of all layers between an end `v` of the life and the date `s` have together `≲ k` flags and the price `≲ P+k`, for the `k` events between `v` and `s` that concern the rectangle. By `lem_adoptions` (`h₁`), and since a rectangle has at most `K` layers. -/
theorem lem_endpoints_loads (h : HighTerm N K W I M Y T D g C) (side : Bool) (v s k : ℕ) :
    let E := (T.stand C).zipIdx.map (legOf Y T C side v s ((K + 2) * k) (P₁.unit W.n K * (M.PC C + 1 + k)))
    redsOf E ≤ K * (K + 2) * k ∧ loads E ≤ K * (K + 2 + P₁.unit W.n K) * (M.PC C + 1 + k) := by
  intro E
  have len : (T.stand C).length ≤ K := h.few.1.1 ▸ h.few.1.2
  have reds : redsOf E = (T.stand C).length * ((K + 2) * k) := by
    unfold redsOf; rw [List.map_map]; exact (sum_same ((K + 2) * k) _ _ fun _ _ => rfl).trans (by rw [List.length_zipIdx])
  have lds : loads E = (T.stand C).length * ((K + 2) * k + P₁.unit W.n K * (M.PC C + 1 + k)) := by
    unfold loads; rw [List.map_map]; exact (sum_same ((K + 2) * k + P₁.unit W.n K * (M.PC C + 1 + k)) _ _ fun _ _ => rfl).trans (by rw [List.length_zipIdx])
  rw [reds, lds]
  refine ⟨by rw [mul_assoc]; exact Nat.mul_le_mul_right _ len, ?_⟩
  rw [mul_assoc]
  refine Nat.mul_le_mul len ?_
  rw [show (K + 2 + P₁.unit W.n K) * (M.PC C + 1 + k) = (K + 2) * (M.PC C + 1 + k) + P₁.unit W.n K * (M.PC C + 1 + k) by ring]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _

theorem ends_sum {e l K u c m p k V : ℕ} (he : e ≤ K) (hl : l ≤ K * (K + 2 + u) * (p + 1 + k)) (hc : c ≤ 334 * (V * ((m + 1) * (e + 1) + 2 * l))) :
    e + 1 + c ≤ 334 * V * (3 * (K + 1) * (K + 2 + u) * (m + (p + 1) + k)) + K + 1 := by
  have b1 : (m + 1) * (e + 1) ≤ (K + 1) * (K + 2 + u) * (m + (p + 1) + k) := by
    calc _ ≤ (m + (p + 1) + k) * (K + 1) := Nat.mul_le_mul (by omega) (by omega)
      _ ≤ (m + (p + 1) + k) * ((K + 1) * (K + 2 + u)) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega))
      _ = _ := Nat.mul_comm _ _
  have b2 : l ≤ (K + 1) * (K + 2 + u) * (m + (p + 1) + k) := hl.trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.le_succ K)) (by omega))
  have b3 : c ≤ 334 * V * (3 * (K + 1) * (K + 2 + u) * (m + (p + 1) + k)) := by
    refine hc.trans ?_
    rw [show 334 * V * (3 * (K + 1) * (K + 2 + u) * (m + (p + 1) + k)) = 334 * (V * (3 * ((K + 1) * (K + 2 + u) * (m + (p + 1) + k)))) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  omega

/-- The price of `layers_good`, in the form of `lem_endpoints`.  A lemma on numbers: so no kernel has to compute with the factor `334`. -/
theorem ends_price {e l K u c m p k g : ℕ} (he : e ≤ K) (hl : l ≤ K * (K + 2 + u) * (p + 1 + k)) (hc : c ≤ 334 * ((u + K + 1 + 1) * g * g * ((m + 1) * (e + 1) + 2 * l))) :
    e + 1 + c ≤ 334 * ((u + K + 2) * g * g) * (3 * (K + 1) * (K + 2 + u) * (m + (p + 1) + k)) + K + 1 := by
  have h2 : u + K + 1 + 1 = u + K + 2 := Nat.add_assoc _ 1 1
  rw [h2] at hc
  exact ends_sum he hl hc

/-- The price of `side_tests`, in the form of `lem_endpoints`. -/
theorem side_price {c K F m p k : ℕ} (h : c + 5 * K + 6 ≤ F * (m + 1 + p + k)) : c ≤ F * (m + (p + 1) + k) := by
  have e : m + 1 + p + k = m + (p + 1) + k := by omega
  rw [e] at h
  omega

/-- **`lem:endpoints`**: "Let `τ_*` be the birth or the last date of the rectangle. … For any date `τ` of the life with `k` events between `τ` and `τ_*`, a list of ordered pairs is answered with `T_τ` and with the first contact in every layer that hits, and the change of `T` between `τ` and `τ_*` has a screen with `≲ k` flags. Both have the price `P+k`."
`v = τ_*` (`side = true`: the last date), `s = τ`, `P = M.PC C + 1`, `T_τ = I.score W s`. The factors: `sideF K`, `sideK … K`, and `U`, all polylogarithmic. What is prepared, and its time, is `lem_endpoints_prepare`. -/
theorem lem_endpoints : ∃ P₁ : Price, ∀ {B : ℕ} {N : Ind.Num} {K : ℕ} {W : Truth} {I : Ind.Place} {M : Meaning} {Y : Ind.Depth} {T : TermKit} {D : ℕ} {g : Gen} {C : Term},
    W.Ok B → I.Ok W → HighTerm N K W I M Y T D g C → ∀ side : Bool, (side = true → g ∉ M.G.V (I.loc W D)) → I.date W g.birth ≤ I.until_ W M.G g D →
    ∀ s n : ℕ, I.Serving W M.G g D s → W.n ≤ n → let v := I.endAt W M.G g D side; let k := evs (I.seen W C.dom) (min v s) (max v s)
      (∀ L : List (ℤ × ℤ), L.length ≤ n → OrderedPts L → (∀ q ∈ L, C.dom.Has q.1 q.2) → let r := endListT T C side v s L; let U := 334 * ((P₁.unit W.n K + K + 2) * lg n * lg n)
        List.Forall₂ (fun q a => a.1 = I.score W s q.1 q.2 ∧ List.Forall₂ (fun l o => Contact l (I.score W s) q.1 q.2 o) ((T.stand C).zipIdx.map (legOf Y T C side v s ((K + 2) * k) (P₁.unit W.n K * (M.PC C + 1 + k)))) a.2) L r.val ∧
          r.cost ≤ U * (3 * (K + 1) * (K + 2 + P₁.unit W.n K) * (L.length + (M.PC C + 1) + k)) + K + 1) ∧
      ∀ L : List Box, L.length ≤ n → Ordered L → (∀ b ∈ L, b.Proper ∧ b.Within C.dom) → let r := T.sideT C side v s L
        List.Forall₂ (Sure fun x j => I.score W s x j - I.score W v x j) L r.val ∧ r.val.countP Option.isNone ≤ sideF K * k ∧ r.cost ≤ sideK P₁ W.n n K * (L.length + (M.PC C + 1) + k) := by
  refine ⟨acrossGood.1, fun {B N K W I M Y T D g C} hW hI h side hside hlife s n hs hn => ?_⟩
  intro v k
  refine ⟨fun L hL ho hx => ?_, fun L hL ho hb => ?_⟩
  · intro r U
    have hc := h.cell acrossGood.2 hW hI side hside hlife hs hn
    dsimp only at hc
    have hin : ∀ q ∈ L, InCell C.dom.r₁ C.dom.r₂ C.dom.c₁ C.dom.c₂ q.1 q.2 := fun q hq => hx q hq
    obtain ⟨a1, a2⟩ := layers_good (fun q hq => ⟨(hx q hq).1.1, (hx q hq).1.2, (hx q hq).2⟩) ho hL (fun l hl => hc.layer l hl) (fun q hq => by
      obtain ⟨l, hl, p, hp⟩ := hc.hit true (hin q hq)
      exact ⟨hc.pos true _ _ (hx q hq).1.1 (hx q hq).1.2 (hx q hq).2.1 (hx q hq).2.2, Or.inr ⟨l, hl, p, hp⟩⟩)
    have fst : ((T.stand C).zipIdx.map (legOf Y T C side v s ((K + 2) * k) (acrossGood.1.unit W.n K * (M.PC C + 1 + k)))).map Prod.fst = (T.stand C).zipIdx.map (T.endOf C side v s) := by rw [List.map_map]; rfl
    obtain ⟨e1, e2⟩ := Ind.endsT_spec T C side v s (T.stand C) 0
    have ev : r.val = (RangeLIS.Curve.layersT ((T.stand C).zipIdx.map (T.endOf C side v s)) L).val := by simp only [r, endListT, val_bind, e1]
    have ec : r.cost = (T.stand C).length + 1 + (RangeLIS.Curve.layersT ((T.stand C).zipIdx.map (T.endOf C side v s)) L).cost := by simp only [r, endListT, cost_bind, e1, e2]
    have len : (T.stand C).length ≤ K := h.few.1.1 ▸ h.few.1.2
    have ld := (lem_endpoints_loads (P₁ := acrossGood.1) h side v s k).2
    rw [ev, ec, ← fst]
    refine ⟨a1, ?_⟩
    have a2' := a2
    rw [List.length_map, List.length_zipIdx] at a2'
    exact ends_price len ld a2'
  · obtain ⟨a1, a2, a3⟩ := h.side_tests acrossGood.2 hW hI side hside hlife hs hn L hL ho hb
    exact ⟨a1, a2, side_price a3⟩

end RangeLIS.Curve.MText
