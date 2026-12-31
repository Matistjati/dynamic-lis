import RangeLIS.PaperText.TLeafNode

/-!
# A query in one term of the inner partition of a leaf

**`node_ask`**: a query in one term.  For a high rectangle: "Return the maximum over the `Q` lists and zero. No offer exceeds the answer, and any pivot on an optimal chain gives equality."  The certificate `Cert` of the term is a hypothesis here (`TLeafGood.lean` has it from the good random numbers of the run).
The price: one read of a short transfer, or `1 + min (D, k)` units for each layer; `min (D, k)² S ≤ 800 m`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.PaperText.Below.Trade
open RangeLIS.Steps RangeLIS.BelowHalf
open WaveLIS (Point Sorted score)
open RangeLIS.BelowHalf.Piece (Spot Setup Seat Turns Keep Imported winOf winOf_covers score_band)
open RangeLIS.PaperText.E (OnePer Anti ch len)
open DynLIS.CubeOuter (Price lg)

variable {σs σl τ : Type} {K : BelowHalf.Piece.Inner σs σl} {O : PickOps σl τ} {V : Keep σs σl} {inv : RowInvQ σl τ} {PL PS R : Price} {A : Setup} {e : Entry} {Z : List Point}

/-- What a pivot of the layer offers, in the words of the certificate. -/
theorem offer_through (hZ : A.q.Holds Z) {t : BelowHalf.Term} {p : Point} {i i' : ℤ} (h1 : t.l ≤ i) (h2 : i' ≤ t.w) (h3 : t.l < p.2 ∧ p.2 ≤ t.w) :
    (ch (band Z t.l t.w).toFinset (A.q.x₀, i) p : ℤ) + ch (band Z t.l t.w).toFinset p (A.q.x₁, i') = through Z A.q.x₀ A.q.x₁ p i i' := by
  rw [← (span_pts hZ _ _).score, ← (span_pts hZ _ _).score, score_band h1 h3.2, score_band h3.1.le h2]
  rfl

/-- The answer of one layer: a true value, and the score if a pivot of the layer attains it. -/
theorem answer_does (hZ : A.q.Holds Z) {t : BelowHalf.Term} {k D m : ℕ} {M : List Point} (hf : RowFit A.q t k D m M) {i i' : ℤ} (h1 : t.l ≤ i) (h2 : i' ≤ t.w) {o : Option ℤ}
    (h : PickAnswer A.q.x₀ A.q.x₁ M.length (ptAt M) (band Z t.l t.w).toFinset i i' o) : (∀ v, o = some v → v ≤ strip Z A.q.x₀ A.q.x₁ i i') ∧
      (Attains Z A.q.x₀ A.q.x₁ M i i' → o = some (strip Z A.q.x₀ A.q.x₁ i i')) := by
  have low : ∀ v, o = some v → v ≤ strip Z A.q.x₀ A.q.x₁ i i' := fun v hv => by
    subst hv
    obtain ⟨n, n1, n2, rfl⟩ := h.1
    have a := ptAt_mem (ps := M) (i := (n : ℤ) + 1) (by omega) (by omega)
    have b := (hf.layer.inside (n + 1) (by omega) (by omega)).1
    rw [offer_through hZ h1 h2 (hf.span _ a)]
    exact through_le hZ.sorted b.1 b.2 n2.1 n2.2
  refine ⟨low, fun ⟨p, hp, p1, p2, p3⟩ => ?_⟩
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hp
  have n1 : n < M.length := (List.getElem?_eq_some_iff.1 hn).1
  have e : p = ptAt M (n + 1) := Option.some.inj (hn.symm.trans (ptAt_get n1))
  cases o with
  | none => exact absurd ⟨by rw [← e]; exact p1, by rw [← e]; exact p2⟩ (h n n1)
  | some v =>
    refine congrArg some (le_antisymm (low v rfl) ?_)
    rw [← p3, ← offer_through hZ h1 h2 (hf.span p hp)]
    exact h.2 ⟨n, n1, by rw [← e]; exact ⟨p1, p2⟩, by rw [← e]⟩

/-- **A query in a term.**  `μ` bounds every number with `x² S ≤ 800 m`. -/
theorem node_ask (H : Imported K V PL PS) (hO : LayerPick O inv R) (hA : A.Good) (hs : Seat A.q A.Z₀ e) (hx : e.term.kind = .high → e.term.h < e.term.v) (hZ : A.q.Holds Z)
    (hc : e.term.kind = .high → Cert Z A.q.x₀ A.q.x₁ e.term (A.layers e)) {age φ : ℕ} {N : NodeQ σs σl τ} (hN : NodeAt K V inv PL R A.q e (A.layers e) (band Z e.term.l e.term.w) age N φ)
    {i j : ℤ} (hij : e.term.Has i j) {μ : ℕ} (hμ : ∀ x, x ^ 2 * A.q.T ≤ 800 * e.pts.length → x ≤ μ) : let r := nodeAsk K O A.q e.term i j N
      r.val = strip Z A.q.x₀ A.q.x₁ i j ∧ r.cost ≤ (pickU PL R A.q.n + PS.unit A.q.n 0 + 2) * ((A.q.ws.length + 1) * (1 + μ)) := by
  have hq := hA.spot
  have hT := hq.scale.1
  have ht := hs.takes
  cases N with
  | short s =>
    obtain ⟨-, hk, a, a1, a2⟩ := hN
    obtain ⟨c1, c2⟩ := (H.shorts A.q hT).1 s _ _ a a2 i j hij.2.2.2.2 ((winOf_covers _ _ _ _).2 ⟨hij.1, hij.2.2.2.1⟩)
    refine ⟨c1.trans (score_band hij.1 hij.2.2.2.1), c2.trans ?_⟩
    calc PS.unit A.q.n 0 = PS.unit A.q.n 0 * 1 := (Nat.mul_one _).symm
      _ ≤ _ := Nat.mul_le_mul (by omega) (Nat.mul_pos (Nat.succ_pos _) (by omega))
  | high D Ls =>
    obtain ⟨hk, rfl, -, k, hk', rows⟩ := hN
    have fit := rows_fit hA hs (hx hk) hk hk'
    have big := hs.high hk
    have L1 : A.q.T ≤ lenQ e := (Nat.le_mul_of_pos_left _ (by have := hq.bins.1; omega)).trans big
    have per := period_spec hT (show 1 ≤ lenQ e by omega)
    obtain ⟨g1, g2⟩ := rows.right
    have one : ∀ M ∈ fullLayers (A.layers e), ∀ (x : RowQ σl τ) (n : ℕ), RowAt K V inv (PL.unit A.q.n 0) A.q e.term k (periodQ (lenQ e) A.q.T) (2 * lenQ e) M (band Z e.term.l e.term.w) age x n →
        ((∀ v, (O.read (boxQ A.q e.term (periodQ (lenQ e) A.q.T)) (rowLegs K A.q) x.pick i j).val = some v → v ≤ strip Z A.q.x₀ A.q.x₁ i j) ∧
          (Attains Z A.q.x₀ A.q.x₁ M i j → (O.read (boxQ A.q e.term (periodQ (lenQ e) A.q.T)) (rowLegs K A.q) x.pick i j).val = some (strip Z A.q.x₀ A.q.x₁ i j))) ∧
        (O.read (boxQ A.q e.term (periodQ (lenQ e) A.q.T)) (rowLegs K A.q) x.pick i j).cost ≤ pickU PL R A.q.n * (1 + μ) := fun M hM x n hx => by
      obtain ⟨f1, f2, -⟩ := fit M hM
      obtain ⟨r1, r2⟩ := row_ask hO f1 hx hij.1 hij.2.1 hij.2.2.1 hij.2.2.2.1
      exact ⟨answer_does hZ f1 hij.1 hij.2.2.2.1 r1, r2.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left (hμ _ (reach_small hq.bins.2 per.2.2 L1 f2)) 1))⟩
    have pos : 0 ≤ strip Z A.q.x₀ A.q.x₁ i j := by unfold strip WaveLIS.score; exact Int.natCast_nonneg _
    obtain ⟨-, a2, a3⟩ := rows_ask (K := K) (O := O) (q := A.q) (b := boxQ A.q e.term (periodQ (lenQ e) A.q.T)) (i := i) (i' := j) (c := pickU PL R A.q.n * (1 + μ)) pos Ls fun x hx => by
      obtain ⟨M, hM, n, hn⟩ := g1 x hx
      exact ⟨(one M hM x n hn).1.1, (one M hM x n hn).2⟩
    obtain ⟨M, hM, at'⟩ := (hc hk).pos hij
    obtain ⟨x, hx, n, hn⟩ := g2 M (mem_full.2 ⟨hM, fun h => by obtain ⟨p, hp, -⟩ := at'; rw [h] at hp; cases hp⟩)
    refine ⟨a2 x hx ((one M (mem_full.2 ⟨hM, fun h => by obtain ⟨p, hp, -⟩ := at'; rw [h] at hp; cases hp⟩) x n hn).1.2 at'), a3.trans ?_⟩
    have few := rows.length.le.trans (full_few hA hs).2
    generalize pickU PL R A.q.n = u
    generalize A.q.ws.length = d at few ⊢
    calc Ls.length * (u * (1 + μ) + 1) + 1 ≤ d * (u * (1 + μ) + 1) + 1 := Nat.add_le_add_right (Nat.mul_le_mul_right _ few) 1
      _ ≤ (d + 1) * (u * (1 + μ) + 1) := by nlinarith
      _ ≤ (d + 1) * ((u + 1) * (1 + μ)) := Nat.mul_le_mul_left _ (by rw [Nat.add_mul u, Nat.one_mul]; omega)
      _ = (u + 1) * ((d + 1) * (1 + μ)) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

end RangeLIS.PaperText.Below.Trade
