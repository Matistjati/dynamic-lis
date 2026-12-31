import RangeLIS.Curve.WCGood
import RangeLIS.Curve.TMild

/-!
# `CapturePart`: the capture of a group for an opening of its parent

**Paper:** `lem:opening`.

O3 (the list of terms and pivots, private direct data) and (24), for the programs of `WCDefs.lean`.
* `Shot.price`: the steps are `≲ 1 + m⁺ / S + Σ A_C`, the terms with their pivots `≲ 1 + m⁺ / S`.
* `shot_of`, `sums_of`: the interface gives what the capture uses.
* **`capture_part`**: every step that uses these programs (`Captures`) has `CapturePart`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Ind

open Steps
open RangeLIS.PaperText.Below (bits)
open DynLIS.CubeOuter (lg Price)

/-! ### The price at one date -/

variable {B S K n t s : ℕ} {M : Meaning} {T : TermKit} {L : LogKit}

/-- **The steps of a capture.** -/
theorem Sums.cost (h : Sums S K M T s t) (hK : 1 ≤ K) (hV : (L.all t).val = M.G.V s) (hc : (L.all t).cost ≤ K * ((M.G.V s).length + 1)) :
    (captureT n L T t).cost * S ≤ 146 * lg n * K ^ 5 * (S + (M.recs s).card) + K * S * High4.load M.G M.AC s := by
  have a1 := capture_cost (n := n) (L := L) (T := T) (t := t) hK (by rw [hV]; exact h.layers)
  rw [hV] at a1
  have a2 := h.grabs
  have a3 := h.gens hK
  have a4 := h.terms hK
  have hl : 1 ≤ lg n := Nat.succ_pos _
  have hX : S ≤ S + (M.recs s).card := Nat.le_add_right _ _
  generalize S + (M.recs s).card = X at *
  generalize High4.load M.G M.AC s = sv at *
  generalize numTerms (M.G.V s) = m at *
  generalize (M.G.V s).length = v at *
  generalize lg n = l at *
  have b1 : (captureT n L T t).cost ≤ K * sv + ((K + 3) * v + (K + l + 6) + (8 * K * (l + 1) + 4 + K) * m) := by
    have e : (8 * K * (l + 1) + 4 + K) * m = (8 * K * (l + 1) + 4) * m + K * m := by ring
    have e' : (K + 3) * v = K * v + 3 * v := by ring
    have e'' : K * (v + 1) = K * v + K := by ring
    omega
  have c1 : (K + 3) * (3 * K) ≤ 12 * (l * K ^ 5) := by
    have : K * K ≤ l * K ^ 5 := by
      calc K * K = 1 * K ^ 2 := by ring
        _ ≤ l * K ^ 5 := Nat.mul_le_mul hl (Nat.pow_le_pow_right hK (by norm_num))
    nlinarith
  have k5 : 1 ≤ K ^ 5 := Nat.one_le_pow _ _ hK
  have c2 : K + l + 6 ≤ 8 * (l * K ^ 5) := by
    have i1 : K ≤ l * K ^ 5 := (Nat.le_self_pow (by norm_num) K).trans (Nat.le_mul_of_pos_left _ hl)
    have i2 : l ≤ l * K ^ 5 := Nat.le_mul_of_pos_right _ k5
    omega
  have c3 : (8 * K * (l + 1) + 4 + K) * (6 * K ^ 4) ≤ 126 * (l * K ^ 5) := by
    have i1 : 8 * K * (l + 1) + 4 + K ≤ 21 * (l * K) := by
      have j1 : K ≤ l * K := Nat.le_mul_of_pos_left _ hl
      have j2 : 8 * K * (l + 1) = 8 * (l * K) + 8 * K := by ring
      omega
    exact (Nat.mul_le_mul_right _ i1).trans (le_of_eq (by ring))
  calc (captureT n L T t).cost * S ≤ (K * sv + ((K + 3) * v + (K + l + 6) + (8 * K * (l + 1) + 4 + K) * m)) * S := Nat.mul_le_mul_right _ b1
    _ = K * S * sv + ((K + 3) * (v * S) + (K + l + 6) * S + (8 * K * (l + 1) + 4 + K) * (m * S)) := by ring
    _ ≤ K * S * sv + ((K + 3) * (3 * K * X) + (K + l + 6) * X + (8 * K * (l + 1) + 4 + K) * (6 * K ^ 4 * X)) := by gcongr
    _ = K * S * sv + ((K + 3) * (3 * K) + (K + l + 6) + (8 * K * (l + 1) + 4 + K) * (6 * K ^ 4)) * X := by ring
    _ ≤ K * S * sv + (146 * (l * K ^ 5)) * X := by gcongr; omega
    _ = _ := by ring

theorem sum_range_list (f : ℕ → ℕ) : ∀ m, ∑ k ∈ Finset.range m, f k = ((List.range m).map f).sum
  | 0 => rfl
  | m + 1 => by rw [Finset.sum_range_succ, sum_range_list f m, List.range_succ, List.map_append, List.sum_append]; simp

/-- **The weight of the block**, (24). -/
theorem Sums.weight {W : Truth} {I : Place} {c : Took} (h : Sums S K M T (I.loc W t) t) (hK : 1 ≤ K) (k : IsTook W I M T t c) :
    (blockT c).weight (fun m => sizeOf' (slotT c m).2.2) * S ≤ 12 * K ^ 5 * (S + (M.recs (I.loc W t)).card) := by
  have e : (blockT c).weight (fun m => sizeOf' (slotT c m).2.2) = ((itemsOf W I M T t).map fun x => sizeOf' x.2.2 + 1).sum := by
    unfold Low.Block.weight
    have : (itemsOf W I M T t).map (fun x => sizeOf' x.2.2 + 1) = (List.range (blockT c).N).map fun m => sizeOf' (slotT c m).2.2 + 1 := by
      refine List.ext_getElem (by rw [List.length_map, List.length_map, List.length_range, k.size]) fun i i1 i2 => ?_
      rw [List.length_map, List.length_range] at i2
      rw [List.getElem_map, List.getElem_map, List.getElem_range]
      have := k.slot i2
      rw [List.getElem?_eq_getElem (by rwa [← k.size])] at this
      rw [Option.some.inj this]
    rw [this]; exact sum_range_list _ _
  rw [e]
  have a := all_weight (n := W.n) (T := T) (t := t) (M.G.V (I.loc W t)) h.layers
  have b := h.bulk hK
  generalize S + (M.recs (I.loc W t)).card = X at *
  generalize ((M.G.V (I.loc W t)).map fun g => (g.terms.map (Ind.bulk T)).sum).sum = m at *
  calc _ ≤ (K + 1) * m * S := Nat.mul_le_mul_right _ a
    _ = (K + 1) * (m * S) := by ring
    _ ≤ (2 * K) * (6 * K ^ 4 * X) := Nat.mul_le_mul (by omega) b
    _ = _ := by ring

/-! ### What the interface gives -/

variable {Φ : Step} {Ψ : Sense Φ} {N : Num} {A A' : Maker} {Z : Spec A} {Z' : Spec A'} {W : Truth} {r : Script (Φ.make N A A')} {k D : ℕ}

/-- The claims for a term of any kind. -/
theorem Body.term (h : Body Ψ N K Z Z' W r) (hk : r.Upto k D) {s : ℕ} (hs : s ≤ r.I.loc W D) {g : Gen} (hg : g ∈ (Ψ.m N Z Z' W r).G.V s) {C : Term} (hC : C ∈ g.terms) :
    if (r.kit W k).high C then HighTerm N K W r.I (Ψ.m N Z Z' W r) (Ψ.depth N Z Z' W r k) (r.kit W k) D g C else FlatTerm K W r.I (Ψ.m N Z Z' W r) (r.kit W k) D g C := by
  by_cases c : g.dom.Small
  · exact h.small.1.1 k D hk s hs g hg C hC c
  · cases b : (r.kit W k).high C with
    | true => have := h.high.1.1 k D hk s hs g hg C hC ⟨c, b⟩; rwa [b] at this
    | false => have := h.low.1.1 k D hk s hs g hg C hC ⟨c, b⟩; rwa [b] at this

theorem shot_of (hW : W.Ok B) (hI : r.I.Ok W) (h : Body Ψ N K Z Z' W r) (hk : r.Upto k D) (t1 : r.I.D₀ ≤ t) (t2 : t ≤ D) : Shot B N K W r.I (Ψ.m N Z Z' W r) (Ψ.depth N Z Z' W r k) (r.kit W k) D t where
  truth := hW
  place := hI
  same := h.frame.shows.ends
  good := h.frame.good
  now := ⟨t1, t2⟩
  high g hg C hC hf := by have := h.term hk (Place.loc_mono t1 t2) hg hC; rwa [hf, ite_eq_left rfl] at this
  flat g hg C hC hf := by have := h.term hk (Place.loc_mono t1 t2) hg hC; rwa [hf, ite_eq_right (by decide)] at this

theorem sums_of (hW : W.Ok B) (hI : r.I.Ok W) (h : Body Ψ N K Z Z' W r) (hk : r.Upto k D) (t1 : r.I.D₀ ≤ t) (t2 : t ≤ D) : Sums N.S K (Ψ.m N Z Z' W r) (r.kit W k) (r.I.loc W t) t := by
  have Sh := shot_of hW hI h hk t1 t2
  obtain ⟨Qs, hQ, -⟩ := h.frame.ruled
  refine ⟨h.frame.good, h.frame.levels, ⟨Qs, hQ⟩, fun g hg c => (h.frame.few _ g hg c).1, Sh.layers_le, fun g hg _ C hC hf l hl => ((Sh.high g hg C hC hf).thin l hl).2,
    fun g hg c => h.small.2 k D hk _ (Place.loc_mono t1 t2) g hg c, fun g hg c C hC => ((h.frame.kinds k D hk).small _ g hg C hC c).2, fun g hg C hC => ?_⟩
  cases hf : (r.kit W k).high C with
  | true => exact ((Sh.high g hg C hC hf).grab t (Sh.serving hg)).1
  | false => exact ((Sh.flat g hg C hC hf).grab t (Sh.serving hg)).1

/-- **The number of terms.** -/
theorem Shot.number {I : Place} {Y : Depth} {c : Took} (h : Shot B N K W I M Y T D t) (k : IsTook W I M T t c) (hQ : 1 ≤ W.Q) (hn : 4 * W.Q ≤ W.n ^ 2) : (blockT c).N ≤ W.n ^ 4 := by
  rw [k.size]
  refine (all_length hQ (M.G.V (I.loc W t)) fun g hg C hC hf => (h.high g hg C hC hf).few.1.1.le).trans ?_
  have hl := h.place.labels
  have a := terms_few h.good (I.loc W t) (n := W.n) (by rw [h.same.1, h.same.2]; exact ⟨hl.1, hl.2.2⟩)
  have b : (W.n + 1) ^ 2 ≤ 4 * W.n ^ 2 := by have := h.truth.pos.1; nlinarith
  calc _ ≤ 4 * W.n ^ 2 * W.Q := Nat.mul_le_mul_right _ (a.trans b)
    _ = W.n ^ 2 * (4 * W.Q) := by ring
    _ ≤ W.n ^ 2 * W.n ^ 2 := Nat.mul_le_mul_left _ hn
    _ = _ := by ring

/-! ### The numbers -/

theorem fits_in {β K K' b a i e f : ℕ} (hβ : 2 ≤ β) (hK : 1 ≤ K) (ha : a ≤ 2 ^ i) (h1 : i + e ≤ b) (h2 : f ≤ b) (up : β ^ b * K ^ b ≤ K') : a * β ^ e * K ^ f ≤ K' := by
  refine le_trans (Nat.mul_le_mul ?_ (Nat.pow_le_pow_right hK h2)) up
  calc a * β ^ e ≤ β ^ i * β ^ e := Nat.mul_le_mul_right _ (ha.trans (Nat.pow_le_pow_left hβ i))
    _ = β ^ (i + e) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by omega) h1

theorem unit_in {β K K' b n κ : ℕ} (P : Price) (hβ : 2 ≤ β) (hK : 1 ≤ K) (hl : lg n ≤ β) (hκ : κ + 1 ≤ 3 * K) (h1 : 3 * P.c + P.e + 1 ≤ b) (up : β ^ b * K ^ b ≤ K') : P.unit n κ ≤ K' := by
  refine le_trans ?_ (fits_in (a := 3 * P.c) (i := 3 * P.c) (e := P.e) (f := 1) hβ hK Nat.lt_two_pow_self.le (by omega) (by omega) up)
  unfold Price.unit
  calc P.c * lg n ^ P.e * (κ + 1) ≤ P.c * β ^ P.e * (3 * K) := by gcongr
    _ = _ := by ring

/-- **`CapturePart`.** -/
theorem capture_part (B : ℕ) (Φ : Step) (Ψ : Sense Φ) (hc : Captures Φ Ψ) : CapturePart B Φ Ψ := by
  obtain ⟨P₁, g1⟩ := Low.plainGood
  obtain ⟨P₂, g2⟩ := Low.layerGood
  set q := 64 * (3 * B + 20) with hq
  refine ⟨q + 5 + 9 + (3 * P₁.c + P₁.e) + (3 * P₂.c + P₂.e), fun p st κ₀ K K' A A' Z Z' W r hB hs h => ?_⟩
  intro k D hk t t1 t2 C
  set b := q + 5 + 9 + (3 * P₁.c + P₁.e) + (3 * P₂.c + P₂.e) with hb
  obtain ⟨hW, hn⟩ := hs.truth
  have hI := hs.right.place
  have par := hB.par
  have read := hB.read
  have up := hB.up
  rw [← hn] at par read up
  set β := 2 * bits W.n with hβ'
  have hbit : 1 ≤ bits W.n := Nat.clog_pos (by norm_num) (by unfold PaperText.Below.NN; omega)
  have hβ : 2 ≤ β := by omega
  have hl : lg W.n ≤ β := (lg_le_bits W.n).trans (by omega)
  have hp : 1 ≤ β ^ b := Nat.one_le_pow _ _ (by omega)
  have hK : 1 ≤ K := hp.trans (read.1.trans read.2)
  -- the file has more labels than the sample has draws
  have big : 4 * W.Q ≤ W.n ^ 2 := by
    have i1 : β ^ b ≤ W.n := by
      have j1 := par.first
      have j2 := par.one
      have j3 : p.F ≤ β ^ b * (p.F * p.J 0) := (Nat.le_mul_of_pos_right _ (j2.2.2.1 0)).trans (Nat.le_mul_of_pos_left _ hp)
      have := par.big
      omega
    have i2 : 4 * W.Q ≤ β ^ b := by
      rw [hW.layers]
      have := fits_in (β := β) (K := 1) (K' := β ^ b) (b := b) (a := q) (i := q) (e := 5) (f := 0) hβ le_rfl Nat.lt_two_pow_self.le (by omega) (by omega) (by simp)
      have j : bits W.n ^ 5 ≤ β ^ 5 := Nat.pow_le_pow_left (by omega) 5
      have j' := Nat.mul_le_mul_left q j
      have e : 4 * Sample.draws B W.n = q * bits W.n ^ 5 := by unfold Sample.draws; rw [hq]; ring
      omega
    exact (i2.trans i1).trans (Nat.le_self_pow (by norm_num) _)
  have hQ : 1 ≤ W.Q := by rw [hW.layers]; exact Nat.mul_pos (by omega) (Nat.pow_pos hbit)
  -- the prices
  have u1 : P₁.unit W.n (K + 1) ≤ K' := unit_in P₁ hβ hK hl (by omega) (by omega) up
  have u2 : P₂.unit W.n K ≤ K' := unit_in P₂ hβ hK hl (by omega) (by omega) up
  have k3 : 1 ≤ K ^ 3 := Nat.one_le_pow _ _ hK
  have k3' : K ≤ K ^ 3 := Nat.le_self_pow (by norm_num) K
  have u3 : 8 * (β * K ^ 3) ≤ K' := le_of_eq_of_le (by ring) (fits_in (a := 8) (i := 3) (e := 1) (f := 3) hβ hK (by norm_num) (by omega) (by omega) up)
  have u4 : β ≤ β * K ^ 3 := Nat.le_mul_of_pos_right _ k3
  have u5 : 2 * K ^ 3 ≤ β * K ^ 3 := Nat.mul_le_mul_right _ hβ
  have u6 : 146 * lg W.n * K ^ 5 ≤ K' := (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hl)).trans (le_of_eq_of_le (by ring) (fits_in (a := 146) (i := 8) (e := 1) (f := 5) hβ hK (by norm_num) (by omega) (by omega) up))
  have u7 : 12 * K ^ 5 ≤ K' := le_of_eq_of_le (by ring) (fits_in (a := 12) (i := 4) (e := 0) (f := 5) hβ hK (by norm_num) (by omega) (by omega) up)
  -- the capture
  have Sh := shot_of hW hI h hk t1 t2
  have Su := sums_of hW hI h hk t1 t2
  have hL := (h.frame.log k D hk).all t t1 t2
  have hlv := h.frame.levels
  obtain ⟨e1, e2⟩ := hc.capture (r.play W.seed k) t
  rw [show hc.size (r.play W.seed k) = W.n from hc.size_play r W.seed k] at e1 e2
  have T := is_took (T := r.kit W k) hL.1
  rw [← e1] at T
  rw [hc.block, hc.slot, hc.seat, hc.means]
  refine ⟨⟨?_, _, _, Sh.block_good hK T hlv g1 g2 u1 u2 (by omega), Sh.number T hQ big, (Su.weight hK T).trans (Nat.mul_le_mul_right _ u7)⟩, Sh.slots hK T hlv (by omega) (by omega)⟩
  change ((Φ.make st.N A A').capture (r.play W.seed k) t).cost * st.N.S ≤ _
  rw [e2]
  refine (Su.cost hK hL.1 hL.2).trans (Nat.add_le_add (Nat.mul_le_mul_right _ u6) ?_)
  change _ ≤ K' * st.N.S * High4.load _ _ _
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))

end RangeLIS.Curve.Ind
