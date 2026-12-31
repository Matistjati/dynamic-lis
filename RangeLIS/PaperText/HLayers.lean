import RangeLIS.PaperText.HNode
import RangeLIS.PaperText.FLibGrid

/-!
# The layers of a high rectangle (a section of an earlier version of the text, paragraph *Layers*, and a section of an earlier version of the text, *Epoch*)

"To find the layers we read the points of the span in the order of the slots, and for each length `ℓ` we keep the least height at which a chain of `ℓ` of the points that were read can end. The rank of the next point is
one more than the number of entries below its height, and the entries are changed as in the proof of `lem:terms` (d). The greatest rank is `Λ`. Then we sort the points by height, and for each number `χ_q` one pass over
them gives its layer, by increasing heights. Since `Q = Õ(1)`, all layers of the rectangle are found in `Õ(m_*+1)` time."

The program is `layersS 256 χ Z`, where `Z = pl (span P₀ a b x₁ z₂)` are the points of the span by slots. The entries are those of `HEntries.lean`, now for heights instead of slots.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below

open DynLIS (patience)
open DynLIS.CubeOuter (lg)
open DynLIS.CubeOuter.O2 (ranks)
open RangeLIS.BelowHalf (layersS layersS_spec layersS_cost Entry partS)

variable {P₀ : Finset Pt} {a b x₁ z₂ : ℤ} {N : ℕ}

/-- **"The rank of the next point is one more than the number of entries below its height"**: `q` is the next point, `done` are the points that were read. -/
theorem next_rank (hP : SlotInj P₀) {done rest : List Pt} {q : Pt} (h : pl (span P₀ a b x₁ z₂) = done ++ q :: rest) :
    rank P₀ a b x₁ z₂ q = ((patience (done.map Prod.snd)).filter (· < q.2)).card + 1 := by
  have hs := span_sorted (a := a) (b := b) (x₁ := x₁) (z₂ := z₂) hP
  have hq : q ∈ span P₀ a b x₁ z₂ := mem_pl.1 (h ▸ by simp)
  rw [rank_eq hP hq, DynLIS.CubeBlock.rank, h]
  rw [h] at hs
  obtain ⟨-, s2, s3⟩ := List.pairwise_append.1 hs
  have e : (patience (done.map Prod.snd)).filter (· < q.2) = (patience (done.map Prod.snd)).filter (· ≤ q.2 - 1) := Finset.filter_congr fun t _ => by omega
  rw [e, show ((patience (done.map Prod.snd)).filter (· ≤ q.2 - 1)).card = entryNo (done.map Prod.snd) (q.2 - 1) from rfl, entryNo_eq, List.filter_map, List.filter_append,
    (List.filter_eq_nil_iff (l := q :: rest)).2 fun c hc => ?_, List.append_nil]
  · congr 3
    refine List.filter_congr fun c hc => decide_eq_decide.2 ?_
    have : c.1 < q.1 := s3 c hc q (by simp)
    simp only [this, true_and]
    omega
  · rcases List.mem_cons.1 hc with rfl | hc
    · simp
    · have : q.1 < c.1 := (List.pairwise_cons.1 s2).1 c hc
      simp only [decide_eq_true_eq]; omega

/-- The first pass of the program gives all ranks. -/
theorem ranks_T (hP : SlotInj P₀) : (ranks .nil (pl (span P₀ a b x₁ z₂))).val.map Prod.fst = pl (span P₀ a b x₁ z₂) ∧
    ∀ q ∈ (ranks .nil (pl (span P₀ a b x₁ z₂))).val, q.2 = rank P₀ a b x₁ z₂ q.1 := by
  obtain ⟨h1, h2⟩ := BelowHalf.ranks_rank (span_sorted (a := a) (b := b) (x₁ := x₁) (z₂ := z₂) hP)
  exact ⟨h1, fun q hq => by rw [h2 q hq, rank_eq hP (mem_pl.1 (by rw [← h1]; exact List.mem_map_of_mem hq))]⟩

/-- **The layers of the text**, for the random numbers `χ`: the program finds `Λ` and one list for each number, exactly the layer that the number selects, "by increasing heights"; a rank that was selected by `k` numbers
gives `k` lists. "All layers of the rectangle are found in `Õ(m_*+1)` time": `40 lg N + 5Q` steps for a point. -/
theorem layers_T (hP : OneEach P₀) (χ : List ℕ) (hN : (span P₀ a b x₁ z₂).card ≤ N) :
    let r := layersS 256 χ (pl (span P₀ a b x₁ z₂))
    r.val.1 = tr P₀ a b x₁ z₂ ∧ r.val.2.length = χ.length ∧
      (∀ (q : ℕ) (h : q < r.val.2.length) (h' : q < χ.length), (∀ p, p ∈ r.val.2[q] ↔ p ∈ layer P₀ a b x₁ z₂ χ[q]) ∧ r.val.2[q].Pairwise fun p p' => p.2 < p'.2) ∧
      r.cost ≤ (40 * lg N + 5 * χ.length) * ((span P₀ a b x₁ z₂).card + 1) := by
  intro r
  have hs := span_sorted (a := a) (b := b) (x₁ := x₁) (z₂ := z₂) hP.slotInj
  obtain ⟨h1, h2⟩ := layersS_spec (B := 256) hs χ
  have h3 := layersS_cost (B := 256) (N := N) (by rwa [pl_length]) χ (Z := pl (span P₀ a b x₁ z₂))
  rw [pl_length] at h3
  rw [lis_span hP.slotInj] at h1 h2
  refine ⟨h1, by rw [h2, List.length_map], fun q h h' => ?_, h3⟩
  have e : r.val.2[q] = BelowHalf.layer 256 (tr P₀ a b x₁ z₂) (pl (span P₀ a b x₁ z₂)) (1 + χ[q] % tr P₀ a b x₁ z₂) := by
    simp only [r, h2, List.getElem_map]
  rw [e]
  refine ⟨fun p => layer_mem hP.slotInj _, (BelowHalf.layer_rising hs ?_ _).imp fun h => h.2⟩
  refine (List.nodup_map_iff_inj_on (pl_nodup _)).2 fun c hc d hd e => ?_
  exact hP c (Finset.mem_filter.1 (mem_pl.1 hc)).1 d (Finset.mem_filter.1 (mem_pl.1 hd)).1 (Or.inr e)

/-! ### All layers of an epoch -/

theorem layers_sum (χ : List ℕ) : ∀ es : List Entry, (∀ e ∈ es, e.pts.length ≤ N) →
    (es.map fun e => (layersS 256 χ e.pts).cost).sum ≤ (40 * lg N + 5 * χ.length) * ((es.map fun e => e.pts.length).sum + es.length)
  | [], _ => by simp
  | e :: es, h => by
    have h1 := layersS_cost (B := 256) (h e (by simp)) χ
    have h2 := layers_sum χ es fun e he => h e (by simp [he])
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have : (40 * lg N + 5 * χ.length) * (e.pts.length + (es.map fun e => e.pts.length).sum + (es.length + 1)) =
      (40 * lg N + 5 * χ.length) * (e.pts.length + 1) + (40 * lg N + 5 * χ.length) * ((es.map fun e => e.pts.length).sum + es.length) := by ring
    omega

/-- **a section of an earlier version of the text, *Epoch***: "The layers of a high rectangle with `m_*` points in its span take `Õ(m_*+1)` time, so all layers take `Õ(n)` time." `X` are the `m` present points by slots, `r` is the tree of `lem_terms_d`. The
spans of all terms together with one unit for each term are at most `2^22 L³ (m+1)`, and the layers of any part `es` of the terms (the high ones) take at most `40 lg m + 5Q` steps for each unit. -/
theorem epoch_layers {P : Finset Pt} {X : List Pt} {p V : ℕ} (hX : WaveLIS.Sorted X) (hm : ∀ c, c ∈ X ↔ c ∈ P) {xm xp : ℤ} (hx : xm ≤ xp) (rect : ∀ c ∈ P, (a < c.1 ∧ c.1 ≤ b) ∧ xm < c.2 ∧ c.2 ≤ xp)
    (hab : a ≤ b) (hp : 1 ≤ p) (hV : 1 ≤ V) {L : ℕ} (hL : 1 ≤ L) (h1 : xp - xm < 2 ^ L) (h2 : P.card < 2 ^ L) (χ : List ℕ) :
    let r := partS 256 V p ((xp - xm).toNat + 1) xm xp 0 X
    (r.val.1.entries.map fun e => e.pts.length).sum + r.val.1.entries.length ≤ 2 ^ 22 * L ^ 3 * (P.card + 1) ∧
      ∀ es : List Entry, es.Sublist r.val.1.entries → (es.map fun e => (layersS 256 χ e.pts).cost).sum ≤ (40 * lg P.card + 5 * χ.length) * (2 ^ 22 * L ^ 3 * (P.card + 1)) := by
  intro r
  have inside : ∀ z ∈ X, a < z.1 ∧ z.1 ≤ b := fun z hz => (rect z ((hm z).1 hz)).1
  have whole : BelowHalf.band X xm xp = X := List.filter_eq_self.2 fun z hz => decide_eq_true (rect z ((hm z).1 hz)).2
  have len : X.length = P.card := by
    rw [← List.toFinset_card_of_nodup (sorted_nodup hX)]; exact congrArg _ (Finset.ext fun c => List.mem_toFinset.trans (hm c))
  have good := BelowHalf.partS_spec (B := 256) (S := V) (P := p) (by norm_num) hV hX hab inside len.le ((xp - xm).toNat + 1) xm xp 0 hx (Nat.lt_succ_self _)
  rw [whole] at good
  change BelowHalf.IsPart X a b 256 V p (BelowHalf.perNode 256 P.card) xm xp r.val.1 at good
  have lgb : lg P.card ≤ 3 * L := by
    have two : 2 ^ 1 ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hL
    have four : 2 ^ (L + 2) = 4 * 2 ^ L := by rw [pow_add]; ring
    have : Nat.log 2 (P.card + 2) < L + 2 := Nat.log_lt_of_lt_pow (by omega) (by rw [four]; omega)
    unfold lg; omega
  have l2 : 1 ≤ L ^ 2 := Nat.one_le_pow _ _ hL
  have l3 : 1 ≤ L ^ 3 := Nat.one_le_pow _ _ hL
  have per : BelowHalf.perNode 256 P.card ≤ 1048577 * L ^ 2 := by
    have : (256 * (lg P.card + 1)) ^ 2 ≤ (256 * (4 * L)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have e : (256 * (4 * L)) ^ 2 = 1048576 * L ^ 2 := by ring
    unfold BelowHalf.perNode; omega
  have splits := good.splits_le L h1
  have mass := good.mass_le (Nat.le_add_left 1 _) L h1
  have many := good.entries_le
  rw [whole, len] at splits mass
  have splits : r.val.1.splits ≤ L * P.card := (Nat.le_mul_of_pos_left _ hp).trans splits
  have b1 : (r.val.1.entries.map fun e => e.pts.length).sum ≤ 2097154 * (L ^ 3 * P.card) := by
    calc _ ≤ _ := mass
      _ ≤ 1048577 * L ^ 2 * (2 * L) * P.card := Nat.mul_le_mul_right _ (Nat.mul_le_mul per (by omega))
      _ = _ := by ring
  have b2 : r.val.1.entries.length ≤ 1048578 * (L ^ 3 * P.card) + 1 := by
    have : (BelowHalf.perNode 256 P.card + 1) * r.val.1.splits ≤ 1048578 * L ^ 2 * (L * P.card) := Nat.mul_le_mul (by omega) splits
    have e : 1048578 * L ^ 2 * (L * P.card) = 1048578 * (L ^ 3 * P.card) := by ring
    omega
  have total : (r.val.1.entries.map fun e => e.pts.length).sum + r.val.1.entries.length ≤ 2 ^ 22 * L ^ 3 * (P.card + 1) := by
    have e : 2 ^ 22 * L ^ 3 * (P.card + 1) = 4194304 * (L ^ 3 * P.card) + 4194304 * L ^ 3 := by ring
    omega
  refine ⟨total, fun es sub => ?_⟩
  have small : ∀ e ∈ es, e.pts.length ≤ P.card := fun e he => by
    rw [(good.entry e (sub.subset he)).pts, ← len]; exact List.length_filter_le _ _
  have s1 : (es.map fun e => e.pts.length).sum ≤ (r.val.1.entries.map fun e => e.pts.length).sum := (sub.map _).sum_le_sum fun _ _ => Nat.zero_le _
  exact (layers_sum χ es small).trans (Nat.mul_le_mul_left _ ((Nat.add_le_add s1 sub.length_le).trans total))

end RangeLIS.PaperText.Below
