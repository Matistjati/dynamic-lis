import RangeLIS.PaperText.ETermsLib

/-!
# `E*.lean`, part 26: `lem:terms` (d) (a section of an earlier version of the text): the counted program finds the terms of the text with their spans
-/

set_option autoImplicit false

namespace RangeLIS.PaperText
namespace E

open RangeLIS.BelowHalf RangeLIS.Steps
open DynLIS.CubeOuter (lg)

variable {P : Finset Pt} {X : List Pt} {a b α β : ℤ} {p V : ℕ}

theorem band_card (hX : WaveLIS.Sorted X) (hm : ∀ c, c ∈ X ↔ c ∈ P) (inside : ∀ z ∈ X, a < z.1 ∧ z.1 ≤ b) (α β : ℤ) : (band X α β).length = (pts P a b α β).card := by
  have nd : (band X α β).Nodup := (sorted_nodup hX).filter _
  rw [← List.toFinset_card_of_nodup nd]
  refine congrArg _ (Finset.ext fun c => ?_)
  rw [List.mem_toFinset, mem_band, pts, Finset.mem_filter, ← hm]
  exact ⟨fun h => ⟨h.1, inside c h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩

/-- **Every term of the program is a term of the text**, of the same kind. -/
theorem part_terms (hX : WaveLIS.Sorted X) (hm : ∀ c, c ∈ X ↔ c ∈ P) (hP : OnePer P) (inside : ∀ z ∈ X, a < z.1 ∧ z.1 ≤ b) (hV : 1 ≤ V) :
    ∀ (f : ℕ) (α β : ℤ) (id : ℕ), α ≤ β → (β - α).toNat < f → ∀ e ∈ (partS 256 V p f α β id (band X α β)).val.1.entries, Term P a b p V α β (kindOf e.term.kind) (hasSet e.term)
  | 0, _, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | f + 1, α, β, id, hab, hf => by
    intro e he
    by_cases h : (band X α β).length ≤ p
    · simp only [partS, val_bind, val_lenL, h, ite_true, val_pure, Part.entries, List.mem_singleton] at he
      rw [he]
      have eq : hasSet ⟨.leaf, α, β, α, β⟩ = {q | α ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ β} := Set.ext fun q => ⟨fun ⟨h1, _, _, h4, h5⟩ => ⟨h1, h5, h4⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2.trans h3, h1.trans h2, h3, h2⟩⟩
      dsimp only
      rw [eq]
      exact .leaf α β (by rw [← band_card hX hm inside]; exact h) hab
    · have lt : α < β := lt_of_le_of_ne hab fun e => h (by rw [← e, band_empty]; exact Nat.zero_le _)
      have big : p < (pts P a b α β).card := by rw [← band_card hX hm inside]; exact not_le.1 h
      have mb := mid_bounds lt
      simp only [partS, val_bind, val_lenL, h, ite_false, val_pure, val_filterL, Part.entries] at he
      change e ∈ (entriesS (band X α β) id (crossS 256 V α (mid α β) β (List.filter (fun z => decide (z.2 ≤ mid α β)) (band X α β)) (List.filter (fun z => decide (mid α β < z.2)) (band X α β))).val).val ++ _ at he
      rcases List.mem_append.1 he with he | he
      · rw [band_upto X mb.2, band_from X mb.1.le] at he
        have e1 := (entriesS_spec (band X α β) (crossS 256 V α (mid α β) β (band X α (mid α β)) (band X (mid α β) β)).val id).1
        exact cross_terms hX hm hP inside hV lt big e.term (by rw [← e1]; exact List.mem_map_of_mem he)
      · rcases List.mem_append.1 he with he | he
        · rw [show (α + β + 1) / 2 = mid α β from rfl, band_upto X mb.2, band_upto X (by omega : mid α β - 1 ≤ mid α β)] at he
          exact .left α β _ _ big (part_terms hX hm hP inside hV f α (mid α β - 1) _ (by omega) (by omega) e he)
        · rw [show (α + β + 1) / 2 = mid α β from rfl, band_from X mb.1.le] at he
          exact .right α β _ _ big (part_terms hX hm hP inside hV f (mid α β) β _ (by omega) (by omega) e he)

/-- **`lem:terms` (d)**: "The terms with their spans can be found in `Õ(m+1)` time, and the term of a given pair in `Õ(1)` time." `X` is the list of the `m` points of the slab, by slots. The program `partS` gives a tree
whose entries are exactly the terms of the text, each with the list of the points of its span by slots; `findS` returns the term of a pair and `incidentS` the terms whose span has a point at a given height.
`L ≥ 1` is a number with `x₊ - x₋ < 2^L` and `m < 2^L`. Difference: none. For all terms with a given height as a start or as an end see `lem_terms_d_heights` (`HHeights.lean`), and for the terms that an event concerns also `lem_terms_d_event` (`HSearch.lean`). -/
theorem _root_.RangeLIS.PaperText.lem_terms_d (hX : WaveLIS.Sorted X) (hm : ∀ c, c ∈ X ↔ c ∈ P) (hP : OnePer P) {xm xp : ℤ} (hx : xm ≤ xp) (rect : ∀ c ∈ P, (a < c.1 ∧ c.1 ≤ b) ∧ xm < c.2 ∧ c.2 ≤ xp)
    (hab : a ≤ b) (hp : 1 ≤ p) (hV : 1 ≤ V) {L : ℕ} (hL : 1 ≤ L) (h1 : xp - xm < 2 ^ L) (h2 : P.card < 2 ^ L) :
    let r := partS 256 V p ((xp - xm).toNat + 1) xm xp 0 X
    r.cost ≤ 2 ^ 29 * L ^ 3 * (P.card + 1) ∧ (∀ t, t ∈ Terms P a b p V xm xp ↔ ∃ e ∈ r.val.1.entries, hasSet e.term = t) ∧
      (∀ e ∈ r.val.1.entries, Term P a b p V xm xp (kindOf e.term.kind) (hasSet e.term) ∧ WaveLIS.Sorted e.pts ∧ ∀ c, c ∈ e.pts ↔ c ∈ span P a b (hasSet e.term)) ∧
      (∀ x z, xm ≤ x → x ≤ z → z ≤ xp → ∃ e ∈ r.val.1.entries, (x, z) ∈ hasSet e.term ∧ (findS x z r.val.1).val = some e ∧ (findS x z r.val.1).cost ≤ 2 ^ 29 * L ^ 3) ∧
      ∀ y, (∀ e, e ∈ (incidentS y r.val.1).val ↔ e ∈ r.val.1.entries ∧ e.term.l < y ∧ y ≤ e.term.w) ∧ (incidentS y r.val.1).cost ≤ 2 ^ 29 * L ^ 3 := by
  intro r
  have inside : ∀ z ∈ X, a < z.1 ∧ z.1 ≤ b := fun z hz => (rect z ((hm z).1 hz)).1
  have whole : band X xm xp = X := List.filter_eq_self.2 fun z hz => decide_eq_true (rect z ((hm z).1 hz)).2
  have len : X.length = P.card := by
    rw [← List.toFinset_card_of_nodup (sorted_nodup hX)]; exact congrArg _ (Finset.ext fun c => List.mem_toFinset.trans (hm c))
  have fuel : (xp - xm).toNat < (xp - xm).toNat + 1 := Nat.lt_succ_self _
  have good := partS_spec (B := 256) (S := V) (P := p) (by norm_num) hV hX hab inside len.le ((xp - xm).toNat + 1) xm xp 0 hx fuel
  have cost := partS_cost (B := 256) (S := V) (P := p) (by norm_num) hV hX inside len.le ((xp - xm).toNat + 1) xm xp 0 L hx fuel h1
  have terms := part_terms (p := p) hX hm hP inside hV ((xp - xm).toNat + 1) xm xp 0 hx fuel
  rw [whole] at good cost terms
  change IsPart X a b 256 V p (perNode 256 P.card) xm xp r.val.1 at good
  change r.cost ≤ BelowHalf.nodeCost 256 P.card * (2 * r.val.1.splits + 1 + (L + 1) * X.length) at cost
  change ∀ e ∈ r.val.1.entries, _ at terms
  -- the polylogarithmic factors
  have lgb : lg P.card ≤ 3 * L := by
    have two : 2 ^ 1 ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hL
    have four : 2 ^ (L + 2) = 4 * 2 ^ L := by rw [pow_add]; ring
    have : Nat.log 2 (P.card + 2) < L + 2 := Nat.log_lt_of_lt_pow (by omega) (by rw [four]; omega)
    unfold lg; omega
  have l2 : 1 ≤ L ^ 2 := Nat.one_le_pow _ _ hL
  have l3 : 1 ≤ L ^ 3 := Nat.one_le_pow _ _ hL
  have ll : L ≤ L ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left L hL
  have per : perNode 256 P.card ≤ 1048577 * L ^ 2 := by
    have : (256 * (lg P.card + 1)) ^ 2 ≤ (256 * (4 * L)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have e : (256 * (4 * L)) ^ 2 = 1048576 * L ^ 2 := by ring
    unfold perNode; omega
  have node : BelowHalf.nodeCost 256 P.card ≤ 8388796 * L ^ 2 := by unfold BelowHalf.nodeCost; omega
  have splits := good.splits_le L h1
  rw [whole] at splits
  have splits : r.val.1.splits ≤ L * X.length := (Nat.le_mul_of_pos_left _ hp).trans splits
  have small : 2 * (perNode 256 P.card + 1) * L + 3 ≤ 2 ^ 29 * L ^ 3 := by
    have : (perNode 256 P.card + 1) * L ≤ 1048578 * L ^ 2 * L := Nat.mul_le_mul_right L (by omega)
    have e : 1048578 * L ^ 2 * L = 1048578 * L ^ 3 := by ring
    have e' : 2 * (perNode 256 P.card + 1) * L = 2 * ((perNode 256 P.card + 1) * L) := by ring
    omega
  refine ⟨?_, fun t => ⟨fun ⟨k, ht⟩ => ?_, fun ⟨e, he, h⟩ => ⟨_, h ▸ terms e he⟩⟩, fun e he => ⟨terms e he, ?_, fun c => ?_⟩, fun x z x1 x2 x3 => ?_, fun y => ⟨fun e => ?_, ?_⟩⟩
  · rw [len] at cost splits
    have s : 2 * r.val.1.splits + 1 + (L + 1) * P.card ≤ 5 * L * (P.card + 1) := by
      have e1 : 5 * L * (P.card + 1) = 5 * (L * P.card) + 5 * L := by ring
      have e2 : (L + 1) * P.card = L * P.card + P.card := by ring
      have : P.card ≤ L * P.card := Nat.le_mul_of_pos_left _ hL
      omega
    calc _ ≤ _ := cost
      _ ≤ 8388796 * L ^ 2 * (5 * L * (P.card + 1)) := Nat.mul_le_mul node s
      _ = 41943980 * (L ^ 3 * (P.card + 1)) := by ring
      _ ≤ 2 ^ 29 * (L ^ 3 * (P.card + 1)) := Nat.mul_le_mul_right _ (by norm_num)
      _ = _ := by ring
  · -- a term has a pair, and the program finds a term for it
    obtain ⟨⟨x, z⟩, hq⟩ : t.Nonempty := by
      clear * - ht
      induction ht with
      | leaf α β _ h => exact ⟨(α, β), le_rfl, h, le_rfl⟩
      | low α β _ h => exact h
      | high α β c q _ h _ => exact ⟨q, h⟩
      | left _ _ _ _ _ _ ih => exact ih
      | right _ _ _ _ _ _ ih => exact ih
    have i := ht.inside _ hq
    obtain ⟨e, he, hh, -⟩ := findS_spec good i.1 i.2.1 i.2.2 h1
    exact ⟨e, he, (lem_terms_a (P := P) (a := a) (b := b) (p := p) hV i.1 i.2.1 i.2.2).unique ⟨⟨_, terms e he⟩, hh⟩ ⟨⟨k, ht⟩, hq⟩⟩
  · rw [(good.entry e he).pts]; exact sorted_band hX _ _
  · classical
    rw [(good.entry e he).pts, mem_band, hm]
    have bd := (good.entry e he).bounds
    refine ⟨fun h => by
      rw [span, Finset.mem_filter]
      exact ⟨h.1, (rect c h.1).1, (e.term.l, e.term.w), ⟨le_rfl, bd.2.1, bd.2.2.1, le_rfl, bd.2.1.trans bd.2.2.2.2.2⟩, h.2⟩, fun h => ?_⟩
    rw [span, Finset.mem_filter] at h
    obtain ⟨g1, -, q, ⟨q1, q2, q3, q4, -⟩, q5, q6⟩ := h
    exact ⟨g1, q1.trans_lt q5, q6.trans q4⟩
  · obtain ⟨e, he, hh, v, c⟩ := findS_spec good x1 x2 x3 h1
    exact ⟨e, he, hh, v, c.trans small⟩
  · rw [(incidentS_spec good y h1).1, List.mem_filter, decide_eq_true_eq]; rfl
  · exact (incidentS_spec good y h1).2.2.trans small

end E
end RangeLIS.PaperText
