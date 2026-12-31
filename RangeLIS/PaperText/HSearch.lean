import RangeLIS.PaperText.ETermsTime

/-!
# `lem:terms` (d): the search for the terms of an event (a section of an earlier version of the text)

"Afterwards the term of a given pair, and all terms that an event at a given height concerns, can be found in `Õ(1)` time."

The first part is in `lem_terms_d`. That theorem also has the list of `incidentS` and its steps. Here the second part is said for the terms of the text, which are sets of pairs.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText
namespace E

open RangeLIS.BelowHalf RangeLIS.Steps

variable {P : Finset Pt} {X : List Pt} {a b α β : ℤ} {p V : ℕ}

/-- **An event at the height `y` concerns the term `t`**: `y` lies between the start and the end of a pair of `t`. -/
def Concerns (t : Set (ℤ × ℤ)) (y : ℤ) : Prop := ∃ q ∈ t, q.1 < y ∧ y ≤ q.2

/-- "only if its height lies in `(x₁,z₂]`" -/
theorem concerns_rect {x₁ x₂ z₁ z₂ y : ℤ} (h1 : x₁ ≤ x₂) (h2 : z₁ ≤ z₂) : Concerns {q | (x₁ ≤ q.1 ∧ q.1 ≤ x₂) ∧ z₁ ≤ q.2 ∧ q.2 ≤ z₂} y ↔ x₁ < y ∧ y ≤ z₂ :=
  ⟨fun ⟨_, hq, a1, a2⟩ => ⟨hq.1.1.trans_lt a1, a2.trans hq.2.2⟩, fun h => ⟨(x₁, z₂), ⟨⟨le_rfl, h1⟩, h2, le_rfl⟩, h⟩⟩

/-- "or in `(α,β]` for a leaf" -/
theorem concerns_leaf {y : ℤ} (h : α ≤ β) : Concerns {q | α ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ β} y ↔ α < y ∧ y ≤ β :=
  ⟨fun ⟨_, hq, a1, a2⟩ => ⟨hq.1.trans_lt a1, a2.trans hq.2.2⟩, fun h' => ⟨(α, β), ⟨le_rfl, h, le_rfl⟩, h'⟩⟩

/-- An event at a point of the span concerns the term. -/
theorem concerns_of_span {t : Set (ℤ × ℤ)} {c : Pt} (h : c ∈ span P a b t) : Concerns t c.2 := by
  classical
  exact (Finset.mem_filter.1 h).2.2

/-- An event that does not concern the term changes no score of it. -/
theorem unconcerned {t : Set (ℤ × ℤ)} {c : Pt} (h : ¬ Concerns t c.2) : ∀ q ∈ t, tr (insert c P) a b q.1 q.2 = tr P a b q.1 q.2 ∧ tr (P.erase c) a b q.1 q.2 = tr P a b q.1 q.2 := by
  intro q hq
  have out : ¬ (SLt (a, q.1) c ∧ c ≤ (b, q.2)) := fun ⟨h1, h2⟩ => h ⟨q, hq, h1.2, h2.2⟩
  constructor <;> refine ch_congr fun d => ⟨fun h => ⟨?_, h.2⟩, fun h => ⟨?_, h.2⟩⟩
  · exact (Finset.mem_insert.1 h.1).resolve_left fun e => out (e ▸ h.2)
  · exact Finset.mem_insert_of_mem h.1
  · exact Finset.mem_of_mem_erase h.1
  · exact Finset.mem_erase.2 ⟨fun e => out (e ▸ h.2), h.1⟩

theorem has_nonempty {Z : List Pt} {H : ℤ → ℤ → ℤ} {B S p : ℕ} {e : Entry} (h : TermOk H B S p α β Z e) : (e.term.l, e.term.w) ∈ hasSet e.term := by
  have b := h.bounds
  exact ⟨le_rfl, b.2.1, b.2.2.1, le_rfl, b.2.1.trans b.2.2.2.2.2⟩

/-- **`lem:terms` (d), the search for an event**: "all terms that an event at a given height concerns can be found in `Õ(1)` time". `r` is the tree of `lem_terms_d`, `y` any height. The list of `incidentS` has exactly
the terms of the text that an event at `y` concerns, every one of them once and with its span; these are `Õ(1)` terms, and the search takes `Õ(1)` steps. All terms are listed once, too. Difference: none. -/
theorem _root_.RangeLIS.PaperText.lem_terms_d_event (hX : WaveLIS.Sorted X) (hm : ∀ c, c ∈ X ↔ c ∈ P) (hP : OnePer P) {xm xp : ℤ} (hx : xm ≤ xp) (rect : ∀ c ∈ P, (a < c.1 ∧ c.1 ≤ b) ∧ xm < c.2 ∧ c.2 ≤ xp)
    (hab : a ≤ b) (hp : 1 ≤ p) (hV : 1 ≤ V) {L : ℕ} (hL : 1 ≤ L) (h1 : xp - xm < 2 ^ L) (h2 : P.card < 2 ^ L) :
    let r := partS 256 V p ((xp - xm).toNat + 1) xm xp 0 X
    (r.val.1.entries.map fun e => hasSet e.term).Nodup ∧ ∀ y,
      (∀ t, t ∈ (incidentS y r.val.1).val.map (fun e => hasSet e.term) ↔ t ∈ Terms P a b p V xm xp ∧ Concerns t y) ∧
      (∀ e ∈ (incidentS y r.val.1).val, WaveLIS.Sorted e.pts ∧ ∀ c, c ∈ e.pts ↔ c ∈ span P a b (hasSet e.term)) ∧
      ((incidentS y r.val.1).val.map fun e => hasSet e.term).Nodup ∧ (incidentS y r.val.1).val.length ≤ 2 ^ 19 * L ^ 3 ∧ (incidentS y r.val.1).cost ≤ 2 ^ 29 * L ^ 3 := by
  intro r
  classical
  have inside : ∀ z ∈ X, a < z.1 ∧ z.1 ≤ b := fun z hz => (rect z ((hm z).1 hz)).1
  have whole : band X xm xp = X := List.filter_eq_self.2 fun z hz => decide_eq_true (rect z ((hm z).1 hz)).2
  have good := partS_spec (B := 256) (S := V) (P := p) (by norm_num) hV hX hab inside le_rfl ((xp - xm).toNat + 1) xm xp 0 hx (Nat.lt_succ_self _)
  rw [whole] at good
  change IsPart X a b 256 V p (perNode 256 X.length) xm xp r.val.1 at good
  obtain ⟨-, d2, d3, -, d5⟩ := lem_terms_d hX hm hP hx rect hab hp hV hL h1 h2
  change ∀ t, t ∈ Terms P a b p V xm xp ↔ ∃ e ∈ r.val.1.entries, hasSet e.term = t at d2
  -- two places of the list cannot have the same term: the pair `(l,w)` would be found twice
  have nd : (r.val.1.entries.map fun e => hasSet e.term).Nodup := by
    refine List.pairwise_map.2 (List.pairwise_iff_forall_sublist.2 fun {e e'} hs eq => ?_)
    have he := has_nonempty (good.entry e (hs.subset (by simp)))
    have he' : (e.term.l, e.term.w) ∈ hasSet e'.term := eq ▸ he
    have bd := (good.entry e (hs.subset (by simp))).bounds
    obtain ⟨x, -, one⟩ := good.locate e.term.l e.term.w bd.1 (bd.2.1.trans bd.2.2.2.2.2) bd.2.2.2.1
    have := (hs.filter fun e => decide (e.term.Has (e.term.l) (e.term.w))).length_le
    have two := hs.filter fun f => decide (f.term.Has e.term.l e.term.w)
    rw [one, List.filter_eq_self.2 fun f hf => ?_] at two
    · simpa using two.length_le
    · rcases List.mem_cons.1 hf with rfl | hf
      · exact decide_eq_true he
      · rw [List.mem_singleton.1 hf]; exact decide_eq_true he'
  refine ⟨nd, fun y => ?_⟩
  obtain ⟨i1, i2⟩ := d5 y
  change ∀ e, e ∈ (incidentS y r.val.1).val ↔ e ∈ r.val.1.entries ∧ e.term.l < y ∧ y ≤ e.term.w at i1
  have sub : (incidentS y r.val.1).val.Sublist r.val.1.entries := by
    rw [(incidentS_spec good y h1).1]; exact List.filter_sublist
  have nd' : ((incidentS y r.val.1).val.map fun e => hasSet e.term).Nodup := nd.sublist (sub.map _)
  have mem : ∀ t, t ∈ (incidentS y r.val.1).val.map (fun e => hasSet e.term) ↔ t ∈ Terms P a b p V xm xp ∧ Concerns t y := fun t => by
    rw [List.mem_map, d2]
    constructor
    · rintro ⟨e, he, rfl⟩
      obtain ⟨g1, g2⟩ := (i1 e).1 he
      exact ⟨⟨e, g1, rfl⟩, _, has_nonempty (good.entry e g1), g2⟩
    · rintro ⟨⟨e, he, rfl⟩, q, ⟨q1, q2, q3, q4, -⟩, q5, q6⟩
      exact ⟨e, (i1 e).2 ⟨he, q1.trans_lt q5, q6.trans q4⟩, rfl⟩
  refine ⟨mem, fun e he => (d3 e ((i1 e).1 he).1).2, nd', ?_, i2⟩
  obtain ⟨fin, -, near, -⟩ := lem_terms_c (P := P) (a := a) (b := b) (p := p) hV hL h1 ((Finset.card_le_card (Finset.filter_subset _ _)).trans_lt h2)
  have e1 : (incidentS y r.val.1).val.length = ((incidentS y r.val.1).val.map fun e => hasSet e.term).toFinset.card := by
    rw [List.toFinset_card_of_nodup nd', List.length_map]
  rw [e1, ← Set.ncard_coe_finset]
  refine (Set.ncard_le_ncard (fun t ht => ?_) (fin.subset fun t h => h.1)).trans (near y)
  obtain ⟨g1, q, hq, g2, g3⟩ := (mem t).1 (List.mem_toFinset.1 ht)
  exact ⟨g1, q, hq, q, hq, g2.le, g3⟩

end E
end RangeLIS.PaperText
