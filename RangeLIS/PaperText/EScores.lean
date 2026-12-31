import RangeLIS.PaperText.EDefs

/-!
# `E*.lean`, part 2: the scores `ch` of the text and `WaveLIS.score` of the library; the facts of a section of an earlier version of the text that part "below" uses

`ch_eq_score`: for a finite set `P` with at most one point in a slot and any list `X` of its points by slots, `ch P u v = WaveLIS.score X u v`. No coordinate is changed.
From it: `ch_join` (concatenation of chains), `ch_monge` (`lem:cut-monge`), `ch_erase` (one point changes a score by 0 or 1), `ch_box` (what `lem:one-point` gives for `eq:mask`),
`ch_gain` (a pair whose score changes has the point between its two vertices).
-/

set_option autoImplicit false

namespace RangeLIS.PaperText
namespace E

open WaveLIS (Sorted score NW Fits)

/-! ### Chains as finite sets -/

theorem exists_chain (P : Finset Pt) (u v : Pt) : ∃ C : Finset Pt, C ⊆ P ∧ IsCh C ∧ (∀ c ∈ C, SLt u c ∧ c ≤ v) ∧ C.card = ch P u v := by
  classical
  have ne : (((P.filter fun c => SLt u c ∧ c ≤ v).powerset).filter IsCh).Nonempty :=
    ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset _, fun c hc => absurd hc (Finset.notMem_empty c)⟩⟩
  obtain ⟨C, hC, e⟩ := Finset.exists_mem_eq_sup _ ne Finset.card
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hC
  have h1 := Finset.mem_powerset.1 h1
  exact ⟨C, fun c hc => (Finset.mem_filter.1 (h1 hc)).1, h2, fun c hc => (Finset.mem_filter.1 (h1 hc)).2, e.symm⟩

theorem card_le_ch {P C : Finset Pt} {u v : Pt} (h : C ⊆ P) (hC : IsCh C) (hb : ∀ c ∈ C, SLt u c ∧ c ≤ v) : C.card ≤ ch P u v := by
  classical
  have m : C ∈ ((P.filter fun c => SLt u c ∧ c ≤ v).powerset).filter IsCh :=
    Finset.mem_filter.2 ⟨Finset.mem_powerset.2 fun c hc => Finset.mem_filter.2 ⟨h hc, hb c hc⟩, hC⟩
  exact Finset.le_sup (f := Finset.card) m

theorem ch_mono {P Q : Finset Pt} {u u' v v' : Pt} (hPQ : ∀ c ∈ P, SLt u c → c ≤ v → c ∈ Q ∧ SLt u' c ∧ c ≤ v') : ch P u v ≤ ch Q u' v' := by
  obtain ⟨C, h1, h2, h3, e⟩ := exists_chain P u v
  rw [← e]
  exact card_le_ch (fun c hc => (hPQ c (h1 hc) (h3 c hc).1 (h3 c hc).2).1) h2 fun c hc => (hPQ c (h1 hc) (h3 c hc).1 (h3 c hc).2).2

theorem ch_congr {P Q : Finset Pt} {u u' v v' : Pt} (h : ∀ c, (c ∈ P ∧ SLt u c ∧ c ≤ v) ↔ (c ∈ Q ∧ SLt u' c ∧ c ≤ v')) : ch P u v = ch Q u' v' :=
  le_antisymm (ch_mono fun c h1 h2 h3 => (h c).1 ⟨h1, h2, h3⟩) (ch_mono fun c h1 h2 h3 => (h c).2 ⟨h1, h2, h3⟩)

/-! ### The list of the library -/

theorem OnePer.sub {P Q : Finset Pt} (h : OnePer P) (hQ : Q ⊆ P) : OnePer Q := fun c hc d hd e => h c (hQ hc) d (hQ hd) e

theorem OnePer.erase {P : Finset Pt} (h : OnePer P) (c : Pt) : OnePer (P.erase c) := h.sub (Finset.erase_subset c P)

/-- the points by slots -/
theorem exists_list {P : Finset Pt} (hP : OnePer P) : ∃ X : List Pt, Sorted X ∧ ∀ c, c ∈ X ↔ c ∈ P := by
  classical
  induction P using Finset.induction_on_max_value (fun c : Pt => c.1) with
  | empty => exact ⟨[], List.Pairwise.nil, fun c => by simp⟩
  | insert a s ha hm ih =>
    obtain ⟨X, h1, h2⟩ := ih (hP.sub (Finset.subset_insert a s))
    refine ⟨X ++ [a], ?_, fun c => by simp [h2, or_comm]⟩
    refine List.pairwise_append.2 ⟨h1, List.pairwise_singleton _ _, fun c hc d hd => ?_⟩
    rw [List.mem_singleton.1 hd]
    have hc := (h2 c).1 hc
    refine lt_of_le_of_ne (hm c hc) fun e => ha ?_
    rw [← hP c (Finset.mem_insert_of_mem hc) a (Finset.mem_insert_self a s) (Or.inl e)]
    exact hc

theorem sorted_nodup {X : List Pt} (h : Sorted X) : X.Nodup := h.imp fun {_ _} lt e => lt.ne (congrArg Prod.fst e)

/-- **The scores of the text are those of the library.** -/
theorem ch_eq_score {P : Finset Pt} {X : List Pt} (hX : Sorted X) (hm : ∀ c, c ∈ X ↔ c ∈ P) (hP : OnePer P) (u v : Pt) : (ch P u v : ℤ) = score X u v := by
  classical
  apply le_antisymm
  · obtain ⟨C, h1, h2, h3, e⟩ := exists_chain P u v
    obtain ⟨L, l1, l2⟩ := exists_list (hP.sub h1)
    have card : L.length = C.card := by
      rw [← List.toFinset_card_of_nodup (sorted_nodup l1)]
      exact congrArg _ (Finset.ext fun c => by simp [l2])
    rw [← e, ← card]
    refine WaveLIS.fits_le hX ⟨?_, fun z hz => ?_⟩
    · refine List.Pairwise.imp_of_mem (fun {a b} ha hb hab => ?_) l1
      rcases h2 a ((l2 a).1 ha) b ((l2 b).1 hb) (fun e => hab.ne (congrArg Prod.fst e)) with h | h
      · exact h
      · exact absurd h.1 (not_lt.2 hab.le)
    · have hz := (l2 z).1 hz
      exact ⟨(hm z).2 (h1 hz), (h3 z hz).1, (h3 z hz).2⟩
  · obtain ⟨L, hL, e⟩ := WaveLIS.realize hX u v
    have nd : L.Nodup := sorted_nodup (hL.1.imp fun h => h.1)
    rw [e, ← List.toFinset_card_of_nodup nd]
    refine Int.ofNat_le.2 (card_le_ch (fun c hc => (hm c).1 (hL.2 c (List.mem_toFinset.1 hc)).1) (fun c hc d hd ne => ?_) fun c hc => (hL.2 c (List.mem_toFinset.1 hc)).2)
    rcases DynLIS.pairwise_total hL.1 (List.mem_toFinset.1 hc) (List.mem_toFinset.1 hd) with h | h | h
    · exact absurd h ne
    · exact Or.inl h
    · exact Or.inr h

theorem erase_list {P : Finset Pt} {X : List Pt} (hX : Sorted X) (hm : ∀ c, c ∈ X ↔ c ∈ P) (cs : Pt) : ∀ c, c ∈ X.erase cs ↔ c ∈ P.erase cs := fun c => by
  rw [(sorted_nodup hX).mem_erase_iff, Finset.mem_erase, hm]

/-! ### The facts -/

/-- A chain up to `w` and a chain from `w` on form a chain. -/
theorem ch_join {P : Finset Pt} (hP : OnePer P) {u w v : Pt} (h1 : u ≤ w) (h2 : w ≤ v) : ch P u w + ch P w v ≤ ch P u v := by
  obtain ⟨X, hX, hm⟩ := exists_list hP
  have h := WaveLIS.score_join hX h1 h2
  rw [← ch_eq_score hX hm hP, ← ch_eq_score hX hm hP, ← ch_eq_score hX hm hP] at h
  exact_mod_cast h

/-- `lem:cut-monge`. -/
theorem ch_monge {P : Finset Pt} (hP : OnePer P) {u u' v v' : Pt} (h1 : u'.1 ≤ u.1) (h2 : u.2 ≤ u'.2) (h3 : v'.1 ≤ v.1) (h4 : v.2 ≤ v'.2) (h5 : u' ≤ v) (h6 : u ≤ v') :
    (u ≤ v ∧ u' ≤ v') ∧ ch P u v' + ch P u' v ≤ ch P u v + ch P u' v' := by
  obtain ⟨X, hX, hm⟩ := exists_list hP
  obtain ⟨a, b, h⟩ := WaveLIS.grid_monge (p := u) (u := u') (q := v) (v := v') hX ⟨h1, h2⟩ ⟨h3, h4⟩ h6 h5
  rw [← ch_eq_score hX hm hP, ← ch_eq_score hX hm hP, ← ch_eq_score hX hm hP, ← ch_eq_score hX hm hP] at h
  exact ⟨⟨a, b⟩, by exact_mod_cast h⟩

/-- One point more changes a score by 0 or 1. -/
theorem ch_erase {P : Finset Pt} (hP : OnePer P) (cs u v : Pt) : ch (P.erase cs) u v ≤ ch P u v ∧ ch P u v ≤ ch (P.erase cs) u v + 1 := by
  obtain ⟨X, hX, hm⟩ := exists_list hP
  have h1 := WaveLIS.score_erase_le hX cs u v
  have h2 := WaveLIS.score_erase_unit hX cs u v
  rw [← ch_eq_score hX hm hP, ← ch_eq_score (WaveLIS.sorted_erase hX cs) (erase_list hX hm cs) (hP.erase cs)] at h1 h2
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

theorem changed_iff {P : Finset Pt} (hP : OnePer P) {X : List Pt} (hX : Sorted X) (hm : ∀ c, c ∈ X ↔ c ∈ P) (cs u v : Pt) :
    WaveLIS.Changed X cs u v ↔ ch (P.erase cs) u v < ch P u v := by
  rw [WaveLIS.Changed, ← ch_eq_score hX hm hP, ← ch_eq_score (WaveLIS.sorted_erase hX cs) (erase_list hX hm cs) (hP.erase cs)]
  exact Int.ofNat_lt

/-- "A pair whose score changes has `c*` between its two vertices." -/
theorem ch_gain {P : Finset Pt} (hP : OnePer P) {cs u v : Pt} (h : ch (P.erase cs) u v < ch P u v) : SLt u cs ∧ cs ≤ v := by
  obtain ⟨X, hX, hm⟩ := exists_list hP
  exact WaveLIS.changed_dom hX ((changed_iff hP hX hm cs u v).2 h)

/-- Starts `u, p, u'` and ends `v, q, v'`, each from south-east to north-west: if `(u,v)` and `(u',v')` gain, then so does `(p,q)`. -/
theorem ch_box {P : Finset Pt} (hP : OnePer P) {cs u p u' v q v' : Pt} (h1 : ch (P.erase cs) u v < ch P u v) (h2 : ch (P.erase cs) u' v' < ch P u' v')
    (a1 : NW u p) (a2 : NW p u') (b1 : NW v q) (b2 : NW q v') : ch (P.erase cs) p q < ch P p q := by
  obtain ⟨X, hX, hm⟩ := exists_list hP
  exact (changed_iff hP hX hm cs p q).1
    (WaveLIS.point_box hX ((changed_iff hP hX hm cs u v).2 h1) ((changed_iff hP hX hm cs u' v').2 h2) a1 a2 b1 b2)

/-! ### `eq:offer`, `eq:route` -/

/-- **`eq:offer`**: "For a pivot `p` and a pair with `x ≤ p₂ ≤ z` let `ch((a,x),p) + ch(p,(b,z)) ≤ T(x,z)`". -/
theorem eq_offer {P : Finset Pt} (hP : OnePer P) {a b x z : ℤ} {p : Pt} (hp : a ≤ p.1 ∧ p.1 ≤ b) (hx : x ≤ p.2) (hz : p.2 ≤ z) :
    ch P (a, x) p + ch P p (b, z) ≤ ch P (a, x) (b, z) := ch_join hP ⟨hp.1, hx⟩ ⟨hp.2, hz⟩

/-- **`eq:route`**: "If a vertex `v` has `v₁ ≤ a`, then `ch(v,(b,z)) = max_{v₂ ≤ s ≤ z} (ch(v,(a,s)) + T(s,z))` for `z ≥ v₂`." -/
theorem eq_route {P : Finset Pt} (hP : OnePer P) {a b z : ℤ} {v : Pt} (hv : v.1 ≤ a) (hab : a ≤ b) (hz : v.2 ≤ z) :
    IsGreatest {k | ∃ s, v.2 ≤ s ∧ s ≤ z ∧ k = ch P v (a, s) + ch P (a, s) (b, z)} (ch P v (b, z)) := by
  constructor
  · obtain ⟨X, hX, hm⟩ := exists_list hP
    obtain ⟨C, hC, e⟩ := WaveLIS.realize hX v (b, z)
    have h := WaveLIS.split_vertical hX hC e ⟨hv.trans hab, hz⟩ a hv hab
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨(WaveLIS.witness C v a).2, h1.2, h2.2, ?_⟩
    have e1 : WaveLIS.witness C v a = (a, (WaveLIS.witness C v a).2) := rfl
    rw [e1, ← ch_eq_score hX hm hP, ← ch_eq_score hX hm hP, ← ch_eq_score hX hm hP] at h3
    exact_mod_cast h3
  · rintro k ⟨s, h1, h2, rfl⟩
    exact ch_join hP ⟨hv, h1⟩ ⟨hab, h2⟩

end E
end RangeLIS.PaperText
