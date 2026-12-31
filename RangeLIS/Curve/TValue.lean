import RangeLIS.Curve.TTouched

/-!
# T5: the sum over the two lists is the change, and the sums of the counts

**Paper:** `lem:dates`.

`lost_eq`: the full lives, and for the partial lives their touched terms.
`inside_le`, `used_le`: "The first partial domains are disjoint among themselves at `u`, the last among themselves at `t`.  Thus each class charges the original length at most once."
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps
open RangeLIS.BelowHalf.Meet (Mat)

variable {G : History} {w κ φ n : ℕ} {P : Term → ℕ} {Q : Services} {u t : ℕ}

/-- What `g` has changed in `(u, t]`. -/
noncomputable def gained (G : History) (u t : ℕ) (g : Gen) : Mat := fun x j => G.T (G.last g t) x j - G.T (g.first u) x j

/-! ### The value -/

open Classical in
/-- A pair of a touched life: its change is that of the one touched term that owns the pair, or zero. -/
theorem terms_sum (h : G.Good w) {s : ℕ} {g : Gen} (hs : s ∈ Finset.Ico u t) (hg : g ∈ G.V s) (S : Finset Term) (hS : ∀ C, C ∈ S ↔ Seen G u t g C) {x j : ℤ} (hxj : x ≤ j) :
    ∑ C ∈ S, cropped C.dom (gained G u t g) x j = cropped g.dom (gained G u t g) x j := by
  have hc := h.cut s g hg
  by_cases hb : g.dom.Has x j
  · obtain ⟨C, hC, ho⟩ := exists_of_countP_one (hc.one x j ⟨hb, hxj⟩)
    rw [decide_eq_true_eq] at ho
    have uniq : ∀ C' ∈ S, C' ≠ C → cropped C'.dom (gained G u t g) x j = 0 := by
      intro C' hC' hne
      rw [cropped, if_neg]
      intro hb'
      exact hne (eq_of_countP_one (hc.one x j ⟨hb, hxj⟩) ((hS C').1 hC').1 hC (by simpa using ⟨hb', hxj⟩) (by simpa using ho))
    by_cases hm : C ∈ S
    · rw [Finset.sum_eq_single_of_mem C hm uniq, cropped, cropped, if_pos ho.1, if_pos hb]
    · rw [Finset.sum_eq_zero fun C' hC' => uniq C' hC' fun e => hm (e ▸ hC'), cropped, if_pos hb, gained, ← h.piece hs hg x j]
      refine (Finset.sum_eq_zero fun r hr => ?_).symm
      split_ifs with hgr
      · rw [h.quiet r, sub_self]
        intro hq
        exact hm ((hS C).2 ⟨hC, r, hr, hgr, ho.1.sees hq.1 hq.2⟩)
      · rfl
  · rw [cropped, if_neg hb]
    refine Finset.sum_eq_zero fun C hC => ?_
    rw [cropped, if_neg]
    exact fun hb' => hb (hc.sub C ((hS C).1 hC).1 x j ⟨hb', hxj⟩).1

/-- **The change in the retired original regions is the sum over the two lists.** -/
theorem lost_eq (h : G.Good w) (hut : u ≤ t) {F : List Record} {J : List Touched}
    (hF : (∀ a ∈ F, a.1 ∈ G.lives u t ∧ u ≤ a.1.birth ∧ a.1 ∉ G.V t) ∧ (∀ g ∈ G.lives u t, u ≤ g.birth → g ∉ G.V t → ∃ a ∈ F, a.1 = g) ∧ (F.map Prod.fst).Nodup)
    (hJ : Listed G u t (PartOf G u t) J) {x j : ℤ} (hx : G.d ≤ x) (hxj : x ≤ j) (hj : j ≤ G.e) :
    G.lost u t x j = (F.map fun a => cropped a.1.dom (gained G u t a.1) x j).sum + (J.map fun q => cropped q.C.dom (gained G u t q.g) x j).sum := by
  classical
  obtain ⟨f1, f2, f3⟩ := hF
  -- the two lists as sets
  have eF : (F.map fun a => cropped a.1.dom (gained G u t a.1) x j).sum = ∑ g ∈ (F.map Prod.fst).toFinset, cropped g.dom (gained G u t g) x j := by
    rw [List.sum_toFinset _ f3, List.map_map]; rfl
  have nJ : (J.map fun q => (q.g, q.C)).Nodup := by
    refine List.Nodup.of_map (fun p : Gen × Term => p.2.name) ?_
    rw [List.map_map]; exact hJ.once
  have eJ : (J.map fun q => cropped q.C.dom (gained G u t q.g) x j).sum = ∑ p ∈ (J.map fun q => (q.g, q.C)).toFinset, cropped p.2.dom (gained G u t p.1) x j := by
    rw [List.sum_toFinset _ nJ, List.map_map]; rfl
  set L := (G.lives u t).filter fun g => ¬ (g ∈ G.V u ∧ g ∈ G.V t) with hL
  have hfull : (F.map Prod.fst).toFinset = L.filter fun g => u ≤ g.birth ∧ g ∉ G.V t := by
    ext g
    rw [List.mem_toFinset, List.mem_map, Finset.mem_filter, hL, Finset.mem_filter]
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨h1, h2, h3⟩ := f1 a ha
      exact ⟨⟨h1, fun h4 => h3 h4.2⟩, h2, h3⟩
    · rintro ⟨⟨h1, _⟩, h2, h3⟩
      obtain ⟨a, ha, rfl⟩ := f2 g h1 h2 h3
      exact ⟨a, ha, rfl⟩
  -- the other lives have a partial kind
  have hpart : ∀ g ∈ L, ¬ (u ≤ g.birth ∧ g ∉ G.V t) → ∃ b, PartOf G u t g b := by
    intro g hg hn
    rw [hL, Finset.mem_filter] at hg
    obtain ⟨s, hs, h1, _⟩ := History.Good.mem_lives.1 hg.1
    have hs' := Finset.mem_Ico.1 hs
    by_cases ht : g ∈ G.V t
    · refine ⟨false, ⟨s, hs, h1⟩, Or.inr ⟨rfl, ht, ?_⟩⟩
      by_contra hb
      exact hg.2 ⟨h.since ht (not_lt.1 hb) hut, ht⟩
    · exact ⟨true, ⟨s, hs, h1⟩, Or.inl ⟨rfl, ht, by by_contra hb; exact hn ⟨not_lt.1 hb, ht⟩⟩⟩
  have hmaps : ∀ p ∈ (J.map fun q => (q.g, q.C)).toFinset, p.1 ∈ L.filter fun g => ¬ (u ≤ g.birth ∧ g ∉ G.V t) := by
    intro p hp
    rw [List.mem_toFinset, List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    obtain ⟨h1, h2, s, hs, h3, h4⟩ := hJ.mem q hq
    rw [Finset.mem_filter, hL, Finset.mem_filter]
    refine ⟨⟨History.Good.mem_lives.2 ⟨s, hs, h3, Seen.sees h h3 h2 h4⟩, ?_⟩, ?_⟩
    · rcases h1.kind with a | a
      · exact fun h5 => a.2.1 h5.2
      · exact fun h5 => absurd (h.birth_le h5.1) (not_le.2 a.2.2)
    · rcases h1.kind with a | a
      · exact fun h5 => absurd h5.1 (not_le.2 a.2.2)
      · exact fun h5 => h5.2 a.2.1
  have hsum := h.sum_lost hut hx hxj hj
  rw [hsum, eF, eJ, hfull, ← hL, ← Finset.sum_filter_add_sum_filter_not L (fun g => u ≤ g.birth ∧ g ∉ G.V t)]
  congr 1
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun g hg => ?_
  rw [Finset.mem_filter] at hg
  obtain ⟨b, hb⟩ := hpart g hg.1 hg.2
  obtain ⟨s, hs, h1⟩ := hb.ex
  have hset : ∀ C, C ∈ ((J.map fun q => (q.g, q.C)).toFinset.filter fun p => p.1 = g).image Prod.snd ↔ Seen G u t g C := by
    intro C
    rw [Finset.mem_image]
    constructor
    · rintro ⟨p, hp, rfl⟩
      rw [Finset.mem_filter, List.mem_toFinset, List.mem_map] at hp
      obtain ⟨⟨q, hq, rfl⟩, rfl⟩ := hp
      exact (hJ.mem q hq).2
    · intro hC
      obtain ⟨q, hq, rfl, rfl⟩ := hJ.all g b C hb hC
      exact ⟨(q.g, q.C), Finset.mem_filter.2 ⟨List.mem_toFinset.2 (List.mem_map.2 ⟨q, hq, rfl⟩), rfl⟩, rfl⟩
  have := terms_sum h hs h1 _ hset hxj
  rw [Finset.sum_image] at this
  · exact (show _ = cropped g.dom (gained G u t g) x j from rfl).trans (this.symm.trans (Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.1 hp).2]))
  · intro p hp q hq e
    rw [Finset.mem_coe, Finset.mem_filter] at hp hq
    exact Prod.ext (hp.2.trans hq.2.symm) e

/-! ### The counts -/

/-- Domains of which no pair has two owners contain every proper box at most once. -/
theorem insides_sum {Ds : List Box} (hD : ∀ x j, Ds.countP (fun D => decide (D.Owns x j)) ≤ 1) : ∀ L : List Box, (∀ b ∈ L, b.Proper) → (Ds.map fun D => (insides D L).length).sum ≤ L.length
  | [], _ => by simp [insides]
  | b :: L, hL => by
    have ih := insides_sum hD L fun b' hb => hL b' (List.mem_cons_of_mem _ hb)
    have e : ∀ Es : List Box, (Es.map fun D => (insides D (b :: L)).length).sum = (Es.map fun D => (insides D L).length).sum + Es.countP fun D => decide (b.Within D) := by
      intro Es
      induction Es with
      | nil => simp
      | cons D Es ihE =>
        simp only [List.map_cons, List.sum_cons, ihE, List.countP_cons]
        have : (insides D (b :: L)).length = (insides D L).length + if decide (b.Within D) = true then 1 else 0 := by
          unfold insides; rw [List.filter_cons]; split_ifs <;> simp
        omega
    rw [e, List.length_cons]
    refine Nat.add_le_add ih (le_trans (List.countP_mono_left fun D _ hw => ?_) (hD b.r₁ b.c₁))
    rw [decide_eq_true_eq] at hw ⊢
    exact Box.Meets.proper_owns (hL b List.mem_cons_self) hw

/-- All terms of the generations of one date. -/
def History.terms (G : History) (s : ℕ) : List Term := (G.V s).flatMap Gen.terms

theorem terms_one (h : G.Good w) (s : ℕ) (x j : ℤ) : (G.terms s).countP (fun C => decide (C.dom.Owns x j)) ≤ 1 := by
  unfold History.terms
  rw [List.countP_flatMap]
  by_cases hr : G.d ≤ x ∧ x ≤ j ∧ j ≤ G.e
  · rw [← h.one_owner s hr.1 hr.2.1 hr.2.2]
    have : ∀ M : List Gen, (∀ g ∈ M, g ∈ G.V s) → (M.map fun g => g.terms.countP fun C => decide (C.dom.Owns x j)).sum = M.countP fun g => decide (g.dom.Owns x j) := by
      intro M hM
      induction M with
      | nil => simp
      | cons g M ih =>
        rw [List.map_cons, List.sum_cons, ih fun g' hg => hM g' (List.mem_cons_of_mem _ hg), List.countP_cons, Nat.add_comm]
        congr 1
        have hc := h.cut s g (hM g List.mem_cons_self)
        by_cases ho : g.dom.Owns x j
        · rw [hc.one x j ho]; simp [ho]
        · rw [List.countP_eq_zero.2]
          · simp [ho]
          · intro C hC; simpa using fun h1 => ho (hc.sub C hC x j h1)
    exact (this _ fun g hg => hg).le
  · refine le_trans (le_of_eq (List.sum_eq_zero fun y hy => ?_)) (Nat.zero_le 1)
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hy
    rw [Function.comp, List.countP_eq_zero]
    intro C hC
    simp only [decide_eq_true_eq]
    intro ho
    have := h.range hg ((h.cut s g hg).sub C hC x j ho).1
    exact hr ⟨this.1, ho.2, this.2⟩

/-- "The first partial domains are disjoint among themselves at `u`, the last among themselves at `t`": the terms of one date have disjoint domains, so the numbers of boxes inside them add up to at most the length of the list. -/
theorem inside_le (h : G.Good w) (s : ℕ) {L : List Box} (hL : ∀ b ∈ L, b.Proper) {Cs : List Term} (hn : Cs.Nodup) (hC : ∀ C ∈ Cs, C ∈ G.terms s) :
    (Cs.map fun C => (insides C.dom L).length).sum ≤ L.length := by
  refine (sum_subset_le hn hC _).trans ?_
  have := insides_sum (Ds := (G.terms s).map Term.dom) (fun x j => by rw [List.countP_map]; exact terms_one h s x j) L hL
  rwa [List.map_map] at this

/-- The allowances of the touched terms of one date. -/
theorem used_le (P : Term → ℕ) {s : ℕ} {Cs : List Term} (hn : Cs.Nodup) (hC : ∀ C ∈ Cs, ∃ g ∈ G.V s, C ∈ g.terms ∧ 0 < G.count C.dom u t) : (Cs.map P).sum ≤ G.used P u t s := by
  have : G.used P u t s = (((G.V s).flatMap fun g => g.terms.filter fun C => decide (0 < G.count C.dom u t)).map P).sum := by
    unfold History.used
    rw [List.map_flatMap, List.flatMap, List.sum_flatten, List.map_map]; rfl
  rw [this]
  refine sum_subset_le hn (fun C hc => ?_) P
  obtain ⟨g, hg, h1, h2⟩ := hC C hc
  exact List.mem_flatMap.2 ⟨g, hg, List.mem_filter.2 ⟨h1, by simpa using h2⟩⟩

/-- "Each event is in only logarithmically many generations, and in polylogarithmically many terms, irrespective of how many new empty branches a split created." -/
theorem seen_sum (h : G.Good w) {J : List Touched} {K : Gen → Bool → Prop} (hJ : Listed G u t K J) :
    (J.map fun q => G.count q.C.dom (q.g.first u) (G.last q.g t)).sum ≤ (t - u) * G.levels * w := by
  classical
  have e : ∀ q ∈ J, G.count q.C.dom (q.g.first u) (G.last q.g t) = ∑ r ∈ Finset.Ico u t, if q.g ∈ G.V r ∧ q.C.dom.Sees (G.y (r + 1)) then 1 else 0 := by
    intro q hq
    obtain ⟨_, _, s, hs, h1, _⟩ := hJ.mem q hq
    rw [G.count_eq, Finset.card_filter, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    congr 1
    ext r
    simp only [Finset.mem_filter]
    rw [← h.active_iff hs h1 r]; tauto
  rw [List.map_congr_left e]
  have swap : ∀ M : List Touched, (M.map fun q => ∑ r ∈ Finset.Ico u t, if q.g ∈ G.V r ∧ q.C.dom.Sees (G.y (r + 1)) then 1 else 0).sum =
      ∑ r ∈ Finset.Ico u t, M.countP fun q => decide (q.g ∈ G.V r ∧ q.C.dom.Sees (G.y (r + 1))) := by
    intro M
    induction M with
    | nil => simp
    | cons q M ih => rw [List.map_cons, List.sum_cons, ih, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun r _ => by rw [List.countP_cons, Nat.add_comm]; simp only [decide_eq_true_eq]
  rw [swap]
  calc _ ≤ ∑ _r ∈ Finset.Ico u t, G.levels * w := Finset.sum_le_sum fun r _ => ?_
    _ = (t - u) * G.levels * w := by simp [Nat.mul_assoc]
  have hlen : (((G.V r).filter fun g => decide (g.dom.Sees (G.y (r + 1)))).flatMap fun g => g.terms.filter fun C => decide (C.dom.Sees (G.y (r + 1)))).length ≤ G.levels * w := by
    rw [List.length_flatMap]
    refine (sum_map_const_le (B := w) fun g hg => ?_).trans (Nat.mul_le_mul_right _ ?_)
    · rw [← List.countP_eq_length_filter]; exact (h.cut r g (List.mem_filter.1 hg).1).few _
    · rw [← List.countP_eq_length_filter]; exact h.path_length r _
  refine le_trans ?_ hlen
  rw [List.countP_eq_length_filter, ← List.length_map (f := fun q : Touched => q.C)]
  refine (List.subperm_of_subset ?_ fun C hC => ?_).length_le
  · refine List.Nodup.of_map Term.name ?_
    rw [List.map_map]
    exact hJ.once.sublist (List.filter_sublist.map _)
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hC
    rw [List.mem_filter, decide_eq_true_eq] at hq
    have hs := (hJ.mem q hq.1).2.1
    exact List.mem_flatMap.2 ⟨q.g, List.mem_filter.2 ⟨hq.2.1, by simpa using Seen.sees h hq.2.1 hs hq.2.2⟩, List.mem_filter.2 ⟨hs, by simpa using hq.2.2⟩⟩

end RangeLIS.Curve
