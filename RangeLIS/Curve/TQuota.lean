import RangeLIS.Curve.TQuotaAux

/-!
# The quotas and their payment (D2 and D6, (11)): definitions and statements

**Paper:** `def:group`, `lem:regions`, `lem:setup`.

A `History` of T4 with the rule of D2 for its quotas.  Every generation that closes has seen its whole quota of events, in its own span and after its own birth.  So the quotas of the closed generations are at most `t · levels` at **every** date `t`, and they pay for what was built.

| text | here |
|---|---|
| D2, "At the birth of a physical group take the current distinct heights as **records**.  Whenever a point first appears at a further height in the group add that height as a record.  Retain all records" | `Ruled.grow`, `Ruled.add`: `rec s` is the set of records at the date `s` |
| D2, "use the count `p` of records in `(l, h]`" | `held (rec s) b` |
| D2, "If `p ≤ S²`, start a small triangle B4 for `Q_s` local events" | `Ruled.small`, `quota` |
| D2, "If `p > S²`, start the crossing only with `y = p/S² > 1` and local quota `Q = ⌊S y⌋`" | `Ruled.large`, `quota`: `⌊p / S⌋` |
| D2, "At this quota retire it and apply the same rule with its new count" | `Ruled.open`, `Ruled.full`, with `History.Good.turn` |
| D2, "At each dyadic depth the record sets are disjoint" | `held_sum_le` |
| D2, "Small triangles … count `≲ 1 + m⁺/S²`, since internal nodes on any one level have more than `S²` records each" | `regions_le` |
| D6, "The completed quota pays …"; "This is a prefix estimate even when no events reach a quota before an ancestor closes" | `quota_paid`, for every `t` |
| (11), (34), B4–B5: the price of a birth and of a retirement | `Prices`: `≤ a (S + p)`, with `p` the records at that date |
| D6, "On renewing a large crossing its new record count is at most `S² y + S y` … The completed quota `⌊S y⌋` pays (11) and (34) for the ending and replacing structures" | `renew_large` |
| D6, "A renewing small triangle has at most `S² + Q_s` records.  A replacement or a first split, including its whole new vertical subtree, costs `≲ S²` … The completed quota `Q_s` pays this with logarithmic overhead" | `renew_small` |
| (33) for births and retirements, "over **every** prefix of the group's subsequent life" | `quota_total` |
| D6, "Adoptions and openings after birth are charged only on **complete** periods" | `periods_paid` |
| (33), "Thus `U_h ≤ L^{O(1)}(S + U_{h-1})`" | `height_step`; for all `h`: `height_all` |

**Hypotheses that are visible here.**  (a) `Prices`: the actual points of a span at a date are at most its records then ("current points are a subset of the records by height"); pivots and layers are inside `a`; `N` names in a small layer cost `N ≤ S` for each layer, which is the summand `S`.  (b) `inner`: what is spent in a life between its birth and its end: incident updates, complete periods, horizontal children.
**Not here.**  Private calls ("paid by that call"), the ratios of the children (26), (27), and which old solver is readable when deadlines coincide.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

/-! ### The rule of D2 -/

/-- "the count `p` of records in `(l, h]`" for the region `b`. -/
def held (R : Finset ℤ) (b : Box) : ℕ := (R.filter fun r => b.Sees r).card

/-- The region is a triangle `tri l h` and not a crossing. -/
def Box.Small (b : Box) : Prop := b.r₁ = b.c₁

instance (b : Box) : Decidable b.Small := by unfold Box.Small; infer_instance

/-- The local quota: `Q_s` for a small triangle, `⌊S y⌋ = ⌊p / S⌋` for a crossing with `p = S² y` records at its birth. -/
def quota (S Qs : ℕ) (rec : ℕ → Finset ℤ) (g : Gen) : ℕ := if g.dom.Small then Qs else held (rec g.birth) g.dom / S

/-- **The rule of D2** for the generations of the group, on top of T4. -/
structure Ruled (G : History) (S Qs : ℕ) (rec : ℕ → Finset ℤ) : Prop where
  pos : 1 ≤ S ∧ 1 ≤ Qs
  grow : ∀ s, rec s ⊆ rec (s + 1)
  /-- "At most one new record arises at an incident event." -/
  add : ∀ s, rec (s + 1) ⊆ insert (G.y (s + 1)) (rec s)
  small : ∀ s, ∀ g ∈ G.V s, g.dom.Small → held (rec g.birth) g.dom ≤ S ^ 2
  large : ∀ s, ∀ g ∈ G.V s, ¬ g.dom.Small → S ^ 2 < held (rec g.birth) g.dom
  /-- an active generation has not reached its quota -/
  «open» : ∀ s, ∀ g ∈ G.V s, G.count g.dom g.birth s < quota S Qs rec g
  /-- one that closes has reached it -/
  full : ∀ g v, G.Ends g v → quota S Qs rec g ≤ G.count g.dom g.birth v

/-- The prices of a birth, (34) and B5, and of a retirement, (11), at the date `v`. -/
structure Prices (G : History) (S a : ℕ) (rec : ℕ → Finset ℤ) (born : Gen → ℕ) (fin : Gen → ℕ → ℕ) : Prop where
  born : ∀ s, ∀ g ∈ G.V s, born g ≤ a * (S + held (rec g.birth) g.dom)
  fin : ∀ g v, G.Ends g v → fin g v ≤ a * (S + held (rec v) g.dom)

open Classical in
/-- All generations born by the date `t`. -/
noncomputable def History.made (G : History) (t : ℕ) : Finset Gen := (Finset.range (t + 1)).biUnion fun s => (G.V s).toFinset

open Classical in
/-- Those of them that have closed by `t`; the closing date of such a `g` is `G.last g t`. -/
noncomputable def History.closed (G : History) (t : ℕ) : Finset Gen := (G.made t).filter fun g => g ∉ G.V t

variable {G : History} {w S Qs a : ℕ} {rec : ℕ → Finset ℤ} {born : Gen → ℕ} {fin : Gen → ℕ → ℕ}

/-! ### Records on a tree -/

theorem held_le_card (R : Finset ℤ) (b : Box) : held R b ≤ R.card := Finset.card_filter_le _ _

/-- The records of all regions of a list, counted record by record. -/
theorem held_sum_eq (R : Finset ℤ) : ∀ L : List Box, (L.map (held R)).sum = ∑ r ∈ R, L.countP fun b => decide (b.Sees r)
  | [] => by simp
  | b :: L => by
    rw [List.map_cons, List.sum_cons, held_sum_eq R L, held, Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [List.countP_cons, add_comm]
    simp only [decide_eq_true_eq]

/-- One triangle more than crossings. -/
theorem Parts.length_eq {l h : ℤ} {L : List Box} (P : Parts l h L) : L.length = 2 * L.countP (fun b => decide (¬ b.Small)) + 1 := by
  induction P with
  | @leaf l h hlh =>
    have : (tri l h).Small := rfl
    simp [this]
  | @node l h A B hlh hA hB iA iB =>
    have hm := half_bounds hlh
    have : ¬ (cross l h).Small := by unfold Box.Small cross; dsimp only; omega
    rw [List.length_cons, List.length_append, List.countP_cons, List.countP_append, iA, iB, if_pos (by simpa using this)]
    omega

theorem countP_mul_le {f : Box → ℕ} {m : ℕ} {p : Box → Bool} : ∀ {L : List Box}, (∀ b ∈ L, p b = true → m ≤ f b) → L.countP p * m ≤ (L.map f).sum
  | [], _ => by simp
  | b :: L, h => by
    have ih := countP_mul_le (L := L) fun c hc => h c (List.mem_cons_of_mem _ hc)
    rw [List.countP_cons, List.map_cons, List.sum_cons, add_mul]
    by_cases hb : p b = true
    · rw [if_pos hb, one_mul]; have := h b List.mem_cons_self hb; omega
    · rw [if_neg hb, zero_mul]; omega

/-- "At each dyadic depth the record sets are disjoint": all regions of one tree together hold every record at most once for each level. -/
theorem held_sum_le {l h : ℤ} {L : List Box} (P : Parts l h L) (R : Finset ℤ) : (L.map (held R)).sum ≤ (Nat.clog 2 (h - l + 1).toNat + 1) * held R (tri l h) := by
  rw [held_sum_eq, held, Finset.card_filter, Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  by_cases hr : (tri l h).Sees r
  · rw [if_pos hr, mul_one]; exact (P.path r).trans (Nat.le_succ _)
  · rw [P.countP_far hr]; exact Nat.zero_le _

/-- Every crossing has more than `S²` records: then the tree has at most `1 + 2 · levels · p / S²` regions, triangles included. -/
theorem regions_le {l h : ℤ} {L : List Box} (P : Parts l h L) (R : Finset ℤ) (hS : 1 ≤ S) (hL : ∀ b ∈ L, ¬ b.Small → S ^ 2 < held R b) :
    L.length * S ^ 2 ≤ S ^ 2 + 2 * ((Nat.clog 2 (h - l + 1).toNat + 1) * held R (tri l h)) := by
  have h1 := countP_mul_le (f := held R) (m := S ^ 2) (p := fun b => decide (¬ b.Small)) (L := L) fun b hb hs => (hL b hb (of_decide_eq_true hs)).le
  have h2 := held_sum_le P R
  have h3 : L.length * S ^ 2 = 2 * (L.countP (fun b => decide (¬ b.Small)) * S ^ 2) + S ^ 2 := by rw [P.length_eq]; ring
  omega

/-- The records of a span grow by at most one with each event that the span sees. -/
theorem held_grow (h : Ruled G S Qs rec) (b : Box) {u t : ℕ} (hut : u ≤ t) : held (rec u) b ≤ held (rec t) b ∧ held (rec t) b ≤ held (rec u) b + G.count b u t := by
  induction t, hut using Nat.le_induction with
  | base => rw [G.count_self]; exact ⟨le_rfl, le_rfl⟩
  | succ t hut ih =>
    have h1 : held (rec t) b ≤ held (rec (t + 1)) b := Finset.card_le_card (Finset.filter_subset_filter _ (h.grow t))
    have h2 : held (rec (t + 1)) b ≤ held (rec t) b + if b.Sees (G.y (t + 1)) then 1 else 0 := by
      refine (Finset.card_le_card (Finset.filter_subset_filter _ (h.add t))).trans ?_
      rw [Finset.filter_insert]
      split_ifs
      · exact Finset.card_insert_le _ _
      · exact le_rfl
    rw [G.count_succ b hut]
    omega

/-! ### The payment -/

namespace History

theorem mem_made {t : ℕ} {g : Gen} : g ∈ G.made t ↔ ∃ s ≤ t, g ∈ G.V s := by
  classical
  unfold made
  simp only [Finset.mem_biUnion, Finset.mem_range, List.mem_toFinset, Nat.lt_succ_iff]

theorem mem_closed {t : ℕ} {g : Gen} : g ∈ G.closed t ↔ (∃ s ≤ t, g ∈ G.V s) ∧ g ∉ G.V t := by
  classical
  unfold closed
  rw [Finset.mem_filter, mem_made]

/-- A generation that has closed by `t` closed at the date `last g t`. -/
theorem Good.closed_ends (h : G.Good w) {t : ℕ} {g : Gen} (hg : g ∈ G.closed t) : G.Ends g (G.last g t) ∧ G.last g t ≤ t := by
  obtain ⟨⟨s, hs, h1⟩, h2⟩ := mem_closed.1 hg
  obtain ⟨v, he, _, hv⟩ := h.ends_exists hs h1 h2
  rw [h.last_ends he hv]
  exact ⟨he, hv⟩

/-- Every event that a generation has seen by `t` belongs to its life in `(0, t]`. -/
theorem Good.made_lives (h : G.Good w) {t : ℕ} {g : Gen} (hg : g ∈ G.made t) (hc : 0 < G.count g.dom g.birth (G.last g t)) : g ∈ G.lives 0 t := by
  obtain ⟨r, hr, hs⟩ := G.count_pos.1 hc
  rw [Finset.mem_Ico] at hr
  obtain ⟨s, hst, h1⟩ := mem_made.1 hg
  by_cases ht : g ∈ G.V t
  · rw [last_active ht] at hr
    exact mem_lives.2 ⟨r, Finset.mem_Ico.2 ⟨Nat.zero_le _, hr.2⟩, h.since ht hr.1 hr.2.le, hs⟩
  · obtain ⟨he, hv⟩ := h.closed_ends (mem_closed.2 ⟨⟨s, hst, h1⟩, ht⟩)
    exact mem_lives.2 ⟨r, Finset.mem_Ico.2 ⟨Nat.zero_le _, hr.2.trans_le hv⟩, h.ends_in he hr.1 hr.2, hs⟩

/-- **Every event is counted by one generation on each level**: all events in all lives up to `t`. -/
theorem Good.count_total (h : G.Good w) (t : ℕ) : ∑ g ∈ G.made t, G.count g.dom g.birth (G.last g t) ≤ t * G.levels := by
  classical
  have h1 := (h.lives_events (u := 0) (t := t)).2
  have e : ∀ g : Gen, g.first 0 = g.birth := fun g => Nat.zero_max _
  simp only [e, Nat.sub_zero] at h1
  refine le_trans ?_ h1
  rw [← Finset.sum_filter_ne_zero]
  refine Finset.sum_le_sum_of_subset fun g hg => ?_
  rw [Finset.mem_filter] at hg
  exact h.made_lives hg.1 (Nat.pos_of_ne_zero hg.2)

end History

/-- **The quotas of all generations that have closed by `t` are at most `t · levels`, for every `t`.**  Every event is counted by the generations that saw it, one on each level. -/
theorem quota_paid (h : G.Good w) (hr : Ruled G S Qs rec) (t : ℕ) : ∑ g ∈ G.closed t, quota S Qs rec g ≤ t * G.levels := by
  classical
  refine le_trans (Finset.sum_le_sum fun g hg => hr.full g _ (h.closed_ends hg).1) (le_trans (Finset.sum_le_sum_of_subset ?_) (h.count_total t))
  exact Finset.filter_subset _ _

/-- At its closing date a generation has exactly met its quota: the event before did not reach it. -/
theorem Ruled.met (hr : Ruled G S Qs rec) {g : Gen} {v : ℕ} (h : G.Good w) (hg : G.Ends g v) : G.count g.dom g.birth v = quota S Qs rec g := by
  have h1 := hr.full g v hg
  have hb := h.ends_birth hg
  obtain ⟨s, rfl, h2, _⟩ := hg
  have h3 := hr.open s g h2
  rw [G.count_succ g.dom (by omega)] at h1 ⊢
  split_ifs at h1 ⊢ <;> omega

/-- The births at the date `v` on the regions of a tree with `k` levels and `p` records: at most `a (S + 3 k p)`. -/
theorem births_le (hr : Ruled G S Qs rec) (hp : Prices G S a rec born fin) {v k p : ℕ} {l h : ℤ} {R : List Gen} (P : Parts l h (R.map Gen.dom)) (hR : ∀ r ∈ R, r.birth = v ∧ r ∈ G.V v)
    (hk : Nat.clog 2 (h - l + 1).toNat + 1 ≤ k) (hh : held (rec v) (tri l h) ≤ p) : (R.map born).sum ≤ a * (S + 3 * (k * p)) := by
  have h1 := regions_le P (rec v) hr.pos.1 fun b hb hs => by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hb
    have := hr.large v g (hR g hg).2 hs
    rwa [(hR g hg).1] at this
  have h2 := held_sum_le P (rec v)
  have h3 : (Nat.clog 2 (h - l + 1).toNat + 1) * held (rec v) (tri l h) ≤ k * p := Nat.mul_le_mul hk hh
  have h4 : (R.map born).sum ≤ (R.map fun g => a * (S + held (rec v) g.dom)).sum := sum_map_le_sum_map fun g hg => by
    have := hp.born v g (hR g hg).2
    rwa [(hR g hg).1] at this
  have h5 : ∀ R : List Gen, (R.map fun g => a * (S + held (rec v) g.dom)).sum = a * (R.length * S + ((R.map Gen.dom).map (held (rec v))).sum) := by
    intro R
    induction R with
    | nil => simp
    | cons g R ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; ring
  rw [h5] at h4
  rw [List.length_map] at h1
  have h6 : R.length * S ≤ S + 2 * (k * p) := by
    have hS := hr.pos.1
    refine Nat.le_of_mul_le_mul_right (c := S) ?_ hS
    have : 2 * (k * p) ≤ 2 * (k * p) * S := Nat.le_mul_of_pos_right _ hS
    calc R.length * S * S = R.length * S ^ 2 := by ring
      _ ≤ S ^ 2 + 2 * (k * p) * S := by omega
      _ = _ := by ring
  exact h4.trans (Nat.mul_le_mul_left a (by omega))

/-- **Renewal of a crossing**: its retirement and the birth of its successor are paid by `8 a S` for each event of its quota. -/
theorem renew_large (h : G.Good w) (hr : Ruled G S Qs rec) (hp : Prices G S a rec born fin) {g : Gen} {v : ℕ} (hg : G.Ends g v) (hc : ¬ g.dom.Small) :
    fin g v + (((G.V v).filter fun g' => decide (g'.birth = v ∧ g'.dom.Within g.dom)).map born).sum ≤ 8 * a * S * quota S Qs rec g := by
  obtain ⟨R, hR, hb, e⟩ := h.successors hg
  rw [e]
  have hf := hp.fin g v hg
  have hgr := (held_grow hr g.dom (h.ends_birth hg).le).2
  rw [hr.met h hg] at hgr
  obtain ⟨s, rfl, h1, h2⟩ := hg
  have hlarge := hr.large s g h1 hc
  have hq : quota S Qs rec g = held (rec g.birth) g.dom / S := if_neg hc
  have hS := hr.pos.1
  have hR' : R.map Gen.dom = [g.dom] := by
    rcases (h.parts s).shape (List.mem_map_of_mem h1) with ⟨l', h', _, e'⟩ | ⟨l', h', hl, e'⟩
    · exact absurd (by rw [e']; rfl) hc
    · rw [e'] at hR ⊢; exact hR.cross hl
  obtain ⟨g', rfl, hd⟩ := List.map_eq_singleton_iff.1 hR'
  have hn := hp.born (s + 1) g' (hb g' List.mem_cons_self).2
  rw [(hb g' List.mem_cons_self).1, hd] at hn
  rw [List.map_singleton, List.sum_singleton]
  generalize held (rec (s + 1)) g.dom = p' at *
  generalize held (rec g.birth) g.dom = p at *
  generalize quota S Qs rec g = q at *
  have hSq : S ≤ q := by rw [hq, Nat.le_div_iff_mul_le hS]; nlinarith
  have hpq : p ≤ S * q + S := by
    have := Nat.lt_mul_div_succ p hS
    rw [← hq] at this; nlinarith
  have hqq : q ≤ S * q := Nat.le_mul_of_pos_left _ hS
  calc fin g (s + 1) + born g' ≤ 2 * a * (S + p') := by linarith
    _ ≤ 2 * a * (4 * (S * q)) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

/-- **Renewal or split of a triangle**, "including its whole new vertical subtree": paid by `8 a · levels · (S + S² / Q_s + 1)` for each event of its quota. -/
theorem renew_small (h : G.Good w) (hr : Ruled G S Qs rec) (hp : Prices G S a rec born fin) {g : Gen} {v : ℕ} (hg : G.Ends g v) (hc : g.dom.Small) :
    fin g v + (((G.V v).filter fun g' => decide (g'.birth = v ∧ g'.dom.Within g.dom)).map born).sum ≤ 8 * a * G.levels * (S + S ^ 2 / Qs + 1) * quota S Qs rec g := by
  obtain ⟨R, hR, hb, e⟩ := h.successors hg
  rw [e]
  have hf := hp.fin g v hg
  have hgr := (held_grow hr g.dom (h.ends_birth hg).le).2
  rw [hr.met h hg] at hgr
  obtain ⟨s, rfl, h1, h2⟩ := hg
  have hsmall := hr.small s g h1 hc
  have hq : quota S Qs rec g = Qs := if_pos hc
  rw [hq] at hgr ⊢
  obtain ⟨hS, hQ⟩ := hr.pos
  obtain ⟨l', h', hl, e'⟩ : ∃ l' h', l' ≤ h' ∧ g.dom = tri l' h' := by
    rcases (h.parts s).shape (List.mem_map_of_mem h1) with k | ⟨l', h', hl, e'⟩
    · exact k
    · have hm := half_bounds hl
      rw [e'] at hc; unfold Box.Small cross at hc; dsimp only at hc; omega
  have hw := (h.proper h1).2
  rw [e'] at hR hw hgr hf hsmall
  have hB := births_le hr hp (hR.tri hl) hb (tri_levels hw) le_rfl
  change (R.map born).sum ≤ a * (S + 3 * (G.levels * _)) at hB
  have hL : 1 ≤ G.levels := Nat.succ_pos _
  generalize held (rec (s + 1)) (tri l' h') = p' at *
  generalize held (rec g.birth) (tri l' h') = p at *
  generalize G.levels = k at *
  have hd : S ^ 2 < Qs * (S ^ 2 / Qs + 1) := Nat.lt_mul_div_succ _ hQ
  have hSQ : S + Qs ≤ S * Qs + 1 := by
    obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le hS
    obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le hQ
    ring_nf; nlinarith [Nat.zero_le (x * y)]
  have hB' : S + p' ≤ (S + S ^ 2 / Qs + 1) * Qs := by nlinarith
  generalize (S + S ^ 2 / Qs + 1) = K at *
  have h3 : k * p' ≤ k * (K * Qs) := Nat.mul_le_mul_left _ (by omega)
  have h4 : K * Qs ≤ k * (K * Qs) := Nat.le_mul_of_pos_left _ hL
  calc _ ≤ a * (S + p') + a * (S + 3 * (k * p')) := Nat.add_le_add hf hB
    _ = a * (S + p' + (S + 3 * (k * p'))) := by ring
    _ ≤ a * (8 * (k * (K * Qs))) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

/-- The price of an event for births and retirements. -/
def rate (G : History) (S Qs a : ℕ) : ℕ := 8 * a * G.levels ^ 2 * (S + S ^ 2 / Qs + 1)

/-- **(33) for births and retirements, at every date `t`**: the initial partition costs `≲ m + S` for `m` initial records, and all births and retirements in the first `t` events cost at most `rate` for each event. -/
theorem quota_total (h : G.Good w) (hr : Ruled G S Qs rec) (hp : Prices G S a rec born fin) (t : ℕ) :
    ∑ g ∈ G.made t, born g + ∑ g ∈ G.closed t, fin g (G.last g t) ≤ 8 * a * G.levels * ((rec 0).card + S) + rate G S Qs a * t := by
  classical
  set suc : Gen → List Gen := fun g => (G.V (G.last g t)).filter fun g' => decide (g'.birth = G.last g t ∧ g'.dom.Within g.dom) with hsuc
  have hL : 1 ≤ G.levels := Nat.succ_pos _
  have hsub : G.made t ⊆ (G.V 0).toFinset ∪ (G.closed t).biUnion fun g => (suc g).toFinset := by
    intro g' hg'
    obtain ⟨s, hs, h1⟩ := History.mem_made.1 hg'
    have hb := h.birth_le h1
    rw [Finset.mem_union]
    rcases Nat.eq_zero_or_pos g'.birth with h0 | h0
    · exact Or.inl (List.mem_toFinset.2 (h.since h1 h0.le (Nat.zero_le _)))
    · obtain ⟨g, he, hw⟩ := h.source h1 h0
      refine Or.inr (Finset.mem_biUnion.2 ⟨g, ?_, ?_⟩)
      · refine History.mem_closed.2 ⟨?_, h.ends_out he (hb.trans hs)⟩
        obtain ⟨r, hr', h2, _⟩ := he
        exact ⟨r, by omega, h2⟩
      · rw [List.mem_toFinset, hsuc]
        dsimp only
        rw [h.last_ends he (hb.trans hs), List.mem_filter]
        exact ⟨h.since h1 le_rfl hb, decide_eq_true ⟨rfl, hw⟩⟩
  have h1 : ∑ g ∈ G.made t, born g ≤ ((G.V 0).map born).sum + ∑ g ∈ G.closed t, ((suc g).map born).sum := by
    refine (Finset.sum_le_sum_of_subset hsub).trans ?_
    have e1 := Finset.sum_union_inter (s₁ := (G.V 0).toFinset) (s₂ := (G.closed t).biUnion fun g => (suc g).toFinset) (f := born)
    have e2 := sum_toFinset_le born (G.V 0)
    have e3 := sum_biUnion_le_sum (G.closed t) (fun g => (suc g).toFinset) born
    have e4 : ∑ g ∈ G.closed t, ∑ x ∈ (suc g).toFinset, born x ≤ ∑ g ∈ G.closed t, ((suc g).map born).sum := Finset.sum_le_sum fun g _ => sum_toFinset_le born (suc g)
    omega
  have h2 : ((G.V 0).map born).sum ≤ 8 * a * G.levels * ((rec 0).card + S) := by
    have hB := births_le hr hp h.start (fun r hr' => ⟨h.born r hr', hr'⟩) le_rfl (held_le_card (rec 0) _)
    change _ ≤ a * (S + 3 * (G.levels * (rec 0).card)) at hB
    have : S ≤ G.levels * S := Nat.le_mul_of_pos_left _ hL
    calc _ ≤ _ := hB
      _ ≤ a * (8 * (G.levels * (rec 0).card + G.levels * S)) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have h3 : ∀ g ∈ G.closed t, ((suc g).map born).sum + fin g (G.last g t) ≤ 8 * a * G.levels * (S + S ^ 2 / Qs + 1) * quota S Qs rec g := by
    intro g hg
    have he := (h.closed_ends hg).1
    rw [add_comm]
    by_cases hc : g.dom.Small
    · exact renew_small h hr hp he hc
    · refine (renew_large h hr hp he hc).trans (Nat.mul_le_mul_right _ ?_)
      calc 8 * a * S ≤ 8 * a * (G.levels * (S + S ^ 2 / Qs + 1)) := Nat.mul_le_mul_left _ (by nlinarith [Nat.zero_le (S ^ 2 / Qs)])
        _ = _ := by ring
  have h4 := Finset.sum_le_sum h3
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h4
  have h5 : 8 * a * G.levels * (S + S ^ 2 / Qs + 1) * ∑ g ∈ G.closed t, quota S Qs rec g ≤ rate G S Qs a * t :=
    calc _ ≤ 8 * a * G.levels * (S + S ^ 2 / Qs + 1) * (t * G.levels) := Nat.mul_le_mul_left _ (quota_paid h hr t)
      _ = _ := by unfold rate; ring
  omega

/-! ### Inner periods and the height of the hierarchy -/

/-- "Adoptions and openings after birth are charged only on **complete** periods": of `H` events each, at the price `A ≤ ρ H`. -/
theorem periods_paid {A H ρ : ℕ} (hA : A ≤ ρ * H) (c : ℕ) : c / H * A ≤ ρ * c := by
  calc c / H * A ≤ c / H * (ρ * H) := Nat.mul_le_mul_left _ hA
    _ = ρ * (c / H * H) := by ring
    _ ≤ ρ * c := Nat.mul_le_mul_left _ (Nat.div_mul_le_self c H)

/-- What is spent inside the life of `g` after `c` events of its span: `δ` for each event itself; the complete periods of the two kinds, adoptions (`false`) and openings (`true`), each at the price `A` for `H` events; and `U` for each event at each of the horizontal child groups `ch`, of which the group `i` has had `hits i` events. -/
structure Inner (δ ρ U M : ℕ) (c spent : ℕ) : Prop where
  ex : ∃ (A H : Bool → ℕ) (ch : ℕ) (hits : Fin ch → ℕ), (∀ e, A e ≤ ρ * H e) ∧ ∑ i, hits i ≤ M * c ∧ spent ≤ δ * c + ∑ e, c / H e * A e + ∑ i, U * hits i

/-- **One step in the height**: `U` is the price of an event in a child group, whose first price `I_{h-1}` is contained in `born`.  All work of the group in its first `t` events is at most its first price and `rate + levels (δ + 2 ρ + M U)` for each event.  With `δ, ρ, S² / Q_s ≲ S` and `M ≲ 1` this is `U_h ≤ L^{O(1)} (S + U_{h-1})`. -/
theorem height_step (h : G.Good w) (hr : Ruled G S Qs rec) (hp : Prices G S a rec born fin) {δ ρ U M : ℕ} {spent : Gen → ℕ → ℕ}
    (hi : ∀ t, ∀ g ∈ G.made t, Inner δ ρ U M (G.count g.dom g.birth (G.last g t)) (spent g t)) (t : ℕ) :
    ∑ g ∈ G.made t, (born g + spent g t) + ∑ g ∈ G.closed t, fin g (G.last g t) ≤
      8 * a * G.levels * ((rec 0).card + S) + (rate G S Qs a + G.levels * (δ + 2 * ρ + M * U)) * t := by
  have h1 : ∀ g ∈ G.made t, spent g t ≤ (δ + 2 * ρ + M * U) * G.count g.dom g.birth (G.last g t) := by
    intro g hg
    obtain ⟨A, H, ch, hits, hA, hh, hs⟩ := (hi t g hg).ex
    generalize G.count g.dom g.birth (G.last g t) = c at *
    have h2 : ∑ e, c / H e * A e ≤ 2 * (ρ * c) := by
      rw [Fintype.sum_bool]
      have := periods_paid (hA true) c
      have := periods_paid (hA false) c
      omega
    have h3 : ∑ i, U * hits i ≤ U * (M * c) := by rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left _ hh
    calc spent g t ≤ δ * c + 2 * (ρ * c) + U * (M * c) := by omega
      _ = _ := by ring
  have h2 := Finset.sum_le_sum h1
  rw [← Finset.mul_sum] at h2
  have h3 := h2.trans (Nat.mul_le_mul_left _ (h.count_total t))
  have h4 := quota_total h hr hp t
  rw [Finset.sum_add_distrib]
  calc _ = (∑ g ∈ G.made t, born g + ∑ g ∈ G.closed t, fin g (G.last g t)) + ∑ g ∈ G.made t, spent g t := by ring
    _ ≤ (8 * a * G.levels * ((rec 0).card + S) + rate G S Qs a * t) + (δ + 2 * ρ + M * U) * (t * G.levels) := Nat.add_le_add h4 h3
    _ = _ := by ring

/-- The recurrence for a fixed number of heights. -/
theorem height_all {U : ℕ → ℕ} {B : ℕ} (hB : 1 ≤ B) (h : ∀ i, U (i + 1) ≤ B * (S + U i)) (i : ℕ) : U i ≤ (2 * B) ^ i * (S + U 0) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h1 : 1 ≤ (2 * B) ^ i := Nat.one_le_pow _ _ (by omega)
    have h2 : S ≤ (2 * B) ^ i * (S + U 0) := (Nat.le_add_right S (U 0)).trans (Nat.le_mul_of_pos_left _ h1)
    calc U (i + 1) ≤ B * (S + U i) := h i
      _ ≤ B * (2 * ((2 * B) ^ i * (S + U 0))) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring

end RangeLIS.Curve
