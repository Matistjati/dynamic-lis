import RangeLIS.Curve.TCount

/-!
# For `TQuota.lean`: what one event does to one generation, and sums over lists and finite sets

**Paper:** `def:group`, `lem:regions`.

* `Parts.shape`: a region is a triangle or a crossing; `Parts.clog_le`: a subtree has no more levels.
* `History.Good.successors`: the generations born at the closing date of `g` inside the region of `g` are exactly those that the event puts in the place of `g`.
* `History.Good.source`: every generation born after the date 0 lies in one that closes at its birth.
* `History.count_succ`: one more date.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

/-! ### Sums -/

theorem sum_biUnion_le_sum {α β : Type} [DecidableEq β] (s : Finset α) (f : α → Finset β) (c : β → ℕ) : ∑ x ∈ s.biUnion f, c x ≤ ∑ i ∈ s, ∑ x ∈ f i, c x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have := Finset.sum_union_inter (s₁ := f a) (s₂ := s.biUnion f) (f := c)
    omega

theorem sum_toFinset_le {β : Type} [DecidableEq β] (c : β → ℕ) : ∀ L : List β, ∑ x ∈ L.toFinset, c x ≤ (L.map c).sum
  | [] => by simp
  | b :: L => by
    rw [List.toFinset_cons, List.map_cons, List.sum_cons]
    have h1 := sum_toFinset_le c L
    by_cases hb : b ∈ L.toFinset
    · rw [Finset.insert_eq_of_mem hb]; omega
    · rw [Finset.sum_insert hb]; omega

theorem sum_map_le_sum_map {β : Type} {f g : β → ℕ} : ∀ {L : List β}, (∀ b ∈ L, f b ≤ g b) → (L.map f).sum ≤ (L.map g).sum
  | [], _ => le_rfl
  | b :: L, h => by
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    exact Nat.add_le_add (h b List.mem_cons_self) (sum_map_le_sum_map fun c hc => h c (List.mem_cons_of_mem _ hc))

/-! ### Regions -/

theorem Parts.shape {l h : ℤ} {L : List Box} (P : Parts l h L) {b : Box} (hb : b ∈ L) : (∃ l' h', l' ≤ h' ∧ b = tri l' h') ∨ ∃ l' h', l' < h' ∧ b = cross l' h' := by
  induction P with
  | @leaf l h hlh => rw [List.mem_singleton] at hb; exact Or.inl ⟨l, h, hlh, hb⟩
  | @node l h A B hlh hA hB iA iB =>
    rcases List.mem_cons.1 hb with rfl | hb
    · exact Or.inr ⟨l, h, hlh, rfl⟩
    · exact (List.mem_append.1 hb).elim iA iB

theorem tri_levels {d e l h : ℤ} (hw : (tri l h).Within (tri d e)) : Nat.clog 2 (h - l + 1).toNat + 1 ≤ Nat.clog 2 (e - d + 1).toNat + 1 := by
  refine Nat.succ_le_succ (Nat.clog_mono_right _ ?_)
  unfold Box.Within tri at hw; dsimp only at hw; omega

/-! ### One event and one generation -/

/-- The place of `g` before and after an event: it stays, or `R` comes in its place. -/
theorem Event.place {y : ℤ} {s : ℕ} {A B : List Gen} (h : Event y s A B) {g : Gen} (hg : g ∈ A) : ∃ A₁ A₂ B₁ B₂ R, A = A₁ ++ g :: A₂ ∧ B = B₁ ++ (R ++ B₂) ∧
    Event y s A₁ B₁ ∧ Event y s A₂ B₂ ∧ (R = [g] ∨ (g.dom.Sees y ∧ Renew g.dom (R.map Gen.dom) ∧ ∀ r ∈ R, r.birth = s)) := by
  obtain ⟨A₁, A₂, rfl⟩ := List.append_of_mem hg
  obtain ⟨B₁, B', rfl, h1, h2⟩ := h.append A₁ (g :: A₂) rfl
  cases h2 with
  | stay _ h3 => exact ⟨A₁, A₂, B₁, _, [g], rfl, rfl, h1, h3, Or.inl rfl⟩
  | stop _ hs hr hb h3 => exact ⟨A₁, A₂, B₁, _, _, rfl, rfl, h1, h3, Or.inr ⟨hs, hr, hb⟩⟩

namespace History

variable (G : History)

theorem count_succ (b : Box) {u t : ℕ} (hut : u ≤ t) : G.count b u (t + 1) = G.count b u t + if b.Sees (G.y (t + 1)) then 1 else 0 := by
  unfold count
  rw [show t + 1 - u = (t - u) + 1 by omega, List.range'_1_concat, List.countP_append, List.countP_singleton]
  simp only [decide_eq_true_eq]
  rw [show u + 1 + (t - u) = t + 1 by omega]

theorem count_self (b : Box) (u : ℕ) : G.count b u u = 0 := by
  have := G.count_le b u u; omega

end History

namespace History.Good

variable {G : History} {w : ℕ}

/-- **The successors of `g`**: the generations born at its closing date inside its region. -/
theorem successors (h : G.Good w) {g : Gen} {v : ℕ} (he : G.Ends g v) : ∃ R : List Gen, Renew g.dom (R.map Gen.dom) ∧ (∀ r ∈ R, r.birth = v ∧ r ∈ G.V v) ∧
    (G.V v).filter (fun g' => decide (g'.birth = v ∧ g'.dom.Within g.dom)) = R := by
  obtain ⟨s, rfl, h1, h2⟩ := he
  obtain ⟨A₁, A₂, B₁, B₂, R, eA, eB, ev₁, ev₂, hR⟩ := (h.turn s).place h1
  have hR : Renew g.dom (R.map Gen.dom) ∧ ∀ r ∈ R, r.birth = s + 1 := by
    rcases hR with rfl | hR
    · exact absurd (by rw [eB]; simp) h2
    · exact hR.2
  have nd := h.nodup s
  rw [eA] at nd
  have out : ∀ A' B' : List Gen, Event (G.y (s + 1)) (s + 1) A' B' → (∀ g₀ ∈ A', g₀ ∈ G.V s ∧ g₀ ≠ g) → (∀ g' ∈ B', g' ∈ G.V (s + 1)) →
      B'.filter (fun g' => decide (g'.birth = s + 1 ∧ g'.dom.Within g.dom)) = [] := by
    intro A' B' ev hA hB
    rw [List.filter_eq_nil_iff]
    intro g' hg' hc
    obtain ⟨c1, c2⟩ := of_decide_eq_true hc
    rcases ev.mem hg' with k | ⟨_, g₀, k1, _, k2⟩
    · have := h.birth_le (hA g' k).1; omega
    · have lo := (h.proper (hB g' hg')).1.low
      exact (hA g₀ k1).2 (h.same (hA g₀ k1).1 h1 ⟨k2.has lo.1, lo.2⟩ ⟨c2.has lo.1, lo.2⟩)
  refine ⟨R, hR.1, fun r hr => ⟨hR.2 r hr, by rw [eB]; simp [hr]⟩, ?_⟩
  have nd1 := List.nodup_append.1 nd
  have nd2 := List.nodup_cons.1 nd1.2.1
  rw [eB, List.filter_append, List.filter_append,
    out A₁ B₁ ev₁ (fun g₀ k => ⟨by rw [eA]; simp [k], fun e => nd1.2.2 g₀ k g List.mem_cons_self e⟩) (fun g' k => by rw [eB]; simp [k]),
    out A₂ B₂ ev₂ (fun g₀ k => ⟨by rw [eA]; simp [k], fun e => nd2.1 (e ▸ k)⟩) (fun g' k => by rw [eB]; simp [k]), List.nil_append, List.append_nil, List.filter_eq_self]
  exact fun r hr => decide_eq_true ⟨hR.2 r hr, hR.1.within (List.mem_map_of_mem hr)⟩

/-- **Where a generation comes from.** -/
theorem source (h : G.Good w) {g' : Gen} {s : ℕ} (hg : g' ∈ G.V s) (hb : 0 < g'.birth) : ∃ g, G.Ends g g'.birth ∧ g'.dom.Within g.dom := by
  have h1 := h.since hg le_rfl (h.birth_le hg)
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  rw [Nat.succ_eq_add_one] at hr
  rw [hr] at h1
  rcases (h.turn r).mem h1 with k | ⟨_, g₀, k1, _, k2⟩
  · have := h.birth_le k; omega
  · refine ⟨g₀, ⟨r, hr, k1, fun k3 => ?_⟩, k2⟩
    rw [hr] at k3
    have lo := (h.proper h1).1.low
    have := h.same h1 k3 lo ⟨k2.has lo.1, lo.2⟩
    subst this
    have := h.birth_le k1; omega

end History.Good

end RangeLIS.Curve
