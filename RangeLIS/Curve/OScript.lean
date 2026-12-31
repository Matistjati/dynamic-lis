import RangeLIS.Curve.ITotal

/-!
# The life of a group, command by command

**Paper:** `lem:low-step`.

`Follows … r J φ now q st opens`: `r` is a right life of the group at `J` until `now`, after its last command the state is `st`, the parent lends `q`, and the family has changed at the dates `opens`.
`Follows.born`, `wait`, `event`, `opening`: the four things that a low crossing does with its groups; each gives a right life again, and says what the work of the group has become.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind

open RangeLIS.PaperText.Below (Ev)

variable {A : Maker} {Y : Spec A} {W : Truth} {S κ₀ : ℕ} {r : Script A} {J : Place} {φ : Fam} {now : ℕ} {q q' : Lent} {st : A.State} {opens : List ℕ}

theorem Place.dated_succ (I : Place) {u t : ℕ} (h : u ≤ t) : I.dated W u (t + 1) = I.dated W u t ++ (I.own W t (t + 1)).map fun v => (t + 1, v) := by
  unfold Place.dated
  rw [show t + 1 - u = (t - u) + 1 by omega, List.range'_concat, List.flatMap_append, show u + 1 + 1 * (t - u) = t + 1 by omega]
  simp

theorem Place.dated_birth (I : Place) (u : ℕ) : I.dated W u u = [] := by unfold Place.dated; simp

namespace Script

/-- One more command, for which the parent lends `q`. -/
def snoc (r : Script A) (q : Lent) (c : ℕ × Cmd A.Cap) (now : ℕ) : Script A := { r with Q := fun k => if k ≤ r.cs.length then r.Q k else q, cs := r.cs ++ [c], now := now }

variable {c : ℕ × Cmd A.Cap} {sd : Seed}

theorem snoc_get {k : ℕ} (h : k < r.cs.length) : (r.snoc q c now).cs[k]? = r.cs[k]? := List.getElem?_append_left h
theorem snoc_last : (r.snoc q c now).cs[r.cs.length]? = some c := by show (r.cs ++ [c])[r.cs.length]? = _; simp
theorem snoc_len : (r.snoc q c now).cs.length = r.cs.length + 1 := by show (r.cs ++ [c]).length = _; simp

theorem snoc_play : ∀ {k : ℕ}, k ≤ r.cs.length → (r.snoc q c now).play sd k = r.play sd k
  | 0, _ => rfl
  | k + 1, h => by
    rw [play, play, snoc_play (Nat.le_of_succ_le h), snoc_get h]
    cases r.cs[k]? with
    | none => rfl
    | some c => show (A.act (if k + 1 ≤ r.cs.length then r.Q (k + 1) else q) _ _ _).val = _; rw [if_pos h]

theorem snoc_play_last : (r.snoc q c now).play sd (r.cs.length + 1) = (A.act q (r.play sd r.cs.length) c.1 c.2).val := by
  rw [play, snoc_last, snoc_play le_rfl]
  show (A.act (if r.cs.length + 1 ≤ r.cs.length then _ else q) _ _ _).val = _
  rw [if_neg (by omega)]

theorem snoc_price {k : ℕ} (h : k < r.cs.length) : (r.snoc q c now).price sd k = r.price sd k := by
  unfold price
  rw [snoc_get h, snoc_play h.le]
  cases r.cs[k]? with
  | none => rfl
  | some c => show (A.act (if k + 1 ≤ r.cs.length then r.Q (k + 1) else q) _ _ _).cost = _; rw [if_pos (show k + 1 ≤ r.cs.length from h)]

theorem snoc_price_last : (r.snoc q c now).price sd r.cs.length = (A.act q (r.play sd r.cs.length) c.1 c.2).cost := by
  unfold price
  rw [snoc_last, snoc_play le_rfl]
  show (A.act (if r.cs.length + 1 ≤ r.cs.length then _ else q) _ _ _).cost = _
  rw [if_neg (by omega)]

theorem snoc_starts {k : ℕ} (h : k ≤ r.cs.length) : (r.snoc q c now).starts k = r.starts k := by
  unfold starts
  show (List.filter _ ((r.cs ++ [c]).take k)).map _ = _
  rw [List.take_append_of_le_length h]

theorem snoc_starts_last {k : ℕ} (h : r.cs.length < k) : (r.snoc q c now).starts k = r.starts r.cs.length ++ if c.2.change then [c.1] else [] := by
  unfold starts
  show (List.filter _ ((r.cs ++ [c]).take k)).map _ = _
  rw [List.take_of_length_le (by simp; omega), List.take_length, List.filter_append, List.map_append]
  congr 1
  cases h : c.2.change <;> simp [h]

/-- The work of a longer life. -/
theorem snoc_work : (r.snoc q c now).work sd (r.cs.length + 1) = r.work sd r.cs.length + if c.2.change then 0 else (A.act q (r.play sd r.cs.length) c.1 c.2).cost := by
  unfold work
  have e : (Finset.range (r.cs.length + 1)).filter (fun m => ∃ d ∈ (r.snoc q c now).cs[m]?, d.2.change = false) =
      (Finset.range r.cs.length).filter (fun m => ∃ d ∈ r.cs[m]?, d.2.change = false) ∪ if c.2.change then ∅ else {r.cs.length} := by
    ext m
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_range, Finset.mem_range]
    rcases Nat.lt_trichotomy m r.cs.length with h | rfl | h
    · rw [snoc_get h]
      constructor
      · exact fun x => Or.inl ⟨h, x.2⟩
      · rintro (x | x)
        · exact ⟨by omega, x.2⟩
        · split_ifs at x
          · simp at x
          · rw [Finset.mem_singleton] at x; omega
    · rw [snoc_last]
      cases hc : c.2.change <;> simp [hc]
    · constructor
      · intro x; omega
      · rintro (x | x)
        · omega
        · split_ifs at x
          · simp at x
          · rw [Finset.mem_singleton] at x; omega
  rw [e, Finset.sum_union (by
    rw [Finset.disjoint_left]; intro m h1 h2
    rw [Finset.mem_filter, Finset.mem_range] at h1
    split_ifs at h2
    · simp at h2
    · rw [Finset.mem_singleton] at h2; omega), ← Nat.add_assoc]
  congr 1
  · show _ + _ = _ + _
    congr 1
    exact Finset.sum_congr rfl fun m h => snoc_price (Finset.mem_range.1 (Finset.mem_filter.1 h).1)
  · split_ifs
    · rfl
    · rw [Finset.sum_singleton, snoc_price_last]

theorem later_play (t : ℕ) : ∀ k, ({ r with now := t } : Script A).play sd k = r.play sd k
  | 0 => rfl
  | k + 1 => by rw [play, play, later_play t k]

theorem later_work (t k : ℕ) : ({ r with now := t } : Script A).work sd k = r.work sd k := by
  unfold work price
  simp only [later_play]

end Script

/-- **The group at `J` has lived rightly until `now`.** -/
structure Follows (Y : Spec A) (W : Truth) (S κ₀ : ℕ) (r : Script A) (J : Place) (φ : Fam) (now : ℕ) (q : Lent) (st : A.State) (opens : List ℕ) : Prop where
  place : r.I = J
  fam : r.φ = φ
  now_ : r.now = now
  right : r.Right Y W S κ₀
  state : r.play W.seed r.cs.length = st
  lent : ∀ k, r.cs.length ≤ k → r.Q k = q
  starts : r.starts r.cs.length = opens
  art : ∀ c ∈ r.cs, ∀ L, c.2 ≠ .expose L

namespace Follows

theorem upto (h : Follows Y W S κ₀ r J φ now q st opens) : r.Upto r.cs.length now := by
  have e := h.now_
  refine ⟨⟨le_rfl, ?_, e.ge⟩, fun c hc => ?_, fun c hc => ?_⟩
  · rw [← e]; exact h.right.span.1
  · rw [← e]; exact (h.right.inside c (List.mem_of_mem_take hc)).2
  · rw [List.drop_length] at hc; exact absurd hc List.not_mem_nil

/-- **The birth.** -/
theorem born (hJ : J.Ok W) {Z : List PaperText.Below.Pt} (hZ : (∀ c, c ∈ Z ↔ c ∈ J.pop W J.D₀) ∧ Z.Pairwise fun c c' => c.1 < c'.1) (q : Lent) :
    let r : Script A := ⟨J, φ, fun _ => q, Z, [], J.D₀⟩
    Follows Y W S κ₀ r J φ J.D₀ q (A.birth W.seed J Z).val [] ∧ r.work W.seed r.cs.length = (A.birth W.seed J Z).cost := by
  intro r
  refine ⟨⟨rfl, rfl, rfl, ⟨hJ, hZ, ⟨le_rfl, hJ.birth⟩, List.Pairwise.nil, fun c hc => absurd hc List.not_mem_nil, ?_, fun c hc => absurd hc List.not_mem_nil, fun k π hπ => ?_, fun k D L e => ?_, fun k D C V e => ?_⟩, rfl, fun _ _ => rfl, rfl, fun c hc => absurd hc List.not_mem_nil⟩, ?_⟩
  · exact (Place.dated_birth J J.D₀).symm
  · have : r.starts k = [] := by show List.map _ (List.filter _ (List.take k [])) = []; simp
    rw [this] at hπ; exact absurd hπ List.not_mem_nil
  · exact absurd e (by show ¬ ([] : List (ℕ × Cmd A.Cap))[k]? = _; simp)
  · exact absurd e (by show ¬ ([] : List (ℕ × Cmd A.Cap))[k]? = _; simp)
  · show _ + ∑ m ∈ (Finset.range 0).filter _, _ = _; simp; rfl

/-- A date without an event of the group. -/
theorem wait (h : Follows Y W S κ₀ r J φ now q st opens) (h1 : now + 1 ≤ W.es.length) (h2 : J.own W now (now + 1) = []) :
    Follows Y W S κ₀ { r with now := now + 1 } J φ (now + 1) q st opens := by
  obtain ⟨rfl, rfl, rfl, R, rfl, l, rfl, x⟩ := h
  refine ⟨rfl, rfl, rfl, ⟨R.place, R.list, ⟨R.span.1.trans (Nat.le_succ _), h1⟩, R.order, fun c hc => ⟨(R.inside c hc).1, (R.inside c hc).2.trans (Nat.le_succ _)⟩, ?_, R.fam, R.lent, R.exposed, fun k D C V e => ?_⟩, Script.later_play _ _, l, rfl, x⟩
  · show r.cs.filterMap _ = r.I.dated W r.I.D₀ (r.now + 1)
    rw [Place.dated_succ _ R.span.1, h2]; simpa using R.events
  · rw [Script.later_play]; exact R.opened k D C V e

/-- **One more command.** -/
theorem snoc (h : Follows Y W S κ₀ r J φ now q st opens) {c : ℕ × Cmd A.Cap} {now' : ℕ} (hc : c.1 = now' ∧ now ≤ now' ∧ now' ≤ W.es.length) (ho : ∀ π ∈ opens, π < now')
    (he : (c.2.event?.map fun v => (now', v)).toList = (J.dated W J.D₀ now').drop (J.dated W J.D₀ now).length) (hpre : J.dated W J.D₀ now <+: J.dated W J.D₀ now')
    (hq : ∀ π ∈ opens ++ (if c.2.change then [now'] else []), q'.Right φ W J κ₀ π)
    (hf : c.2.change = true → φ.Ok J W.n S now') (hx : ∀ L, c.2 ≠ .expose L)
    (hV : ∀ C V, c.2 = .open_ C V → φ.real = false ∧ C = (A.capture st now').val ∧ V.Is (A.block C) (Y.means C) φ.n₀ φ.n₁ (φ.f now') κ₀) :
    Follows Y W S κ₀ (r.snoc q' c now') J φ now' q' (A.act q' st now' c.2).val (opens ++ if c.2.change then [now'] else []) := by
  obtain ⟨rfl, rfl, rfl, R, rfl, l, rfl, x⟩ := h
  obtain ⟨rfl, c2, c3⟩ := hc
  have mem : ∀ {d}, d ∈ (r.snoc q' c c.1).cs ↔ d ∈ r.cs ∨ d = c := fun {d} => by show d ∈ r.cs ++ [c] ↔ _; simp
  have ln := Script.snoc_len (r := r) (q := q') (c := c) (now := c.1)
  refine ⟨rfl, rfl, rfl, ⟨R.place, R.list, ⟨R.span.1.trans c2, c3⟩, ?_, fun d hd => ?_, ?_, fun d hd e => ?_, fun k π hπ => ?_, fun k D L e => ?_, fun k D C V e => ?_⟩, ?_, fun k hk => ?_, ?_, fun d hd => ?_⟩
  · show (r.cs ++ [c]).Pairwise _
    rw [List.pairwise_append]
    refine ⟨R.order, List.pairwise_singleton _ _, fun d hd c' hc' => ?_⟩
    rw [List.mem_singleton] at hc'; subst hc'
    refine ⟨(R.inside d hd).2.trans c2, fun e => ho d.1 ?_⟩
    unfold Script.starts
    rw [List.take_length]
    exact List.mem_map.2 ⟨d, List.mem_filter.2 ⟨hd, e⟩, rfl⟩
  · rcases mem.1 hd with hd | rfl
    · exact ⟨(R.inside d hd).1, (R.inside d hd).2.trans c2⟩
    · exact ⟨R.span.1.trans c2, le_rfl⟩
  · show (r.cs ++ [c]).filterMap _ = r.I.dated W r.I.D₀ c.1
    rw [List.filterMap_append, R.events]
    obtain ⟨t, ht⟩ := hpre
    rw [← ht] at he ⊢
    rw [List.drop_left] at he
    rw [← he]
    cases h : c.2.event? <;> simp [h]
  · rcases mem.1 hd with hd | rfl
    · exact R.fam d hd e
    · exact hf e
  · rcases Nat.lt_or_ge r.cs.length k with hk | hk
    · rw [Script.snoc_starts_last hk] at hπ
      show Lent.Right (if k ≤ r.cs.length then _ else q') _ _ _ _ _
      rw [if_neg (by omega)]; exact hq π hπ
    · rw [Script.snoc_starts hk] at hπ
      show Lent.Right (if k ≤ r.cs.length then _ else q') _ _ _ _ _
      rw [if_pos hk]; exact R.lent k π hπ
  · have hk : k < r.cs.length + 1 := by
      rw [← ln]; exact (List.getElem?_eq_some_iff.1 e).1
    rcases Nat.lt_or_ge k r.cs.length with hk | hk'
    · rw [Script.snoc_get hk] at e
      rw [Script.snoc_starts hk.le]; exact R.exposed k D L e
    · obtain rfl : k = r.cs.length := by omega
      rw [Script.snoc_last, Option.some_inj] at e
      exact absurd (by rw [e]) (hx L)
  · have hk : k < r.cs.length + 1 := by
      rw [← ln]; exact (List.getElem?_eq_some_iff.1 e).1
    rcases Nat.lt_or_ge k r.cs.length with hk | hk'
    · rw [Script.snoc_get hk] at e
      rw [Script.snoc_play hk.le]; exact R.opened k D C V e
    · obtain rfl : k = r.cs.length := by omega
      rw [Script.snoc_last, Option.some_inj] at e
      rw [Script.snoc_play le_rfl]
      have := hV C V (by rw [e])
      rw [e] at this; exact this
  · rw [ln]; exact Script.snoc_play_last
  · rw [ln] at hk
    show (if k ≤ r.cs.length then _ else q') = q'
    rw [if_neg (by omega)]
  · rw [ln]; exact Script.snoc_starts_last (Nat.lt_succ_self _)
  · rcases mem.1 hd with hd | rfl
    · exact x d hd
    · exact hx

/-- **An event of the group.** -/
theorem event (h : Follows Y W S κ₀ r J φ now q st opens) (h1 : now + 1 ≤ W.es.length) {v : Ev} (h2 : J.own W now (now + 1) = [v]) (ho : ∀ π ∈ opens, π ≤ now) (hq : ∀ π ∈ opens, q'.Right φ W J κ₀ π) :
    Follows Y W S κ₀ (r.snoc q' (now + 1, .event v) (now + 1)) J φ (now + 1) q' (A.act q' st (now + 1) (.event v)).val opens ∧
      (r.snoc q' (now + 1, .event v) (now + 1)).work W.seed (r.cs.length + 1) = r.work W.seed r.cs.length + (A.act q' st (now + 1) (.event v)).cost := by
  have hs : J.D₀ ≤ now := by have := h.right.span.1; rwa [h.place, h.now_] at this
  have e := Place.dated_succ J hs (W := W)
  rw [h2] at e
  constructor
  · have := h.snoc (q' := q') (c := (now + 1, .event v)) (now' := now + 1) ⟨rfl, Nat.le_succ _, h1⟩ (fun π hπ => Nat.lt_succ_of_le (ho π hπ)) (by rw [e, List.drop_left]; rfl) (by rw [e]; exact List.prefix_append _ _)
      (fun π hπ => hq π (by simpa [Cmd.change] using hπ)) (fun e => by simp [Cmd.change] at e) (fun L => by simp) (fun C V e => by simp at e)
    simpa [Cmd.change] using this
  · rw [Script.snoc_work, h.state]; simp [Cmd.change]

/-- **A new artificial family.** -/
theorem opening (h : Follows Y W S κ₀ r J φ now q st opens) (ho : ∀ π ∈ opens, π < now) (hq : ∀ π ∈ opens ++ [now], q'.Right φ W J κ₀ π) (hf : φ.Ok J W.n S now) (hr : φ.real = false) {V : Low.Versions Low.Ver}
    (hV : V.Is (A.block (A.capture st now).val) (Y.means (A.capture st now).val) φ.n₀ φ.n₁ (φ.f now) κ₀) :
    Follows Y W S κ₀ (r.snoc q' (now, .open_ (A.capture st now).val V) now) J φ now q' (A.act q' st now (.open_ (A.capture st now).val V)).val (opens ++ [now]) ∧
      (r.snoc q' (now, .open_ (A.capture st now).val V) now).work W.seed (r.cs.length + 1) = r.work W.seed r.cs.length := by
  have hs := h.right.span.2
  rw [h.now_] at hs
  constructor
  · have := h.snoc (q' := q') (c := (now, .open_ (A.capture st now).val V)) (now' := now) ⟨rfl, le_rfl, hs⟩ ho (by rw [List.drop_length]; rfl) (List.prefix_refl _)
      (fun π hπ => hq π (by simpa [Cmd.change] using hπ)) (fun _ => hf) (fun L => by simp) (fun C' V' e => by
        have e : Cmd.open_ (A.capture st now).val V = Cmd.open_ C' V' := e
        injection e with e1 e2
        subst e1 e2; exact ⟨hr, rfl, hV⟩)
    simpa [Cmd.change] using this
  · rw [Script.snoc_work]; simp [Cmd.change]

end Follows

end RangeLIS.Curve.Ind
