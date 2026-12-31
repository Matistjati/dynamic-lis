import RangeLIS.Machine.HandUnder

/-!
# A run with something under its stack: the theorem

**`under`**: a run `Final.Runs` from the empty stack gives the run of the same program on the same argument with any stack `k₀`. At every moment at most `S + Z` pairs are in use, where `S` is the bound of
the first run and `Z` bounds what `k₀` and the other words that have to stay (`ds`) reach. All that the result reaches is the same (`Keeps`).
`Lead` is the form of the conclusion: steps, and a bound at every moment. `Reaches h ds S`: like `Final.Within`, and all pairs exist.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.Under

open RangeLIS.Machine.Sim
open Final (Word Heap Within)
open Final.Word

variable {D E K : Set ℕ} {h h' : Heap} {u v w k₀ : Word} {S : ℕ}

/-! ### Two runs in step -/

/-- The registers of the two runs. The second has `k₀` where the first has the empty stack. -/
structure Pair (D K : Set ℕ) (k₀ : Word) (s s' : Final.State) : Prop where
  heaps : Twins D K k₀ s.heap s'.heap
  busy : s'.busy = s.busy
  code : s'.code = s.code
  val : s'.val = s.val
  code_in : InS D s.code
  val_in : InS D s.val
  stack : Tail K k₀ s.stack s'.stack

variable {M : Final.Machine}

theorem prim_twin {s s' : Final.State} {o : ℤ} {r : Word} (t : Twins D K k₀ s.heap s'.heap) (i : InS D w) (e : Final.prim M s o w = some r) :
    Final.prim M s' o w = some r ∧ InS D r := by
  unfold Final.prim at e ⊢
  by_cases k0 : o = 0
  · rw [ite_eq_left k0] at e ⊢; cases e; exact ⟨rfl, i⟩
  rw [ite_eq_right k0] at e ⊢
  by_cases k10 : o = 10
  · rw [ite_eq_left k10] at e ⊢; cases e; exact ⟨rfl, InS.num _⟩
  rw [ite_eq_right k10] at e ⊢
  by_cases k9 : o = 9
  · rw [ite_eq_left k9] at e ⊢
    refine ⟨e, ?_⟩
    cases w with
    | ptr _ => cases e
    | num z =>
      simp only at e
      cases h : M.tape[z.toNat]? with
      | none => rw [h] at e; cases e
      | some z => rw [h] at e; cases e; exact InS.num _
  rw [ite_eq_right k9] at e ⊢
  simp only [Final.State.get, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at e
  obtain ⟨u, v, e1, e⟩ := e
  obtain ⟨h1, h2, h3⟩ := t.at i e1
  simp only [Final.State.get, Option.bind_eq_bind]
  rw [show s'.heap.at w = some (u, v) from h1]
  refine ⟨e, ?_⟩
  by_cases k1 : o = 1
  · simp only [k1, ite_true] at e; cases e; exact h2
  by_cases k2 : o = 2
  · rw [ite_eq_right k1, ite_eq_left k2] at e; cases e; exact h3
  simp only [k1, k2, ite_false] at e
  split at e
  · simp only [Option.bind_eq_some_iff] at e
    obtain ⟨z, _, e⟩ := e
    split_ifs at e
    cases e
    exact InS.num _
  · cases e

theorem step_of {s s' : Final.State} (r : StepR M s s') : Final.step M s = some s' := by
  cases r with
  | quote e => simp [Final.step, Final.State.get, e]
  | seq e e1 => simp [Final.step, Final.State.get, e, e1, push2]
  | both e e1 => simp [Final.step, Final.State.get, e, e1, push2]
  | branch e e1 e2 => simp [Final.step, Final.State.get, e, e1, e2]
  | call e e1 e2 => simp [Final.step, Final.State.get, e, e1, e2]
  | prim e e1 => simp [Final.step, Final.State.get, e, e1]
  | stay => rfl
  | @ret0 _ _ _ k _ _ _ e e1 => cases k with
    | num z => cases e
    | ptr k => simp [Final.step, Final.State.get, e, e1]
  | @ret1 _ _ _ k _ _ _ _ _ e e1 e2 => cases k with
    | num z => cases e
    | ptr k => simp [Final.step, Final.State.get, e, e1, e2, push2]
  | @ret2 _ _ _ k _ _ _ e e1 => cases k with
    | num z => cases e
    | ptr k => simp [Final.step, Final.State.get, e, e1]

/-- **One step of both.** Either the first run has ended, and the second is about to look at `k₀`, or both make the same step. -/
theorem Pair.step {s s' t : Final.State} (i : Pair D K k₀ s s') (st : Final.step M s = some t) :
    (s.busy = false ∧ s.stack = num 0) ∨ ∃ t' D' K', StepR M s' t' ∧ D ⊆ D' ∧ K ⊆ K' ∧ Pair D' K' k₀ t t' := by
  obtain ⟨h₀, b₀, c, x, k⟩ := s
  obtain ⟨h', b', c', x', k'⟩ := s'
  obtain ⟨tw, q1, q2, q3, ic, ix, ik⟩ := i
  dsimp only at tw q1 q2 q3 ic ix ik
  subst q1 q2 q3
  cases step_cases st with
  | quote e =>
    obtain ⟨h1, -, h2⟩ := tw.at ic e
    exact .inr ⟨_, D, K, .quote h1, subset_rfl, subset_rfl, tw, rfl, rfl, rfl, ic, h2, ik⟩
  | seq e e1 =>
    obtain ⟨h1, -, h2⟩ := tw.at ic e
    obtain ⟨h3, h4, h5⟩ := tw.at h2 e1
    obtain ⟨D', K', l, l', tw', ik'⟩ := tw.push2 (InS.num 0) h5 ik
    exact .inr ⟨_, D', K', .seq h1 h3, l, l', tw', rfl, rfl, rfl, h4.mono l, ix.mono l, ik'⟩
  | both e e1 =>
    obtain ⟨h1, -, h2⟩ := tw.at ic e
    obtain ⟨h3, h4, h5⟩ := tw.at h2 e1
    obtain ⟨tw₁, e₁, i₁⟩ := tw.cons h5 ix
    obtain ⟨D', K', l, l', tw', ik'⟩ := tw₁.push2 (InS.num 1) i₁ ik
    have l := (Set.subset_insert _ _).trans l
    refine .inr ⟨_, D', K', .both h1 h3, l, l', ?_, rfl, rfl, rfl, h4.mono l, ix.mono l, ?_⟩
    · rw [e₁]; exact tw'
    · rw [e₁]; exact ik'
  | branch e e1 e2 =>
    obtain ⟨h1, -, h2⟩ := tw.at ic e
    obtain ⟨h3, h4, h5⟩ := tw.at h2 e1
    obtain ⟨h6, h7, h8⟩ := tw.at ix e2
    exact .inr ⟨_, D, K, .branch h1 h3 h6, subset_rfl, subset_rfl, tw, rfl, rfl, rfl, by dsimp only; split_ifs <;> assumption, h8, ik⟩
  | call e e1 e2 =>
    obtain ⟨h1, -, h2⟩ := tw.at ic e
    obtain ⟨h3, h4, h5⟩ := tw.at ix e1
    obtain ⟨h6, h7, h8⟩ := tw.at h4 e2
    exact .inr ⟨_, D, K, .call h1 h3 h6, subset_rfl, subset_rfl, tw, rfl, rfl, rfl, h7, ix, ik⟩
  | prim e e1 =>
    obtain ⟨h1, -, h2⟩ := tw.at ic e
    exact .inr ⟨_, D, K, .prim h1 (prim_twin (s' := ⟨h', true, c', x', k'⟩) tw ix e1).1, subset_rfl, subset_rfl, tw, rfl, rfl, rfl, ic, (prim_twin (s' := ⟨h', true, c', x', k'⟩) tw ix e1).2, ik⟩
  | stay =>
    obtain ⟨h1, -⟩ | ⟨b, -, h1, -⟩ := ik
    · exact .inl ⟨rfl, h1⟩
    · cases h1
  | ret0 e e1 =>
    obtain ⟨q', h1, h2, h3⟩ := tw.top ik e
    obtain ⟨h4, -, h5⟩ := tw.at h2 e1
    exact .inr ⟨_, D, K, .ret0 h1 h4, subset_rfl, subset_rfl, tw, rfl, rfl, rfl, h5, ix, h3⟩
  | ret1 e e1 e2 =>
    obtain ⟨q', h1, h2, h3⟩ := tw.top ik e
    obtain ⟨h4, -, h5⟩ := tw.at h2 e1
    obtain ⟨h6, h7, h8⟩ := tw.at h5 e2
    obtain ⟨D', K', l, l', tw', ik'⟩ := tw.push2 (InS.num 2) ix h3
    exact .inr ⟨_, D', K', .ret1 h1 h4 h6, l, l', tw', rfl, rfl, rfl, h7.mono l, h8.mono l, ik'⟩
  | ret2 e e1 =>
    obtain ⟨q', h1, h2, h3⟩ := tw.top ik e
    obtain ⟨h4, -, h5⟩ := tw.at h2 e1
    obtain ⟨tw₁, e₁, i₁⟩ := tw.cons h5 ix
    have l := Set.subset_insert h₀.size D
    exact .inr ⟨_, _, K, .ret2 h1 h4, l, subset_rfl, tw₁, rfl, rfl, e₁, ic.mono l, i₁, h3⟩

theorem step_ext {s s' : Final.State} (r : StepR M s s') : Ext s.heap s'.heap := by
  cases r with
  | seq | ret1 => exact (Ext.cons _ _ _).trans (Ext.cons _ _ _)
  | both => exact (Ext.cons _ _ _).trans ((Ext.cons _ _ _).trans (Ext.cons _ _ _))
  | ret2 => exact Ext.cons _ _ _
  | _ => exact Ext.refl _

theorem steps_ext : ∀ (t : ℕ) {s s' : Final.State}, Final.steps M t s = some s' → Ext s.heap s'.heap
  | 0, _, _, e => by cases e; exact Ext.refl _
  | t + 1, s, s', e => by
    obtain ⟨s₁, h1, h2⟩ := Option.bind_eq_some_iff.1 (show (Final.step M s).bind _ = some s' from e)
    exact (step_ext (step_cases h1)).trans (steps_ext t h2)

/-! ### Whole runs -/

/-- After `i` steps the two runs are in step. -/
def InStep (M : Final.Machine) (k₀ : Word) (s s' : Final.State) (i : ℕ) : Prop :=
  ∃ u u' D K, Final.steps M i s = some u ∧ Final.steps M i s' = some u' ∧ Pair D K k₀ u u'

theorem pair_steps : ∀ (t : ℕ) {D K : Set ℕ} {s s' e : Final.State} {z : ℤ}, Pair D K k₀ s s' → Final.steps M t s = some e → e.busy = false → e.stack = num z →
    ∃ t' ≤ t, ∃ e', Final.steps M t' s' = some e' ∧ e'.busy = false ∧ e'.val = e.val ∧ e'.stack = k₀ ∧ Keeps e.heap e'.heap e.val ∧ ∀ i ≤ t', InStep M k₀ s s' i := by
  have fin : ∀ {D K : Set ℕ} {s s' : Final.State} {z : ℤ} (t : ℕ), Pair D K k₀ s s' → s.busy = false → s.stack = num z →
      ∃ t' ≤ t, ∃ e', Final.steps M t' s' = some e' ∧ e'.busy = false ∧ e'.val = s.val ∧ e'.stack = k₀ ∧ Keeps s.heap e'.heap s.val ∧ ∀ i ≤ t', InStep M k₀ s s' i := by
    intro D K s s' z t i h1 h2
    refine ⟨0, Nat.zero_le _, s', rfl, i.busy.trans h1, i.val, ?_, ⟨D, i.heaps.data, i.val_in, i.heaps.same⟩, fun j hj => ?_⟩
    · obtain ⟨-, h3⟩ | ⟨b, -, h3, -⟩ := i.stack
      · exact h3
      · cases h2.symm.trans h3
    · cases Nat.le_zero.1 hj
      exact ⟨s, s', D, K, rfl, rfl, i⟩
  intro t
  induction t with
  | zero => intro D K s s' e z i h1 h2 h3; cases h1; exact fin 0 i h2 h3
  | succ t ih =>
    intro D K s s' e z i h1 h2 h3
    obtain ⟨s₁, h4, h5⟩ := Option.bind_eq_some_iff.1 (show (Final.step M s).bind _ = some e from h1)
    obtain ⟨b1, b2⟩ | ⟨s₁', D', K', h6, -, -, i'⟩ := i.step h4
    · obtain ⟨h, b, c, x, k⟩ := s
      dsimp only at b1 b2
      subst b1 b2
      cases (steps_stay (t + 1)).symm.trans h1
      exact fin _ i rfl rfl
    · obtain ⟨t', l, e', g1, g2, g3, g4, g5, g6⟩ := ih i' h5 h2 h3
      have e1 := step_of h6
      refine ⟨t' + 1, Nat.succ_le_succ l, e', by simp only [Final.steps, e1, Option.bind_some, g1], g2, g3, g4, g5, fun j hj => ?_⟩
      cases j with
      | zero => exact ⟨s, s', D, K, rfl, rfl, i⟩
      | succ j =>
        obtain ⟨u, u', D₁, K₁, a1, a2, a3⟩ := g6 j (Nat.le_of_succ_le_succ hj)
        exact ⟨u, u', D₁, K₁, by simp only [Final.steps, h4, Option.bind_some, a1], by simp only [Final.steps, e1, Option.bind_some, a2], a3⟩

/-- From the words `ds` at most `S` pairs can be reached, and all of them exist. -/
def Reaches (h : Heap) (ds : List Word) (S : ℕ) : Prop := ∃ G : Finset ℕ, G.card ≤ S ∧ Solid ↑G h ∧ ∀ d ∈ ds, InS ↑G d

/-- What the second run has in use. -/
theorem Pair.within {s s' : Final.State} {p : Word} {ds : List Word} {G : Finset ℕ} (i : Pair D K k₀ s s') (r : Within s.heap [p, s.code, s.val, s.stack] S) (g : Solid ↑G s'.heap)
    (hk : InS ↑G k₀) (hd : ∀ d ∈ ds, InS ↑G d) : Within s'.heap (s'.code :: s'.val :: s'.stack :: ds) (S + G.card) := by
  classical
  obtain ⟨F, f1, f2, f3⟩ := within_iff.1 r
  have mem : ∀ {a}, a ∈ F → a ∈ D ∪ K → a ∈ F.filter (· ∈ D ∪ K) ∪ G := fun ha hd => Finset.mem_union_left _ (Finset.mem_filter.2 ⟨ha, hd⟩)
  have tail : ∀ {r r'}, In F r → Tail K k₀ r r' → In (F.filter (· ∈ D ∪ K) ∪ G) r' := by
    rintro r r' hr (⟨-, rfl⟩ | ⟨b, hb, rfl, rfl⟩) a e
    · exact Finset.mem_union_right _ (hk a e)
    · cases e
      exact mem (hr b rfl) (.inr hb)
  refine within_iff.2 ⟨F.filter (· ∈ D ∪ K) ∪ G, (Finset.card_union_le _ _).trans (Nat.add_le_add_right ((Finset.card_filter_le _ _).trans f1) _), fun w hw => ?_, fun a ha p hp => ?_⟩
  · simp only [List.mem_cons] at hw
    obtain rfl | rfl | rfl | hw := hw
    · rw [i.code]; exact fun a e => mem (f2 _ (by simp) a e) (.inl (i.code_in a e))
    · rw [i.val]; exact fun a e => mem (f2 _ (by simp) a e) (.inl (i.val_in a e))
    · exact tail (f2 _ (by simp)) i.stack
    · exact fun a e => Finset.mem_union_right _ (hd w hw a e)
  · obtain ha | ha := Finset.mem_union.1 ha
    · obtain ⟨a1, a2 | a2⟩ := Finset.mem_filter.1 ha
      · obtain ⟨u, v, e, h1, h2⟩ := i.heaps.data a a2
        rw [i.heaps.same a a2, e] at hp
        cases hp
        exact fun b hb => mem (f3 a a1 _ e b hb) (.inl (hb.elim (h1 b) (h2 b)))
      · obtain ⟨f, r, r', h1, h2, h3, h4⟩ := i.heaps.cells a a2
        cases h2.symm.trans hp
        exact fun b hb => hb.elim (fun e => mem (f3 a a1 _ h1 b (.inl e)) (.inl (h3 b e))) (tail (fun b e => f3 a a1 _ h1 b (.inr e)) h4 b)
    · obtain ⟨u, v, e, h1, h2⟩ := g a ha
      cases e.symm.trans hp
      exact fun b hb => Finset.mem_union_right _ (hb.elim (h1 b) (h2 b))

theorem Pair.reaches {s s' : Final.State} {p : Word} (i : Pair D K k₀ s s') (r : Within s.heap [p, s.code, s.val, s.stack] S) : Reaches s'.heap [s'.code, s'.val] S := by
  classical
  obtain ⟨F, f1, f2, f3⟩ := within_iff.1 r
  refine ⟨F.filter (· ∈ D), (Finset.card_filter_le _ _).trans f1, fun a ha => ?_, fun d hd a e => ?_⟩
  · obtain ⟨a1, a2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 ha)
    obtain ⟨u, v, e, h1, h2⟩ := i.heaps.data a a2
    exact ⟨u, v, (i.heaps.same a a2).trans e, fun b hb => Finset.mem_coe.2 (Finset.mem_filter.2 ⟨f3 a a1 _ e b (.inl hb), h1 b hb⟩),
      fun b hb => Finset.mem_coe.2 (Finset.mem_filter.2 ⟨f3 a a1 _ e b (.inr hb), h2 b hb⟩)⟩
  · rw [i.code, i.val] at hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    obtain rfl | rfl := hd
    · exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨f2 _ (by simp) a e, i.code_in a e⟩)
    · exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨f2 _ (by simp) a e, i.val_in a e⟩)

/-- `t` steps from `s` to `s'`, with at most `W` pairs in use at every moment, those of `ds` too. -/
def Lead (M : Final.Machine) (ds : List Word) (W t : ℕ) (s s' : Final.State) : Prop :=
  Final.steps M t s = some s' ∧ ∀ i ≤ t, ∀ u, Final.steps M i s = some u → Within u.heap (u.code :: u.val :: u.stack :: ds) W

/-- **A run with something under its stack.** -/
theorem under {p x v : Word} {t Z : ℕ} {ds : List Word} (r : Final.Runs M S t h p x h' v) (hp : Keeps h h p) (hx : Keeps h h x) (hk : Reaches h (k₀ :: ds) Z) :
    ∃ t' ≤ t, ∃ h'' c, Lead M ds (S + Z) t' ⟨h, true, p, x, k₀⟩ ⟨h'', false, c, v, k₀⟩ ∧ Keeps h' h'' v ∧ Reaches h'' [c, v] S := by
  obtain ⟨⟨c, z, r1⟩, r2⟩ := r
  obtain ⟨D₁, a1, a2, -⟩ := hp
  obtain ⟨D₂, b1, b2, -⟩ := hx
  obtain ⟨G, g1, g2, g3⟩ := hk
  have i : Pair (D₁ ∪ D₂) ∅ k₀ ⟨h, true, p, x, num 0⟩ ⟨h, true, p, x, k₀⟩ :=
    ⟨⟨rfl, a1.union b1, fun _ _ => rfl, fun _ h => h.elim⟩, rfl, rfl, rfl, a2.mono Set.subset_union_left, b2.mono Set.subset_union_right, .inl ⟨rfl, rfl⟩⟩
  obtain ⟨t', l, ⟨h'', b, c'', v', k⟩, h1, h2, h3, h4, h5, h6⟩ := pair_steps t i r1 rfl rfl
  dsimp only at h2 h3 h4 h5
  subst h2 h3 h4
  refine ⟨t', l, h'', c'', ⟨h1, fun j hj u hu => ?_⟩, h5, ?_⟩
  swap
  · obtain ⟨u₁, u₂, D, K, e1, e2, e3⟩ := h6 t' le_rfl
    cases h1.symm.trans e2
    exact e3.reaches (r2 t' l u₁ e1)
  obtain ⟨u₁, u₂, D, K, e1, e2, e3⟩ := h6 j hj
  cases hu.symm.trans e2
  exact (e3.within (r2 j (hj.trans l) u₁ e1) (g2.ext (steps_ext j hu)) (g3 _ (by simp)) fun d hd => g3 d (by simp [hd])).mono (fun _ h => h) (Nat.add_le_add_left g1 S)

end RangeLIS.Machine.Under
