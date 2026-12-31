import RangeLIS.Machine.HandWords

/-!
# Counting the pairs in use

`Reaches h ds S` (from `HandFrame.lean`): from the words `ds` at most `S` pairs can be reached. Rules to add words, and **`Reaches.lead`**: a bound at the start gives a bound for the next `m` steps,
three more pairs for each step.
-/

set_option autoImplicit false

namespace RangeLIS.Machine.Under

open RangeLIS.Machine.Sim
open Final (Word Heap Within)
open Final.Word Shape

variable {h h' : Heap} {u v w x : Word} {X : Shape} {ds es : List Word} {B B' W W' m t t' : ℕ} {M : Final.Machine} {s s' s'' : Final.State} {G : Finset ℕ}

theorem Solid.cup {F : Finset ℕ} (a : Solid ↑G h) (b : Solid ↑F h) : Solid ↑(G ∪ F) h := by rw [Finset.coe_union]; exact a.union b

theorem InS.left {F : Finset ℕ} (i : InS ↑G w) : InS ↑(G ∪ F) w := fun a e => Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_coe.1 (i a e)))
theorem InS.right {F : Finset ℕ} (i : InS ↑F w) : InS ↑(G ∪ F) w := fun a e => Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_coe.1 (i a e)))

theorem Reaches.sub (r : Reaches h ds B) (i : ∀ d ∈ es, d ∈ ds) (l : B ≤ B') : Reaches h es B' := let ⟨G, h1, h2, h3⟩ := r; ⟨G, h1.trans l, h2, fun d hd => h3 d (i d hd)⟩

theorem Reaches.ext (r : Reaches h ds B) (e : Ext h h') : Reaches h' ds B := let ⟨G, h1, h2, h3⟩ := r; ⟨G, h1, h2.ext e, h3⟩

theorem Reaches.append (r : Reaches h ds B) (r' : Reaches h es B') : Reaches h (ds ++ es) (B + B') := by
  obtain ⟨G, h1, h2, h3⟩ := r
  obtain ⟨F, h4, h5, h6⟩ := r'
  exact ⟨G ∪ F, (Finset.card_union_le _ _).trans (Nat.add_le_add h1 h4), h2.cup h5, fun d hd => (List.mem_append.1 hd).elim (fun hd => (h3 d hd).left) fun hd => (h6 d hd).right⟩

theorem Reaches.within (r : Reaches h ds B) : Within h ds B := let ⟨G, h1, h2, h3⟩ := r; within_iff.2 ⟨G, h1, fun d hd a e => h3 d hd a e, h2.closed⟩

theorem Reaches.keeps (r : Reaches h ds B) (i : w ∈ ds) : Keeps h h w := let ⟨G, _, h2, h3⟩ := r; ⟨↑G, h2, h3 w i, fun _ _ => rfl⟩

/-- `Final.Within` and all pairs exist. -/
theorem reaches_of (r : Within h ds B) (t : ∀ d ∈ ds, Keeps h h d) : Reaches h ds B := by
  classical
  obtain ⟨F, f1, f2, f3⟩ := within_iff.1 r
  have sol : Solid {a | ∃ D, Solid D h ∧ a ∈ D} h := fun a ⟨D, h1, h2⟩ => let ⟨u, v, h3, h4, h5⟩ := h1 a h2; ⟨u, v, h3, fun b hb => ⟨D, h1, h4 b hb⟩, fun b hb => ⟨D, h1, h5 b hb⟩⟩
  refine ⟨F.filter (· ∈ {a | ∃ D, Solid D h ∧ a ∈ D}), (Finset.card_filter_le _ _).trans f1, fun a ha => ?_, fun d hd a e => ?_⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 ha)
    obtain ⟨u, v, e, h3, h4⟩ := sol a h2
    exact ⟨u, v, e, fun b hb => Finset.mem_coe.2 (Finset.mem_filter.2 ⟨f3 a h1 _ e b (.inl hb), h3 b hb⟩), fun b hb => Finset.mem_coe.2 (Finset.mem_filter.2 ⟨f3 a h1 _ e b (.inr hb), h4 b hb⟩)⟩
  · obtain ⟨D, h1, h2, -⟩ := t d hd
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨f2 d hd a e, ⟨D, h1, h2 a e⟩⟩)

theorem Reaches.at (r : Reaches h ds B) (i : w ∈ ds) (e : h.at w = some (u, v)) : Reaches h (u :: v :: ds) B := by
  obtain ⟨G, h1, h2, h3⟩ := r
  have := h2.at (h3 w i) e
  exact ⟨G, h1, h2, by simpa using ⟨this.1, this.2, h3⟩⟩

theorem Reaches.tree {y : V} (r : Reaches h ds B) (i : Rep h x y) : Reaches h (x :: ds) (B + y.pairs) :=
  ((reaches_of (Rep.within y x i) (by simpa using Keeps.of_ext i (Ext.refl h))).append r).sub (fun _ h => h) (by omega)

/-- The words of a shape are numbers or in `ds`. -/
def _root_.RangeLIS.Machine.Under.Shape.Of (ds : List Word) : Shape → Prop
  | word w => (∃ z, w = num z) ∨ w ∈ ds
  | tree _ => True
  | two a b => a.Of ds ∧ b.Of ds

/-- The pairs of a shape. -/
def _root_.RangeLIS.Machine.Under.Shape.size : Shape → ℕ
  | word _ => 0
  | tree v => v.pairs
  | two a b => a.size + b.size + 1

theorem Is.reach : ∀ {X : Shape} {x : Word} {G : Finset ℕ}, Is h x X → X.Of ds → Solid ↑G h → (∀ d ∈ ds, InS ↑G d) →
    ∃ F : Finset ℕ, G ⊆ F ∧ F.card ≤ G.card + X.size ∧ Solid ↑F h ∧ InS ↑F x
  | word w, _, G, i, o, g, gd => ⟨G, subset_rfl, by simp, g, by
    cases show _ = w from i
    obtain ⟨z, rfl⟩ | o := o
    exacts [InS.num z, gd _ o]⟩
  | tree v, x, G, i, _, g, _ => by
    obtain ⟨F, h1, h2, h3⟩ := reaches_of (Rep.within v x i) (by simpa using Keeps.of_ext i (Ext.refl h))
    exact ⟨G ∪ F, Finset.subset_union_left, (Finset.card_union_le _ _).trans (Nat.add_le_add_left h1 _), g.cup h2, (h3 x (by simp)).right⟩
  | two a b, x, G, ⟨u, v, e, i, j⟩, o, g, gd => by
    obtain ⟨F, h1, h2, h3, h4⟩ := i.reach o.1 g gd
    obtain ⟨F', h5, h6, h7, h8⟩ := j.reach o.2 h3 fun d hd => (gd d hd).mono (Finset.coe_subset.2 h1)
    cases x with
    | num z => cases e
    | ptr p =>
      have sub : (↑F' : Set ℕ) ⊆ ↑(insert p F') := Finset.coe_subset.2 (Finset.subset_insert _ _)
      refine ⟨insert p F', h1.trans (h5.trans (Finset.subset_insert _ _)), (Finset.card_insert_le _ _).trans (by simp only [Shape.size]; omega), fun q hq => ?_, fun q hq => by cases hq; simp⟩
      obtain rfl | hq := Finset.mem_insert.1 (Finset.mem_coe.1 hq)
      · exact ⟨u, v, e, (h4.mono (Finset.coe_subset.2 h5)).mono sub, h8.mono sub⟩
      · obtain ⟨u', v', e', h9, h10⟩ := h7 q (Finset.mem_coe.2 hq)
        exact ⟨u', v', e', h9.mono sub, h10.mono sub⟩

theorem Reaches.is (r : Reaches h ds B) (i : Is h x X) (o : X.Of ds) : Reaches h (x :: ds) (B + X.size) := by
  obtain ⟨G, h1, h2, h3⟩ := r
  obtain ⟨F, h4, h5, h6, h7⟩ := i.reach o h2 h3
  exact ⟨F, h5.trans (Nat.add_le_add_right h1 _), h6, by simpa using ⟨h7, fun d hd => (h3 d hd).mono (Finset.coe_subset.2 h4)⟩⟩

/-! ### Steps -/

theorem Lead.trans (a : Lead M ds W t s s') (b : Lead M ds W t' s' s'') : Lead M ds W (t + t') s s'' := by
  refine ⟨more a.1 b.1, fun i hi u hu => ?_⟩
  obtain l | l := Nat.le_total i t
  · exact a.2 i l u hu
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le l
    rw [steps_add, a.1] at hu
    exact b.2 j (by omega) u hu

theorem Lead.mono (a : Lead M ds W t s s') (l : W ≤ W') : Lead M ds W' t s s' := ⟨a.1, fun i hi u hu => (a.2 i hi u hu).mono (fun _ h => h) l⟩

/-- A new pair in a set without holes. -/
theorem Solid.new (g : Solid ↑G h) (hu : InS ↑G u) (hv : InS ↑G v) : ∃ F : Finset ℕ, G ⊆ F ∧ F.card ≤ G.card + 1 ∧ Solid ↑F (Final.cons h u v).1 ∧ InS ↑F (Final.cons h u v).2 := by
  have t : Twins ↑G ∅ (num 0) h h := ⟨rfl, g, fun _ _ => rfl, fun _ h => h.elim⟩
  obtain ⟨t', -, i⟩ := t.cons hu hv
  exact ⟨insert h.size G, Finset.subset_insert _ _, Finset.card_insert_le _ _, by rw [Finset.coe_insert]; exact t'.data, by rw [Finset.coe_insert]; exact i⟩

/-- The registers are in `G`. -/
structure SInv (G : Finset ℕ) (s : Final.State) : Prop where
  solid : Solid ↑G s.heap
  code : InS ↑G s.code
  val : InS ↑G s.val
  stack : InS ↑G s.stack

/-- One step reaches at most three more pairs. -/
theorem SInv.step (i : SInv G s) (r : StepR M s s') : ∃ F, G ⊆ F ∧ F.card ≤ G.card + 3 ∧ SInv F s' := by
  obtain ⟨g, ic, ix, ik⟩ := i
  have old : ∀ {s'}, SInv G s' → ∃ F, G ⊆ F ∧ F.card ≤ G.card + 3 ∧ SInv F s' := fun i => ⟨G, subset_rfl, by omega, i⟩
  have up : ∀ {F : Finset ℕ} {w : Word}, G ⊆ F → InS ↑G w → InS ↑F w := fun l i => i.mono (Finset.coe_subset.2 l)
  cases r with
  | quote e => exact old ⟨g, ic, (g.at ic e).2, ik⟩
  | seq e e1 =>
    obtain ⟨ha, hb⟩ := g.at (g.at ic e).2 e1
    obtain ⟨F, l, n, g', i⟩ := g.new (InS.num 0) hb
    obtain ⟨F', l', n', g'', i'⟩ := g'.new i (up l ik)
    exact ⟨F', l.trans l', by omega, g'', up (l.trans l') ha, up (l.trans l') ix, i'⟩
  | both e e1 =>
    obtain ⟨ha, hb⟩ := g.at (g.at ic e).2 e1
    obtain ⟨F₀, l₀, n₀, g₀, i₀⟩ := g.new hb ix
    obtain ⟨F, l, n, g', i⟩ := g₀.new (InS.num 1) i₀
    obtain ⟨F', l', n', g'', i'⟩ := g'.new i (up (l₀.trans l) ik)
    have l := (l₀.trans l).trans l'
    exact ⟨F', l, by omega, g'', up l ha, up l ix, i'⟩
  | branch e e1 e2 =>
    obtain ⟨ha, hb⟩ := g.at (g.at ic e).2 e1
    exact old ⟨g, by dsimp only; split_ifs <;> assumption, (g.at ix e2).2, ik⟩
  | call e e1 e2 => exact old ⟨g, (g.at (g.at ix e1).1 e2).1, ix, ik⟩
  | prim e e1 => exact old ⟨g, ic, (prim_twin (D := ↑G) (K := ∅) (k₀ := num 0) ⟨rfl, g, fun _ _ => rfl, fun _ h => h.elim⟩ ix e1).2, ik⟩
  | stay => exact old ⟨g, ic, ix, ik⟩
  | ret0 e e1 =>
    obtain ⟨hf, hr⟩ := g.at ik e
    exact old ⟨g, (g.at hf e1).2, ix, hr⟩
  | ret1 e e1 e2 =>
    obtain ⟨hf, hr⟩ := g.at ik e
    obtain ⟨hb, hy⟩ := g.at (g.at hf e1).2 e2
    obtain ⟨F, l, n, g', i⟩ := g.new (InS.num 2) ix
    obtain ⟨F', l', n', g'', i'⟩ := g'.new i (up l hr)
    exact ⟨F', l.trans l', by omega, g'', up (l.trans l') hb, up (l.trans l') hy, i'⟩
  | ret2 e e1 =>
    obtain ⟨hf, hr⟩ := g.at ik e
    obtain ⟨F, l, n, g', i⟩ := g.new (g.at hf e1).2 ix
    exact ⟨F, l, by omega, g', up l ic, i, up l hr⟩

theorem sinv_steps : ∀ (m : ℕ) {G : Finset ℕ} {s s' : Final.State}, SInv G s → Final.steps M m s = some s' → ∃ F, G ⊆ F ∧ F.card ≤ G.card + 3 * m ∧ SInv F s'
  | 0, G, _, _, i, e => by cases e; exact ⟨G, subset_rfl, by simp, i⟩
  | m + 1, G, s, s', i, e => by
    obtain ⟨s₁, h1, h2⟩ := Option.bind_eq_some_iff.1 (show (Final.step M s).bind _ = some s' from e)
    obtain ⟨F, l, n, i'⟩ := i.step (step_cases h1)
    obtain ⟨F', l', n', i''⟩ := sinv_steps m i' h2
    exact ⟨F', l.trans l', by omega, i''⟩

/-- **A bound at the start is enough** for the next `m` steps. -/
theorem Reaches.lead (r : Reaches s.heap (s.code :: s.val :: s.stack :: ds) B) (e : Final.steps M m s = some s') : Lead M ds (B + 3 * m) m s s' := by
  obtain ⟨G, h1, h2, h3⟩ := r
  refine ⟨e, fun i hi u hu => ?_⟩
  obtain ⟨F, l, n, i'⟩ := sinv_steps i ⟨h2, h3 _ (by simp), h3 _ (by simp), h3 _ (by simp)⟩ hu
  refine within_iff.2 ⟨F, by omega, fun d hd => ?_, i'.solid.closed⟩
  simp only [List.mem_cons] at hd
  obtain rfl | rfl | rfl | hd := hd
  exacts [i'.code, i'.val, i'.stack, fun a e => l (h3 d (by simp [hd]) a e)]

/-- The word that says `call` does not matter. -/
theorem Lead.call {cw ca k : Word} (a : Lead M ds W t ⟨h, true, cw, x, k⟩ s') (b : s'.busy = false) (i : Rep h cw call) (j : Rep h ca call) :
    Lead M ds (V.pairs call + W) t ⟨h, true, ca, x, k⟩ s' := by
  obtain ⟨d, h1, -⟩ := code_at i
  obtain ⟨d', h2, -⟩ := code_at j
  have same : Final.step M ⟨h, true, ca, x, k⟩ = Final.step M ⟨h, true, cw, x, k⟩ := by simp [Final.step, Final.State.get, h1, h2]
  have eq : ∀ i, Final.steps M (i + 1) ⟨h, true, ca, x, k⟩ = Final.steps M (i + 1) ⟨h, true, cw, x, k⟩ := fun i => by simp only [Final.steps, same]
  cases t with
  | zero => cases a.1; cases b
  | succ t =>
    refine ⟨(eq t).trans a.1, fun i hi u hu => ?_⟩
    cases i with
    | zero =>
      cases hu
      obtain ⟨F, f1, f2, f3⟩ := within_iff.1 (a.2 0 (Nat.zero_le _) _ rfl)
      obtain ⟨F', g1, g2, g3⟩ := within_iff.1 (Rep.within call ca j)
      refine within_iff.2 ⟨F' ∪ F, (Finset.card_union_le _ _).trans (Nat.add_le_add g1 f1), fun d hd => ?_, fun a ha p hp b hb => ?_⟩
      · obtain rfl | hd := List.mem_cons.1 hd
        · exact (g2 _ (by simp)).mono Finset.subset_union_left
        · exact (f2 d (List.mem_cons_of_mem _ hd)).mono Finset.subset_union_right
      · exact Finset.mem_union.2 ((Finset.mem_union.1 ha).imp (fun ha => g3 a ha p hp b hb) fun ha => f3 a ha p hp b hb)
    | succ i => exact (a.2 (i + 1) hi u ((eq i).symm.trans hu)).mono (fun _ h => h) (Nat.le_add_left _ _)

end RangeLIS.Machine.Under
