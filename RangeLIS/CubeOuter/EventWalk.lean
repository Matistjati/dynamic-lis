module

public import RangeLIS.CubeOuter.EventFind

/-!
# The walk, values and steps

`Tips` adds to `Sees` what the walk needs of a probe: if the least winner is below the new value and no short window sees it, then the probe names a
pivot from the finite set `Ps` that is on a best chain, its second half can be read, and the columns where it grew are known.

*Fuel.* An item is a pivot of `Ps`, or a short window. It is open at `q` if it could be responsible at some key from `q` on: the pivot is on a
best chain there and its window reaches it; the short window reaches it. One step of the walk (`step_spec`) goes from `q` to a key from which on its
item is not open any more, and no item opens again. So the number of open items (`left`) goes down in every step, and a walk with more fuel than
items ends by itself (`walk_spec`).
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter.O6

open WaveLIS DirectLIS RangeLIS RangeLIS.Steps

/-- What a result of the walk from `q` says about the property `G`. -/
def Finding (S : Finset ℤ) (G : ℤ → Prop) (q : ℤ) : Option ℤ → Prop
  | none => ∀ j ∈ S, q ≤ j → ¬ G j
  | some j => j ∈ S ∧ G j

/-- What one step from `q` says; `Φ` goes down. -/
def Moved (S : Finset ℤ) (G I : ℤ → Prop) (Φ : ℤ → ℕ) (q : ℤ) : Next → Prop
  | .stop => ∀ j ∈ S, q ≤ j → ¬ G j
  | .hit j => j ∈ S ∧ G j
  | .go q' => q' ∈ S ∧ I q' ∧ Φ q' < Φ q ∧ ∀ j ∈ S, q ≤ j → j < q' → ¬ G j

theorem walk_spec {step : ℤ → Run Next} {S : Finset ℤ} {G I : ℤ → Prop} {Φ : ℤ → ℕ} {c : ℕ}
    (h : ∀ q ∈ S, I q → (step q).cost ≤ c ∧ Moved S G I Φ q (step q).val) :
    ∀ k q, q ∈ S → I q → Φ q < k → (walkS step k q).cost ≤ k * (c + 1) + 1 ∧ Finding S G q (walkS step k q).val := by
  intro k
  induction k with
  | zero => intro q _ _ lt; omega
  | succ k ih =>
    intro q qS iq lt
    obtain ⟨hc, m⟩ := h q qS iq
    simp only [walkS, val_bind, cost_bind, cost_tick, add_mul, one_mul]
    cases e : (step q).val with
    | stop => rw [e] at m; exact ⟨by simp only [cost_pure]; omega, m⟩
    | hit j => rw [e] at m; exact ⟨by simp only [cost_pure]; omega, m⟩
    | go q' =>
      rw [e] at m
      obtain ⟨c', f⟩ := ih q' m.1 m.2.1 (by have := m.2.2.1; omega)
      refine ⟨by simp only; omega, ?_⟩
      simp only
      cases e' : (walkS step k q').val with
      | some j => rw [e'] at f; exact f
      | none =>
        rw [e'] at f
        intro j jS qj
        rcases lt_or_ge j q' with a | a
        · exact m.2.2.2 j jS qj a
        · exact f j jS a

/-! ### Items -/

/-- A pivot, with its window and the number of its layer. -/
abbrev Item := Win × ℕ × Point

variable {S V : Finset ℤ} {κ A : ℕ} {E : Look} {D : ℤ → ℤ} {lo hi : Grid} {z : Point} {l r : ℤ} {f f' : ℤ → Found}

/-- The pivot is on a best chain at the column `j`, and its window reaches it. -/
def On (D : ℤ → ℤ) (lo : Grid) (l r : ℤ) (f : ℤ → Found) (x : Item) (j : ℤ) : Prop :=
  x.1.Covers x.2.2.2 j ∧ x.2.2.2 ≤ j ∧ ∀ W, IsBest none D lo l x.2.2 W → W + score lo x.2.2 (r, j) = (f j).value

/-- The tip names a pivot of `Ps` that is on a best chain at `q`; its second half can be read, and where it grew. -/
structure Tipped (E : Look) (D : ℤ → ℤ) (lo hi : Grid) (l r : ℤ) (f : ℤ → Found) (Ps : Finset Item) (A : ℕ) (q : ℤ) (u : Tip) : Prop where
  mem : (u.win, u.q, u.p) ∈ Ps
  covers : u.win.Covers u.p.2 q
  below : u.p.2 ≤ q
  best : IsBest none D lo l u.p u.W
  on : u.W + score lo u.p (r, q) = (f q).value
  half : ∀ j, u.p.2 ≤ j → u.win.Covers u.p.2 j → (E.half u j).val = score lo u.p (r, j) ∧ (E.half u j).cost ≤ A
  gain : (E.gain u).cost ≤ A ∧ ∀ j, u.p.2 ≤ j → u.win.Covers u.p.2 j → score hi u.p (r, j) = score lo u.p (r, j) + bump (E.gain u).val j

structure Tips (E : Look) (S : Finset ℤ) (D : ℤ → ℤ) (lo hi : Grid) (z : Point) (l r : ℤ) (f : ℤ → Found) (Ps : Finset Item) (A : ℕ) :
    Prop where
  strip : ∀ x ∈ Ps, l ≤ x.2.2.1 ∧ x.2.2.1 ≤ r
  tip : ∀ q ∈ S, z.2 ≤ q → (f q).lo < z.2 → (∀ x ∈ E.shorts, ¬ x.1.Covers (f q).lo q) →
    ∃ u, (E.lo q).val.2 = some u ∧ Tipped E D lo hi l r f Ps A q u

open Classical in
/-- The number of open items. -/
noncomputable def left (E : Look) (S : Finset ℤ) (D : ℤ → ℤ) (lo : Grid) (l r : ℤ) (f : ℤ → Found) (Ps : Finset Item) (q : ℤ) : ℕ :=
  (Ps.filter fun x => ∃ j ∈ S, q ≤ j ∧ On D lo l r f x j).card +
    ((E.shorts.map Prod.fst).toFinset.filter fun w => ∃ j ∈ S, q ≤ j ∧ ∀ b ∈ w.b, j ≤ b).card

theorem left_le (Ps : Finset Item) (q : ℤ) : left E S D lo l r f Ps q ≤ Ps.card + E.shorts.length := by
  classical
  exact add_le_add (Finset.card_filter_le _ _) ((Finset.card_filter_le _ _).trans ((List.toFinset_card_le _).trans (by simp)))

/-- Moving on closes items; if one closes, the number goes down. -/
theorem left_lt {Ps : Finset Item} {q q' : ℤ} (qq : q ≤ q')
    (h : (∃ x ∈ Ps, (∃ j ∈ S, q ≤ j ∧ On D lo l r f x j) ∧ ∀ j ∈ S, q' ≤ j → ¬ On D lo l r f x j) ∨
      ∃ x ∈ E.shorts, (∃ j ∈ S, q ≤ j ∧ ∀ b ∈ x.1.b, j ≤ b) ∧ ∀ j ∈ S, q' ≤ j → ¬ ∀ b ∈ x.1.b, j ≤ b) :
    left E S D lo l r f Ps q' < left E S D lo l r f Ps q := by
  classical
  have s₁ : (Ps.filter fun x => ∃ j ∈ S, q' ≤ j ∧ On D lo l r f x j) ⊆ Ps.filter fun x => ∃ j ∈ S, q ≤ j ∧ On D lo l r f x j :=
    Finset.monotone_filter_right _ fun x _ ⟨j, jS, a, b⟩ => ⟨j, jS, qq.trans a, b⟩
  have s₂ : ((E.shorts.map Prod.fst).toFinset.filter fun w => ∃ j ∈ S, q' ≤ j ∧ ∀ b ∈ w.b, j ≤ b) ⊆
      (E.shorts.map Prod.fst).toFinset.filter fun w => ∃ j ∈ S, q ≤ j ∧ ∀ b ∈ w.b, j ≤ b :=
    Finset.monotone_filter_right _ fun x _ ⟨j, jS, a, b⟩ => ⟨j, jS, qq.trans a, b⟩
  unfold left
  rcases h with ⟨x, hx, a, b⟩ | ⟨x, hx, a, b⟩
  · refine add_lt_add_of_lt_of_le (Finset.card_lt_card ⟨s₁, fun c => ?_⟩) (Finset.card_le_card s₂)
    obtain ⟨j, jS, k, o⟩ := (Finset.mem_filter.mp (c (Finset.mem_filter.mpr ⟨hx, a⟩))).2
    exact b j jS k o
  · refine add_lt_add_of_le_of_lt (Finset.card_le_card s₁) (Finset.card_lt_card ⟨s₂, fun c => ?_⟩)
    have m : x.1 ∈ (E.shorts.map Prod.fst).toFinset := by simp only [List.mem_toFinset, List.mem_map]; exact ⟨x, hx, rfl⟩
    obtain ⟨j, jS, k, o⟩ := (Finset.mem_filter.mp (c (Finset.mem_filter.mpr ⟨m, a⟩))).2
    exact b j jS k o

/-! ### One step -/

/-- The pivot of the tip is not responsible at `s`, or `s` is after its window. -/
def Off (lo : Grid) (r : ℤ) (f : ℤ → Found) (u : Tip) (q s : ℤ) : Prop :=
  q < s ∧ ((∃ b ∈ u.win.b, b < s) ∨ u.W + score lo u.p (r, s) ≠ (f s).value)

theorem off_spec (h : Sees E S V D lo hi z l r f f' κ A) {Ps : Finset Item} (hs : ∀ x ∈ Ps, l ≤ x.2.2.1 ∧ x.2.2.1 ≤ r) {q : ℤ} {u : Tip}
    (t : Tipped E D lo hi l r f Ps A q u) :
    (∀ s, ((leftS E u q s).val = true ↔ Off lo r f u q s) ∧ (leftS E u q s).cost ≤ 2 * A + 1) ∧
      ∀ s s', s ≤ s' → Off lo r f u q s → Off lo r f u q s' := by
  obtain ⟨lp, pr⟩ := hs _ t.mem
  constructor
  · intro s
    obtain ⟨e, c⟩ := h.lo_eq s
    simp only [leftS, val_bind, cost_bind, cost_tick, val_ite, cost_ite, upTo_iff]
    split_ifs with k k'
    · exact ⟨⟨fun p => absurd p (by simp), fun p => absurd p.1 k.not_gt⟩, by simp⟩
    · obtain ⟨e', c'⟩ := t.half s (t.below.trans (not_le.1 k).le) ⟨t.covers.1, k'⟩
      simp only [val_pure, cost_pure, e, e', decide_eq_true_eq]
      refine ⟨⟨fun o => ⟨not_le.1 k, .inr o⟩, fun o => o.2.resolve_left ?_⟩, by omega⟩
      rintro ⟨b, hb, lt⟩
      exact lt.not_ge (k' b hb)
    · push Not at k'
      exact ⟨⟨fun _ => ⟨not_le.1 k, .inl k'⟩, fun _ => by simp⟩, by simp⟩
  · rintro s s' ss ⟨qs, o⟩
    refine ⟨qs.trans_le ss, ?_⟩
    rcases o with ⟨b, hb, lt⟩ | o
    · exact .inl ⟨b, hb, lt.trans_le ss⟩
    · exact .inr (h.scene.once lp pr t.below t.best t.on qs.le ss o)

/-- The steps of one step. -/
def stepCost (κ A n : ℕ) : ℕ := A + (n + 1) + κ * 2 + κ * (2 * A + 2) + κ * (κ * 2 + 2) + A + κ * 2 + (3 * (2 * A + 3) + 1)

theorem gainKey_spec {find : Finder} (hf : Finds S find κ) (o : Option Jump) (q : ℤ) : (gainKeyS find o q).cost ≤ κ * 2 ∧
    ∀ I ∈ o, Least S (fun s => q ≤ s ∧ I.first ≤ s) (gainKeyS find o q).val := by
  cases o with
  | none => simp [gainKeyS]
  | some I =>
    have := find_spec (p := fun s => q ≤ s ∧ I.first ≤ s) (q := 1) hf (d := fun s => do
      tick
      return decide (q ≤ s) && decide (I.first ≤ s)) (fun s _ => by simp) fun _ _ _ _ ss k => ⟨k.1.trans ss, k.2.trans ss⟩
    refine ⟨this.1, ?_⟩
    rintro _ ⟨⟩
    exact this.2

theorem gainKey_mem {find : Finder} (hf : Finds S find κ) (o : Option Jump) (q j : ℤ) (h : (gainKeyS find o q).val = some j) : j ∈ S := by
  cases o with
  | none => simp [gainKeyS] at h
  | some I =>
    have := (gainKey_spec hf (some I) q).2 I rfl
    rw [h] at this
    exact this.1

theorem step_spec (hS : SweepStmt) (h : Sees E S V D lo hi z l r f f' κ A) {Ps : Finset Item} (ht : Tips E S D lo hi z l r f Ps A)
    (clear : ∀ x ∈ E.shorts, ∀ j ∈ S, Up f f' j → ¬ x.1.Covers (f j).lo j) {q : ℤ} (qS : q ∈ S) (zq : z.2 ≤ q) :
    (stepS E z.2 q).cost ≤ stepCost κ A E.shorts.length ∧
      Moved S (Up f f') (z.2 ≤ ·) (left E S D lo l r f Ps) q (stepS E z.2 q).val := by
  obtain ⟨e, c⟩ := h.lo_eq q
  unfold stepS stepCost
  simp only [val_bind, cost_bind, e]
  by_cases k : z.2 ≤ (f q).lo
  · simp only [k, ite_true, val_pure, cost_pure]
    exact ⟨by omega, fun j _ qj => h.scene.stop hS k qj⟩
  simp only [k, ite_false]
  obtain ⟨cc, cs, cn⟩ := cover_spec (i := (f q).lo) (q := q) (l := E.shorts)
  simp only [val_bind, cost_bind]
  cases ec : (coverS (f q).lo q E.shorts).val with
  | some w =>
    obtain ⟨cov, x, hx, rfl⟩ := cs _ ec
    have no := fun j (jS : j ∈ S) (qj : q ≤ j) => h.scene.skip hS (h.short x hx).1 (clear x hx) cov jS qj
    dsimp only
    cases eb : x.1.b with
    | none =>
      simp only [val_pure, cost_pure]
      exact ⟨by omega, fun j jS qj => no j jS qj (by simp [eb])⟩
    | some b =>
      obtain ⟨ca, va⟩ := after_spec h.find b
      simp only [val_bind, cost_bind, val_pure, cost_pure]
      refine ⟨by omega, ?_⟩
      cases ea : (afterS E.find b).val with
      | none =>
        rw [ea] at va
        exact fun j jS qj => no j jS qj (by rw [eb]; rintro _ ⟨⟩; exact not_lt.1 (va j jS))
      | some q' =>
        rw [ea] at va
        have qb : q ≤ b := cov.2 b eb
        refine ⟨va.1, zq.trans (qb.trans va.2.1.le), left_lt (qb.trans va.2.1.le) (.inr ⟨x, hx, ⟨q, qS, le_rfl, cov.2⟩, fun j _ qj a => ?_⟩),
          fun j jS qj jq => no j jS qj (by rw [eb]; rintro _ ⟨⟩; exact not_lt.1 fun lt => jq.not_ge (va.2.2 j jS lt))⟩
        exact (va.2.1.trans_le qj).not_ge (a b eb)
  | none =>
    obtain ⟨u, eu, t⟩ := ht.tip q qS zq (not_le.1 k) (cn ec)
    obtain ⟨lp, pr⟩ := ht.strip _ t.mem
    obtain ⟨os, om⟩ := off_spec h ht.strip t
    have fs := find_spec (p := Off lo r f u q) h.find (d := leftS E u q) (fun s _ => os s) fun s _ s' _ ss k => om s s' ss k
    have nq : ¬ Off lo r f u q q := fun k => k.1.ne rfl
    obtain ⟨cp, e', ep, eS, qe, ne, after⟩ := prev_spec h.find (fun s _ s' _ ss k => om s s' ss k) fs.2 qS nq
    obtain ⟨cg, vg⟩ := gainKey_spec h.find (E.gain u).val q
    obtain ⟨cr, sr, nr⟩ := first_spec (f := testS E) (c := 2 * A + 2)
      (l := [some q, (prevS E.find (E.find (leftS E u q)).val).val, (gainKeyS E.find (E.gain u).val q).val]) fun o _ => (test_spec h o).1
    have cf : (E.find (leftS E u q)).cost ≤ κ * (2 * A + 2) := fs.1
    have cw := t.gain.1
    simp only [List.length_cons, List.length_nil] at cr
    simp only [eu, val_bind, cost_bind]
    generalize firstS (testS E) _ = R at *
    -- between `q` and `e'` nothing grew if the tests failed
    have quiet : R.val = none → ∀ j ∈ S, q ≤ j → j ≤ e' → ¬ Up f f' j := by
      intro hn j jS qj je
      have t₁ := nr hn _ List.mem_cons_self
      have t₂ := nr hn _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have t₃ := nr hn _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      have tested : ∀ o, (testS E o).val = none → ∀ s, o = some s → ¬ Up f f' s := fun o ho => (test_spec h o).2.2 ho
      have within : ∀ j, q ≤ j → j ≤ e' → (∀ b ∈ u.win.b, j ≤ b) := by
        intro j _ je b hb
        by_contra! lt
        rcases qe.eq_or_lt with rfl | qe
        · exact lt.not_ge (je.trans (t.covers.2 b hb))
        · exact ne ⟨qe, .inl ⟨b, hb, lt.trans_le je⟩⟩
      have he : u.W + score lo u.p (r, e') = (f e').value := by
        rcases qe.eq_or_lt with rfl | qe
        · exact t.on
        · by_contra k; exact ne ⟨qe, .inr k⟩
      refine h.scene.hop lp pr t.below t.best t.on he (fun j qj je => t.gain.2 j (t.below.trans qj) ⟨t.covers.1, within j qj je⟩) qS eS
        (tested _ t₁ q rfl) (tested _ t₂ e' ep) ?_ jS qj je
      intro I hI s sS qs is least
      have v := vg I hI
      refine tested _ t₃ s ?_
      cases eg : (gainKeyS E.find (E.gain u).val q).val with
      | none => rw [eg] at v; exact absurd ⟨qs, is⟩ (v s sS)
      | some s' => rw [eg] at v; rw [le_antisymm (v.2.2 s sS ⟨qs, is⟩) (least s' v.1 v.2.1.1 v.2.1.2)]
    cases er : R.val with
    | some j =>
      obtain ⟨o, om, k⟩ := sr j er
      obtain ⟨eo, uj⟩ := (test_spec h o).2.1 j k
      refine ⟨by simp only [cost_pure]; omega, ?_, uj⟩
      rcases List.mem_cons.1 om with rfl | om
      · cases eo; exact qS
      rcases List.mem_cons.1 om with rfl | om
      · rw [ep] at eo; cases eo; exact eS
      · obtain rfl := List.mem_singleton.1 om
        exact gainKey_mem h.find _ q j eo
    | none =>
      simp only [val_pure, cost_pure]
      refine ⟨by omega, ?_⟩
      have v := fs.2
      cases en : (E.find (leftS E u q)).val with
      | none =>
        rw [en] at v
        exact fun j jS qj => quiet er j jS qj (not_lt.1 fun lt => v j jS (after j jS lt))
      | some q' =>
        rw [en] at v
        refine ⟨v.1, zq.trans v.2.1.1.le, left_lt v.2.1.1.le (.inl ⟨_, t.mem, ⟨q, qS, le_rfl, t.covers, t.below, fun W hW => ?_⟩, ?_⟩), ?_⟩
        · rw [S6.best_unique hW t.best]; exact t.on
        · intro j _ qj on
          rcases (om q' j qj v.2.1).2 with ⟨b, hb, lt⟩ | k
          · exact lt.not_ge (on.1.2 b hb)
          · exact k (on.2.2 _ t.best)
        · exact fun j jS qj jq => quiet er j jS qj (not_lt.1 fun lt => jq.not_ge (v.2.2 j jS (after j jS lt)))

end DynLIS.CubeOuter.O6
