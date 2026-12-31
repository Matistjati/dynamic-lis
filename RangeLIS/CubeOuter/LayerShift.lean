module

public import RangeLIS.CubeOuter.LayerTrees

/-!
# One layer of pivots: the profile changes on an interval

* `keep_ok`: if no end of the interval is in the window, the profile moved by a constant at all thresholds of the window (`SkipStmt`); then every
  row of every tree moved by the same amount, and the old state is right (first clause of `TreeGood`).
* `gains_ok`: in the state with the larger profile, the weight of a pivot is larger than in the other state exactly if both extreme thresholds are
  in the interval (`ExternalStmt`). Both grow with the number of the pivot (`SweepStmt`; for the least one because the larger profile steps at the
  start of the interval), so these pivots are an interval, and two binary searches find it.
* `shift_ok`: the state after `shift`. The two profiles differ at the first value of the interval, and this tells which one is larger, that is,
  whether the old or the new first trees are right for it.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter.O3

open WaveLIS DirectLIS RangeLIS RangeLIS.Steps CubeBlock

variable {σ τ : Type} {n κ : ℕ} {l r : ℤ} {w : Win} {V : Finset ℤ} {D D' : ℤ → ℤ} {X Z : Grid} {ps : List Point} {base news : List ℤ}
  {d : ℤ → Steps ℤ} {p q : Point} {O : LegOps σ} {E : TreeOps τ} {einv : (ℤ → ℤ → Option ℤ) → List ℤ → τ → Prop} {PL PT : Price}
  {linv : σ → Win → Grid → List Point → ℕ → Prop} {W : ℕ → ℤ} {f : Front σ τ} {s : Layer σ τ} {S : Sit} {I : Jump}

theorem Scene.change (h : Scene n l r w V D Z ps base news) (hD : IsProfile D') : Scene n l r w V D' Z ps base news :=
  { h with prof := hD }

/-! ### No end of the interval in the window -/

/-- The profile moved by a constant in the window. -/
def Level (w : Win) (D D' : ℤ → ℤ) : Prop := ∀ i i', i ≤ i' → w.Covers i i' → D' i - D i = D' i' - D i'

theorem level (hK : SkipStmt) {hi : ℤ → ℤ} (hm : Moves D D' hi I) (h1 : ¬ w.Holds I.first) (h2 : ∀ b ∈ I.stop, ¬ w.Holds b) : Level w D D' := by
  intro i i' ii hc
  have := hK w I i i' h1 h2 ii hc
  rcases hm.2.2 with ⟨h, -⟩ | ⟨h, -⟩
  · rw [h i, h i', this]; ring
  · rw [h i, h i', this]; ring

theorem first_level (h : Level w D D') {rows : List ℤ} (hr : ∀ v ∈ rows, w.Holds v) (hp : ∀ p ∈ ps, w.Holds p.2) :
    Marked (firstM D Z l ps) (firstM D' Z l ps) rows [] := by
  refine ⟨fun v _ j => firstM_none, ?_⟩
  intro v hv v' hv' vv _ j x y x' y' h1 h2 h3 h4
  obtain ⟨p, e, _, _, rfl⟩ := firstM_some h1
  obtain ⟨p2, e2, _, k, rfl⟩ := firstM_some h2
  obtain ⟨p3, e3, _, _, rfl⟩ := firstM_some h3
  obtain ⟨p4, e4, _, _, rfl⟩ := firstM_some h4
  rw [e] at e2 e3 e4; cases e2; cases e3; cases e4
  have := h (v - 1) (v' - 1) (by omega) ⟨held_low (hr v hv), fun b hb => by have := (hp p (List.mem_of_getElem? e)).2 b hb; omega⟩
  unfold entry; omega

theorem weigh_level (h : Level w D D') (hs : Scene n l r w V D Z ps base news) {W' : ℕ → ℤ} (hW : Weigh w D Z l ps W) (hW' : Weigh w D' Z l ps W')
    {t : ℕ} (e : ps[t]? = some p) : W' t - W t = D' p.2 - D p.2 := by
  have hp := (hs.piv p (List.mem_of_getElem? e)).2.1.2
  obtain ⟨i, ⟨⟨a, b⟩, c⟩, g⟩ := hW t p e
  obtain ⟨i', ⟨⟨a', b'⟩, c'⟩, g'⟩ := hW' t p e
  have h1 := h i p.2 b ⟨a, hp⟩
  have h2 := h i' p.2 b' ⟨a', hp⟩
  have h3 := c i' a' b'
  have h4 := c' i a b
  unfold entry at *
  omega

theorem second_level (hl : Level w D D') (sc : Scene n l r w V D Z ps base news) {W' : ℕ → ℤ} (hW : Weigh w D Z l ps W) (hW' : Weigh w D' Z l ps W') :
    Marked (secondM W Z r w ps) (secondM W' Z r w ps) (nums ps.length) [] := by
  have hp : ∀ p ∈ ps, w.Holds p.2 := fun p hp => (sc.piv p hp).2.1
  constructor
  · intro v hv j
    obtain ⟨t, ht, rfl⟩ := mem_nums.1 hv
    have e := List.getElem?_eq_getElem ht
    rw [secondM_at e, secondM_at e]
    split_ifs <;> simp
  · intro v hv v' hv' vv _ j x y x' y' h1 h2 h3 h4
    obtain ⟨t, ht, rfl⟩ := mem_nums.1 hv
    obtain ⟨t', ht', rfl⟩ := mem_nums.1 hv'
    have e := List.getElem?_eq_getElem ht
    have e' := List.getElem?_eq_getElem ht'
    rw [secondM_at e] at h1 h3
    rw [secondM_at e'] at h2 h4
    split_ifs at h1 h2 h3 h4
    cases h1; cases h2; cases h3; cases h4
    have a := weigh_level hl sc hW hW' e
    have a' := weigh_level hl sc hW hW' e'
    have b := hp _ (List.getElem_mem ht)
    have b' := hp _ (List.getElem_mem ht')
    have := hl _ _ (stairs_nw sc.stairs (by exact_mod_cast vv) e e').2 ⟨fun x hx => (b.1 x hx).le, b'.2⟩
    omega

theorem keep_ok (hT : TreeGood E einv PT) (hE : EndsStmt) (h : LayerInv O linv einv PL n l r s S) (hD : IsProfile D') (hl : Level S.w S.D D') :
    LayerInv O linv einv PL n l r s { S with D := D' } := by
  have sc := h.scene
  have hp : ∀ p ∈ S.ps, S.w.Holds p.2 := fun p hp => (sc.piv p hp).2.1
  refine ⟨h.sorted, sc.change hD, h.newA, h.nums, h.numA, h.age, h.legs, ⟨h.sees.legs, h.sees.arr, ?_, ?_⟩, ?_⟩
  · exact hT.1 _ _ _ _ h.sees.old (first_level hl (fun v hv => (sc.held v ((sc.mem v).2 (Or.inl hv))).1) hp)
  · exact hT.1 _ _ _ _ h.sees.new (first_level hl (fun v hv => (sc.held v ((sc.mem v).2 (Or.inr hv))).1) hp)
  · obtain ⟨W, hW, h2⟩ := h.second
    obtain ⟨W', hW'⟩ := weigh_ex hE (sc.change hD)
    exact ⟨W', hW', hT.1 _ _ _ _ h2 (second_level hl sc hW hW')⟩

/-! ### The pivots whose weight changes -/

theorem profile_unit (h : IsProfile D) (i : ℤ) : D i ≤ D (i - 1) + 1 := by
  obtain ⟨s, hs⟩ := h
  rw [hs, hs]
  have : s.filter (· ≤ i) ⊆ insert i (s.filter (· ≤ i - 1)) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_insert] at hx ⊢
    by_cases x = i
    · exact Or.inl ‹_›
    · exact Or.inr ⟨hx.1, by omega⟩
  exact_mod_cast (Finset.card_le_card this).trans (Finset.card_insert_le _ _)

theorem full_at (h : full I = true) : I.At I.first := by
  unfold full at h
  refine ⟨le_rfl, fun b hb => ?_⟩
  have hb : I.stop = some b := hb
  simpa [hb] using h

/-- The larger profile steps at the start of the interval. -/
theorem raised_step (hD : IsProfile D) (hD' : IsProfile D') (h : Raised D D' (some I)) (hf : full I = true) : D' I.first = D' (I.first - 1) + 1 := by
  have a := h I.first
  have b := h (I.first - 1)
  rw [S5.bump_some, ite_eq_left (full_at hf)] at a
  rw [S5.bump_some, ite_eq_right fun h => by have := h.1; omega] at b
  have := S5.profile_mono hD (show I.first - 1 ≤ I.first by omega)
  have := profile_unit hD' I.first
  omega

/-- Price of the two searches. -/
def cG (PL PT : Price) (n κ : ℕ) : ℕ := 2 * (lg n * (cW PL PT n κ + 1) + 1)

theorem gains_ok (hT : TreeGood E einv PT) (hR : RowsStmt) (hS : SweepStmt) (hX : ExternalStmt) (h : Scene n l r w V D' Z ps base news)
    (hf : Sees O einv PL n l r w D' Z ps base news f) (hd : Reads D' d κ) (hD : IsProfile D) (hr : Raised D D' (some I)) (hI : full I = true)
    {W' : ℕ → ℤ} (hW : Weigh w D Z l ps W) (hW' : Weigh w D' Z l ps W') :
    (0 ≤ (gains O E d f I).val.1 ∧ 0 ≤ (gains O E d f I).val.2 ∧ ∀ t < ps.length,
      W' t = W t + if (gains O E d f I).val.1 ≤ t ∧ (t : ℤ) < (gains O E d f I).val.2 then 1 else 0) ∧
    (gains O E d f I).cost ≤ cG PL PT n κ := by
  have sz : f.ps.size = ps.length := by rw [hf.arr]; simp
  have hn := h.size
  have wt : ∀ i : ℤ, 0 ≤ i → i ≤ (f.ps.size : ℤ) - 1 → ∃ p, ps[i.toNat]? = some p ∧
      Ends w.a V D' Z l p (weight O E d f i.toNat).val ∧ (weight O E d f i.toNat).cost ≤ cW PL PT n κ := by
    intro i h0 h1
    have ht : i.toNat < ps.length := by omega
    exact ⟨_, List.getElem?_eq_getElem ht, weight_ok hT hR h hf hd (List.getElem?_eq_getElem ht)⟩
  -- a test on the weights that is preserved by moving on
  have search : ∀ (g : Found → Bool), (∀ (i j : ℕ) (p q : Point), i ≤ j → ps[i]? = some p → ps[j]? = some q →
      ∀ a b, Ends w.a V D' Z l p a → Ends w.a V D' Z l q b → g a = true → g b = true) →
      let c := K3.first 0 ((f.ps.size : ℤ) - 1) fun t => do let x ← weight O E d f t.toNat; return g x
      0 ≤ c.val ∧ (∀ t < ps.length, g (weight O E d f t).val = true ↔ c.val ≤ t) ∧ c.cost ≤ lg n * (cW PL PT n κ + 1) + 1 := by
    intro g hg c
    have up : K3.Up 0 ((f.ps.size : ℤ) - 1) fun t => do let x ← weight O E d f t.toNat; return g x := by
      intro i j h0 ij h1 k
      obtain ⟨p, e, a, -⟩ := wt i h0 (by omega)
      obtain ⟨q, e', b, -⟩ := wt j (by omega) h1
      exact hg _ _ p q (by omega) e e' _ _ a b k
    refine ⟨(K3.first_range _ (by omega)).1, fun t ht => ?_, K3.first_cost_le (by omega) fun i h0 h1 => ?_⟩
    · have := K3.first_iff up (i := t) (by omega) (by omega)
      simpa using this
    · obtain ⟨p, e, a, b⟩ := wt i h0 h1
      simpa using b
  have sweep : ∀ (i j : ℕ) p q, i ≤ j → ps[i]? = some p → ps[j]? = some q → ∀ a b, Ends w.a V D' Z l p a → Ends w.a V D' Z l q b →
      a.hi ≤ b.hi ∧ (I.first ≤ a.lo → I.first ≤ b.lo) := fun i j p q ij e e' a b ha hb => by
    have := hS w.a V D' Z l I.first p q a b h.prof h.sorted (h.rowsAt (List.mem_of_getElem? e)) (stairs_nw h.stairs ij e e') ha hb
    exact ⟨this.1, this.2 (Or.inr (raised_step hD h.prof hr hI))⟩
  obtain ⟨a0, a1, a2⟩ := search (fun x => decide (I.first ≤ x.lo)) fun i j p q ij e e' a b ha hb k => by
    simp only [decide_eq_true_eq] at k ⊢; exact (sweep i j p q ij e e' a b ha hb).2 k
  have key : ∀ t < ps.length, W' t = W t + if I.first ≤ (weight O E d f t).val.lo ∧ ∀ b ∈ I.stop, (weight O E d f t).val.hi < b then 1 else 0 := by
    intro t ht
    have e := List.getElem?_eq_getElem ht
    have en := (weight_ok hT hR h hf hd e).1
    have := hX w.a V D D' I Z l (W t) _ _ hD h.prof hr h.sorted (h.rowsAt (List.getElem_mem ht)) en (hW t _ e)
    rw [S5.isBest_unique (ends_best en) (hW' t _ e)] at this
    have le := (en.2.2.2 _ en.1).1
    have iff : (I.At (weight O E d f t).val.lo ∧ I.At (weight O E d f t).val.hi) ↔
        (I.first ≤ (weight O E d f t).val.lo ∧ ∀ b ∈ I.stop, (weight O E d f t).val.hi < b) :=
      ⟨fun h => ⟨h.1.1, h.2.2⟩, fun h => ⟨⟨h.1, fun b hb => le.trans_lt (h.2 b hb)⟩, h.1.trans le, h.2⟩⟩
    rw [iff] at this
    split_ifs with c
    · have := this.2.2 c; omega
    · have := this.1.resolve_right (mt this.2.1 c); omega
  simp only [decide_eq_true_eq] at a1
  cases hs : I.stop with
  | none =>
    simp only [gains, hs, val_bind, cost_bind, val_pure, cost_pure, cG]
    refine ⟨⟨a0, by omega, fun t ht => ?_⟩, by omega⟩
    rw [key t ht, hs]
    have := a1 t ht
    simp only [this]
    simp [show (t : ℤ) < f.ps.size by omega]
  | some b =>
    obtain ⟨b0, b1, b2⟩ := search (fun x => decide (b ≤ x.hi)) fun i j p q ij e e' x y ha hb k => by
      simp only [decide_eq_true_eq] at k ⊢; exact k.trans (sweep i j p q ij e e' x y ha hb).1
    simp only [decide_eq_true_eq] at b1
    simp only [gains, hs, val_bind, cost_bind, val_pure, cost_pure, cG]
    refine ⟨⟨a0, b0, fun t ht => ?_⟩, by omega⟩
    rw [key t ht, hs]
    have h1 := a1 t ht
    have h2 := b1 t ht
    simp only [h1, Option.mem_def, Option.some.injEq, forall_eq', ← not_le, h2]

end DynLIS.CubeOuter.O3
