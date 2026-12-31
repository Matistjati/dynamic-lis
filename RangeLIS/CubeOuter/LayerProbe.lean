module

public import RangeLIS.CubeOuter.LayerTrees

/-!
# One layer of pivots: a probe

`probe_ok`: the answer of `probe` satisfies `LayerProbe`, for `cP` steps. `t2` gives the least and the greatest pivot on a best chain. As the
target moves to the northwest both extreme thresholds grow (`SweepStmt`), so the least threshold is found at the least pivot and the greatest at
the greatest one. A threshold with a best chain through a pivot of the layer is a winner for that pivot, which lies between the two.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter.O3

open WaveLIS DirectLIS RangeLIS RangeLIS.Steps CubeBlock

variable {σ τ : Type} {n κ : ℕ} {l r : ℤ} {w : Win} {V : Finset ℤ} {D : ℤ → ℤ} {X : Grid} {ps : List Point}
  {d : ℤ → Steps ℤ} {p q : Point} {O : LegOps σ} {E : TreeOps τ} {einv : (ℤ → ℤ → Option ℤ) → List ℤ → τ → Prop} {PL PT : Price}
  {linv : σ → Win → Grid → List Point → ℕ → Prop} {W : ℕ → ℤ} {s : Layer σ τ} {S : Sit}

theorem ends_le {a : Option ℤ} {g : Found} (h : Ends a V D X l q g) : g.lo ≤ g.hi := (h.2.2.2 _ h.1).1

/-- A chain through a pivot is a chain. -/
theorem through (hX : Sorted X) {i j : ℤ} (h1 : l ≤ p.1) (h2 : i ≤ p.2) (h3 : p.1 ≤ r) (h4 : p.2 ≤ j) :
    entry D X l i p + score X p (r, j) ≤ entry D X l i (r, j) := by
  have := score_join hX (⟨h1, h2⟩ : ((l, i) : Point) ≤ p) (⟨h3, h4⟩ : p ≤ (r, j))
  unfold entry; omega

theorem second_some {x v j : ℤ} (hj : ∀ b ∈ w.b, j ≤ b) (hv : v ∈ nums ps.length) (h : secondM W X r w ps v j = some x) :
    ∃ (t : ℕ) (p : Point), v = t ∧ ps[t]? = some p ∧ p.2 ≤ j ∧ W t + score X p (r, j) = x := by
  obtain ⟨t, ht, rfl⟩ := mem_nums.1 hv
  have e := List.getElem?_eq_getElem ht
  rw [secondM_at e, clamp_eq hj] at h
  split_ifs at h with k
  exact ⟨t, _, rfl, e, k, Option.some.inj h⟩

/-- Price of a probe. -/
def cP (PL PT : Price) (n κ : ℕ) : ℕ := 2 * c2 PL PT n κ + 2 * cW PL PT n κ

theorem probe_ok (hT : TreeGood E einv PT) (hR : RowsStmt) (hE : EndsStmt) (hS : SweepStmt) (h : LayerInv O linv einv PL n l r s S)
    (hd : Reads S.D d κ) {j : ℤ} (hj : S.w.Covers j j) :
    LayerProbe l r S j (probe O E d s j).val ∧ (probe O E d s j).cost ≤ cP PL PT n κ := by
  obtain ⟨W, hW, h2⟩ := h.second
  have sc := h.scene
  have pt : ∀ {t : ℕ} {p : Point}, S.ps[t]? = some p → _ := fun {t p} e => sc.piv p (List.mem_of_getElem? e)
  have rd : ReadsM (secondM W (S.w.pts S.X l r) r S.w S.ps) (secondE O E d s.front) (O3.nums S.ps.length) {j} (cS PL PT n κ) := by
    rintro v hv j' rfl
    exact secondE_ok hT hR sc h.sees hd hW hv hj.2
  have ask := (hT.2 (2 * n + 1) (cS PL PT n κ) (secondM W (S.w.pts S.X l r) r S.w S.ps) (O3.nums S.ps.length)
    (by have := sc.size; rw [nums_length]; omega)).2 (secondE O E d s.front) s.t2 j
  have ha := ask false h2 rd
  have hb := ask true h2 rd
  have wt : ∀ {t : ℕ} {p : Point}, S.ps[t]? = some p → _ := fun {t p} e => weight_ok (d := d) (κ := κ) hT hR sc h.sees hd e
  have row : ∀ {t : ℕ} {p : Point}, S.ps[t]? = some p → p.2 ≤ j →
      secondM W (S.w.pts S.X l r) r S.w S.ps t j = some (W t + score (S.w.pts S.X l r) p (r, j)) := fun {t p} e k => by
    rw [secondM_at e, clamp_eq hj.2, ite_eq_left k]
  have num : ∀ {t : ℕ} {p : Point}, S.ps[t]? = some p → (t : ℤ) ∈ O3.nums S.ps.length := fun {t p} e =>
    mem_nums.2 ⟨t, (List.getElem?_eq_some_iff.1 e).1, rfl⟩
  have sw : ∀ {t t' : ℕ} {p p' : Point} {g g' : Found}, S.ps[t]? = some p → S.ps[t']? = some p' → t ≤ t' →
      Ends S.w.a S.V S.D (S.w.pts S.X l r) l p g → Ends S.w.a S.V S.D (S.w.pts S.X l r) l p' g' →
      g.hi ≤ g'.hi ∧ ∀ u ∈ S.V, u ≤ g.lo → u ≤ g'.lo := fun {t t' p p' g g'} e e' tt a a' => by
    have q := fun u => hS S.w.a S.V S.D (S.w.pts S.X l r) l u p p' g g' sc.prof sc.sorted (sc.rowsAt (List.mem_of_getElem? e))
      (stairs_nw sc.stairs tt e e') a a'
    exact ⟨(q 0).1, fun u hu => (q u).2 (Or.inl hu)⟩
  have pS : ∀ {t : ℕ} {p : Point}, S.ps[t]? = some p → score (S.w.pts S.X l r) p (r, j) = score S.X p (r, j) := fun {t p} e =>
    score_pts (pt e).2.2.1 (fun a ha => ((pt e).2.1.1 a ha).le) le_rfl hj.2
  simp only [probe, val_bind, cost_bind]
  generalize (E.ask (secondE O E d s.front) false s.t2 j).val = a at *
  generalize (E.ask (secondE O E d s.front) true s.t2 j).val = b at *
  match a, b, ha.1, hb.1 with
  | none, b, a1, _ =>
    refine ⟨⟨fun f t W h => (by cases h), ?_⟩, by simp only [cost_pure, cP, c2]; omega⟩
    rintro i _ ⟨p, hp, _, k, _⟩
    obtain ⟨t, e⟩ := List.mem_iff_getElem?.1 hp
    have := a1 _ (num e)
    rw [row e k] at this; cases this
  | some (x, v), none, ⟨a1, a2, _⟩, b1 => exact absurd (b1 v a1) (by rw [a2]; simp)
  | some (x, v), some (x', v'), ⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩ =>
    have xx : x' = x := by
      rcases a3 v' b1 x' b2 with h | h
      · rcases b3 v a1 x a2 with h' | h' <;> omega
      · exact h.1
    subst xx
    obtain ⟨t, p, rfl, e, k, y⟩ := second_some hj.2 a1 a2
    obtain ⟨t', p', rfl, e', k', y'⟩ := second_some hj.2 b1 b2
    obtain ⟨F, cF'⟩ := wt e
    obtain ⟨G, cG⟩ := wt e'
    simp only [Int.toNat_natCast, val_bind, cost_bind, val_pure, cost_pure]
    generalize (weight O E d s.front t).val = f at *
    generalize (weight O E d s.front t').val = g at *
    have tt : t ≤ t' := by
      rcases b3 _ a1 _ a2 with h | h
      · omega
      · simpa using h.2
    have fW : f.value = W t := S5.isBest_unique (ends_best F) (hW t p e)
    have gW : g.value = W t' := S5.isBest_unique (ends_best G) (hW t' p' e')
    have order := (sw e e' tt F G).1
    refine ⟨⟨?_, ?_⟩, by simp only [cP, c2]; omega⟩
    · rintro _ _ _ ⟨⟩
      refine ⟨(ends_le F).trans order, G.2.1.1.2.trans k', ?_, ?_, p, e, k, ?_, by rw [fW, ← pS e]; exact y⟩
      · have := through (D := S.D) sc.sorted (i := f.lo) (pt e).2.2.1 F.1.1.2 (pt e).2.2.2 k
        rw [entry_pts (q := (r, j)) F.1.1.1 le_rfl hj.2, F.2.2.1] at this
        simp only; omega
      · have h' := through (D := S.D) sc.sorted (i := g.hi) (pt e').2.2.1 G.2.1.1.2 (pt e').2.2.2 k'
        have h3 := G.2.1.2 g.lo G.1.1.1 G.1.1.2
        rw [entry_pts (q := (r, j)) G.2.1.1.1 le_rfl hj.2] at h'
        rw [G.2.2.1] at h3
        simp only; omega
      · exact (isBest_pts (pt e).2.2.2 (pt e).2.1.2).1 (ends_best F)
    · rintro i ic ⟨p0, hp0, ip, k0, hr⟩
      obtain ⟨u, e0⟩ := List.mem_iff_getElem?.1 hp0
      obtain ⟨H, -⟩ := wt e0
      have hu : (weight O E d s.front u).val.value = W u := S5.isBest_unique (ends_best H) (hW u p0 e0)
      generalize (weight O E d s.front u).val = q at *
      have q1 := H.1.2 i ic.1 ip
      rw [H.2.2.1, hu] at q1
      have q2 : entry S.D S.X l i (r, j) = entry S.D (S.w.pts S.X l r) l i p0 + score (S.w.pts S.X l r) p0 (r, j) := by
        rw [entry_pts ic.1 (pt e0).2.2.2 (pt e0).2.1.2, pS e0]
        unfold entry; unfold route at hr; omega
      have q3 := a3 _ (num e0) _ (row e0 k0)
      have q4 := b3 _ (num e0) _ (row e0 k0)
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_le] at q3 q4
      refine ⟨_, _, _, rfl, by simp only; omega, fun hx => ?_⟩
      simp only at hx
      have eq : entry S.D (S.w.pts S.X l r) l i p0 = W u := by omega
      have iw : Winner S.w.a S.D (S.w.pts S.X l r) l p0 i := ⟨⟨ic.1, ip⟩, fun i' a b => by
        have := H.1.2 i' a b
        rw [H.2.2.1] at this; omega⟩
      obtain ⟨w1, w2⟩ := H.2.2.2 i iw
      refine ⟨w1.trans (sw e0 e' (by omega) H G).1, fun v hv iv => ?_⟩
      by_contra hlt
      have := (sw e e0 (by omega) F H).2 v hv (by simpa using hlt)
      have := w2 v hv iv
      omega

end DynLIS.CubeOuter.O3
