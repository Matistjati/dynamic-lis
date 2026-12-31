import RangeLIS.PaperText.CSmallFind

/-!
# The numbers in a new copy are small: `planP` and `mkCopy`

**`plan_kept`**: the plan of a copy (windows, rows, layers with their pivots, first structures for the scores by `build1` and `build2`) has only numbers up to `b`, for `b ≥ 2(M+Y)+3` and `b ≥ Q`, if the array has values up to `U`.  **`build_kept`**: so the
new copy has `copyK b (2M) 0`, and its search tree of keys has keys up to `b`.

As in the other files this is read off from the programs, not from the theorems that say what they compute: the ends of the windows come out of a search up to `Y`; all lists of points are parts of the list of the points of the block; a window has the points of
two pieces, so at most `2M`; a scale is only used if it is at most `M`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.PaperText.Cube.Sizes

open RangeLIS.PaperText Steps DynLIS.CubeOuter

variable {Q S M Y τ : ℕ} {b m k : ℕ}

/-! ### The lists of the plan -/

/-- At most `m` points, with coordinates up to `b`. -/
def few (b m : ℕ) (L : List (ℕ × ℕ)) : Prop := L.length ≤ m ∧ ∀ p ∈ L, pair b p

theorem cutS_le (rt : ℕ → ℕ → Steps ℕ) (D Y α : ℕ) : (cutS rt D Y α).val ≤ Y := by
  unfold cutS
  simp only [val_bind, val_pure]
  have := search_le' (fun b => do let t ← rt α b; return decide (400 * D < t)) α (Y+1)
  omega

theorem spanL_few (β : ℕ) : ∀ {K : List (ℕ × ℕ)} {m : ℕ}, few b m K → few b m (spanL β K).val.1 ∧ few b m (spanL β K).val.2
  | [], _, h => ⟨h, h⟩
  | p :: K, m, h => by
    simp only [spanL, val_bind, val_ite, val_pure]
    split_ifs
    · have ⟨a1, a2⟩ := spanL_few β (K := K) (m := m - 1) ⟨by have := h.1; rw [List.length_cons] at this; omega, fun q hq => h.2 q (List.mem_cons_of_mem _ hq)⟩
      have h1 := h.1; rw [List.length_cons] at h1
      exact ⟨⟨by have := a1.1; dsimp only; rw [List.length_cons]; omega, fun q hq => (List.mem_cons.1 hq).elim (fun e => e ▸ h.2 p List.mem_cons_self) (a1.2 q)⟩, by have := a2.1; dsimp only; omega, a2.2⟩
    · exact ⟨⟨Nat.zero_le _, by simp⟩, h⟩

/-- A piece or a window with its points. -/
def part (b m Y : ℕ) (e : (ℕ × ℕ) × List (ℕ × ℕ)) : Prop := e.1.1 ≤ Y ∧ e.1.2 ≤ Y ∧ few b m e.2

theorem piecesL_part (rt : ℕ → ℕ → Steps ℕ) (D Y : ℕ) : ∀ (f α : ℕ) {K : List (ℕ × ℕ)}, few b m K → ∀ e ∈ (piecesL rt D Y f α K).val, part b m Y e
  | 0, _, _, _, e, he => by simp [piecesL] at he
  | f+1, α, K, h, e, he => by
    simp only [piecesL, val_bind, val_ite, val_pure] at he
    split_ifs at he with h1
    · simp at he
    · have g := spanL_few (cutS rt D Y α).val h
      rcases List.mem_cons.1 he with rfl | he
      · exact ⟨by dsimp only; omega, cutS_le rt D Y α, g.1⟩
      · exact piecesL_part rt D Y f _ g.2 e he

theorem pairsL_part : ∀ {l : List ((ℕ × ℕ) × List (ℕ × ℕ))}, (∀ e ∈ l, part b m Y e) → ∀ e ∈ (pairsL l).val, part b (2 * m) Y e
  | [], _, e, he => by simp [pairsL] at he
  | [p], _, e, he => by simp [pairsL] at he
  | p :: q :: l, h, e, he => by
    have h1 := h p List.mem_cons_self
    have h2 := h q (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [pairsL] at he
    simp only [val_bind, val_pure, val_appendL] at he
    rcases List.mem_cons.1 he with rfl | he
    · refine ⟨h1.1, h2.2.1, by have := h1.2.2.1; have := h2.2.2.1; dsimp only; rw [List.length_append]; omega, fun x hx => ?_⟩
      rcases List.mem_append.1 hx with hx | hx
      · exact h1.2.2.2 x hx
      · exact h2.2.2.2 x hx
    · exact pairsL_part (fun e he => h e (List.mem_cons_of_mem _ he)) e he

theorem windowsL_part {l : List ((ℕ × ℕ) × List (ℕ × ℕ))} (h : ∀ e ∈ l, part b m Y e) : ∀ e ∈ (windowsL l).val, part b (2 * m) Y e := fun e he => by
  unfold windowsL at he
  split at he
  · obtain rfl := List.mem_singleton.1 he
    have := h e List.mem_cons_self
    exact ⟨this.1, this.2.1, by have := this.2.2.1; omega, this.2.2.2⟩
  · exact pairsL_part h e he

theorem sort_few (le : ℕ × ℕ → ℕ × ℕ → Bool) (f : ℕ) {L : List (ℕ × ℕ)} (h : few b m L) : few b m (Charges.msortS le f L).val := by
  have hp : (Charges.msortS le f L).val.Perm L := by rw [Charges.msortS_val]; exact msort_perm _ _ _
  exact ⟨hp.length_eq.trans_le h.1, fun p hq => h.2 p (hp.mem_iff.1 hq)⟩

theorem rankL_few : ∀ (ps : List (ℕ × ℕ)) (t : Ordnode ℤ) (acc : List ((ℕ × ℕ) × ℕ)), (rankL t ps acc).val.length = ps.length + acc.length ∧ ∀ e ∈ (rankL t ps acc).val, e.1 ∈ ps ∨ e ∈ acc
  | [], _, acc => ⟨by simp [rankL], fun _ he => Or.inr he⟩
  | p :: ps, t, acc => by
    simp only [rankL, val_bind]
    obtain ⟨h1, h2⟩ := rankL_few ps (O2.push (p.2 : ℤ) t).val ((p, (SqrtAlg.rankS ((p.2 : ℤ) - 1) t).val + 1) :: acc)
    refine ⟨by rw [h1]; simp only [List.length_cons]; omega, fun e he => ?_⟩
    rcases h2 e he with h | h
    · exact Or.inl (List.mem_cons_of_mem _ h)
    · rcases List.mem_cons.1 h with rfl | h
      · exact Or.inl List.mem_cons_self
      · exact Or.inr h

theorem pickL_few (D pd s : ℕ) {rs : List ((ℕ × ℕ) × ℕ)} (h1 : rs.length ≤ m) (h2 : ∀ e ∈ rs, pair b e.1) (x : ℕ) : few b m (pickL D pd s rs x).val := by
  unfold pickL
  simp only [val_bind, val_filterL, val_ite, val_pure, val_mapL]
  split_ifs
  · exact ⟨Nat.zero_le _, by simp⟩
  · refine ⟨by rw [List.length_map]; exact (List.length_filter_le _ _).trans h1, fun p hp => ?_⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hp
    exact h2 e (List.mem_filter.1 he).1

/-! ### Windows, scales, the plan -/

section
variable {hS : 1 ≤ S} {hτ : scoreCost M Y ≤ τ} (hb : 2 * (M + Y) + 3 ≤ b) (hQ : Q ≤ b) (hm : m ≤ b) (χ : Fin Q → ℕ)
include hb hQ hm

/-- What a window of the plan has to satisfy: no event so far. -/
abbrev fresh (b m : ℕ) (hS : 1 ≤ S) (hτ : scoreCost M Y ≤ τ) (w : PWin Q (theScores hS hτ).σ1 (theScores hS hτ).σ2) : Prop := pwin (Sc := theScores hS hτ) (shortK b m 0) (legsK b m 0) b w

theorem winP_kept {D : ℕ} (hD : D ≤ b) (pd : ℕ) {e : (ℕ × ℕ) × List (ℕ × ℕ)} (h : part b m Y e) : fresh b m hS hτ (winP (theBuild hS hτ) χ D pd e).val := by
  obtain ⟨W, G⟩ := e
  obtain ⟨h1, h2, h3⟩ := h
  dsimp only at h1 h2 h3
  have L := sort_few (fun a b : ℕ × ℕ => decide (a.1 ≤ b.1)) G.length h3
  have xs : ∀ x ∈ G.map (fun p => p.2 - 1), x ≤ b := fun x hx => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    have := (h3.2 p hp).2; omega
  have w : span b W := ⟨by omega, by omega⟩
  unfold winP
  simp only [val_bind, val_lenL, val_mapL, val_ite]
  split_ifs
  · exact ⟨hD, w, xs, build1_kept hb L.1 w.1 w.2⟩
  · refine ⟨hD, w, xs, ?_⟩
    intro e he
    simp only [val_bind, val_traverseL] at he
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 he
    obtain ⟨r1, r2⟩ := rankL_few (Charges.msortS (fun a b : ℕ × ℕ => decide (a.1 ≤ b.1)) G.length G).val .nil []
    have R := pickL_few (m := m) D pd G.length (rs := (rankL .nil (Charges.msortS (fun a b : ℕ × ℕ => decide (a.1 ≤ b.1)) G.length G).val []).val) (by rw [r1, List.length_nil, add_zero]; exact L.1)
      (fun e he => (r2 e he).elim (L.2 e.1) (fun h => absurd h List.not_mem_nil)) (χ q)
    exact ⟨q.2.le.trans hQ, R.2, R.1.trans hm, build2_kept hb L.1 R.1 L.2 R.2 W D⟩
end

section
variable {hS : 1 ≤ S} {hτ : scoreCost M Y ≤ τ} (hb : 2 * (M + Y) + 3 ≤ b) (hQ : Q ≤ b) (hm : 2 * m ≤ b) (χ : Fin Q → ℕ)
include hb hQ hm

theorem scalesL_kept (rt : ℕ → ℕ → Steps ℕ) {K : List (ℕ × ℕ)} (hK : few b m K) : ∀ (f D pd : ℕ), ∀ l ∈ (scalesL (theBuild hS hτ) χ rt K f D pd).val, ∀ w ∈ l, fresh b (2 * m) hS hτ w
  | 0, _, _, l, hl => by simp [scalesL] at hl
  | f+1, D, pd, l, hl => by
    simp only [scalesL, val_bind, val_ite, val_pure] at hl
    split_ifs at hl with hD
    · rcases List.mem_cons.1 hl with rfl | hl
      · intro w hw
        unfold rowP at hw
        simp only [val_bind, val_traverseL] at hw
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 hw
        exact winP_kept hb hQ hm χ (by omega) pd (windowsL_part (piecesL_part rt D Y _ _ hK) e he)
      · exact scalesL_kept rt hK f _ _ l hl
    · simp at hl
end

/-! ### The points of a block -/

variable {c : Par} {A : Arr} {a : Array (Option ℤ)}

theorem ptsL_few (hA : Small c.n c.U A) (ha : Cells c A a) (hb : c.M + c.Y ≤ b) (o : ℕ) : few b c.M (ptsL c.n c.U a o c.M 1).val := by
  obtain ⟨h1, -, h3, -⟩ := ptsL_spec ha o c.M 1 le_rfl
  refine ⟨h3, fun p hp => ?_⟩
  obtain ⟨g1, g2, g3⟩ := (h1 p).1 hp
  unfold pts at g3
  obtain ⟨h, g4, g5⟩ := Finset.mem_image.1 g3
  obtain ⟨g6, g7⟩ := Finset.mem_filter.1 g4
  obtain ⟨g8, g9⟩ := Finset.mem_Icc.1 g6
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 g7
  have e : p.2 = key c.n c.U h v := by have := congrArg Prod.snd g5; dsimp only at this; rw [← this, hv]; rfl
  have k := (key_bounds g8 g9 (hA h v g8 g9 hv)).2
  change key c.n c.U h v ≤ c.Y at k
  exact ⟨by omega, by omega⟩

/-- A tree of tails or of keys: a search tree with numbers of `-b … b`, as in the library. -/
abbrev Keys (b : ℕ) (t : Ordnode ℤ) : Prop := Words.Tails b t

theorem insK_kept {hτ : dictCost Y ≤ τ} : ∀ (l : List ℕ) {t : Ordnode ℤ}, (∀ x ∈ l, x ≤ b) → Keys b t → Keys b (insK (treeDict Y hτ) l t).val
  | [], _, _, h => h
  | x :: l, t, hl, h => by
    simp only [insK, val_bind]
    refine insK_kept l (fun y hy => hl y (List.mem_cons_of_mem _ hy)) (h.insert ?_)
    rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hl x List.mem_cons_self

/-- **A build makes a small copy**, for every array with values up to `U`, all random numbers `χ`, and every tree `t` of the tails, right or not. -/
theorem build_kept (hS : 1 ≤ c.S) (hA : Small c.n c.U A) (ha : Cells c A a) (hb : 2 * (c.M + c.Y) + 3 ≤ b) (hQ : Q ≤ b) (χ : Fin Q → ℕ) (k : ℕ) (t : Ordnode ℤ) :
    copyK b (2 * c.M) 0 ((cubeBuilder c hS Q).build χ a k t).val.1 ∧ Keys b ((cubeBuilder c hS Q).build χ a k t).val.2 := by
  have L := ptsL_few hA ha (by omega : c.M + c.Y ≤ b) ((k-1) * c.M)
  constructor
  · exact mkCopy_kept (Sc := cubeScores c hS) (f1 := shortK b (2 * c.M) 0) (f2 := legsK b (2 * c.M) 0) _
      (scalesL_kept (hτ := le_max_right _ _) hb hQ (by omega) χ _ (sort_few (fun a b : ℕ × ℕ => decide (a.2 ≤ b.2)) (ptsL c.n c.U a ((k-1) * c.M) c.M 1).val.length L) (c.M + 1) c.S _)
  · refine insK_kept _ (fun x hx => ?_) (Words.tails_nil b)
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    exact (L.2 p hp).2

end RangeLIS.PaperText.Cube.Sizes
