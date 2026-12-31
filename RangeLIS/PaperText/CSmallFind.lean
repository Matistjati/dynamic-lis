import RangeLIS.PaperText.CSmallCopy

/-!
# The numbers in a stored copy stay small: `Local` and `External` as a whole, with the intervals that they return

* **`local_kept`**: `localS` makes from a copy with at most `k` events since the build one with at most `k+1`; **`external_kept`**: `externalS` keeps `k`.  Both ends of the returned interval are at most `b`.
* The intervals can be wrong if the random numbers are bad, but they are never large: `extI` and `endsI` search in the columns up to `Y`; the columns that the walk tests are at most the last column of a window, or `Y`.

For the ends of the interval of `Local`, only the windows and the bands of the copies are used (`tops`, `bandsIn`).
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.PaperText.Cube.Sizes

open RangeLIS.PaperText Steps

variable {Q S M Y τ : ℕ} {b m k : ℕ} {σ1 σ2 : Type}

/-! ### Lists -/

theorem joinL_eq {α : Type} : ∀ l : List (List α), (joinL l).val = l.flatten
  | [] => rfl
  | x :: l => by simp only [joinL, val_bind, val_appendL, joinL_eq l, List.flatten_cons]

/-- The results of `near` are results for cells of the array. -/
theorem near_sub {α β : Type} [Inhabited α] {W : α → ℕ × ℕ} {t : α → Bool} {g : α → Steps β} {a : Array α} {z : ℕ} {r : β} (h : some r ∈ (near W t g a z).val) : ∃ w ∈ a, r = (g w).val := by
  have o : ∀ i, some r = (one t g a i).val → ∃ w ∈ a, r = (g w).val := fun i e => by
    unfold one at e
    simp only [val_bind, val_ite, val_pure] at e
    split_ifs at e with h1 h2
    exact ⟨a[i]!, by rw [getElem!_pos a i h1]; exact Array.getElem_mem h1, Option.some.inj e⟩
  simp only [near, val_bind, val_pure, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h <;> exact o _ h

theorem findA_sub (D : ℕ) : ∀ (G : List (Array (Win Q σ1 σ2))), ∀ w ∈ (findA D G).val, ∃ a ∈ G, w ∈ a
  | [], w, h => absurd h (Array.not_mem_empty w)
  | a :: G, w, h => by
    simp only [findA, val_bind, val_ite, val_pure] at h
    split_ifs at h
    · exact ⟨a, List.mem_cons_self, h⟩
    · obtain ⟨a', h1, h2⟩ := findA_sub D G w h
      exact ⟨a', List.mem_cons_of_mem _ h1, h2⟩

/-! ### The window of the pivot that a probe returns -/

/-- All windows end at `b` or before. -/
def tops (b : ℕ) (G : List (Array (Win Q σ1 σ2))) : Prop := ∀ a ∈ G, ∀ w ∈ a, w.W.2 ≤ b

/-- The window of the pivot of an answer ends at `b` or before. -/
def low (b : ℕ) (r : Ans Q) : Prop := ∀ v, r.piv = some v → v.2.1.2 ≤ b

theorem comb_low {x y : Ans Q} (hx : low b x) (hy : low b y) : low b (comb x y) := by
  unfold comb
  split_ifs
  · exact hy
  · exact hx
  · intro v hv
    dsimp only at hv
    cases e : x.piv with
    | none => rw [e] at hv; exact hy v hv
    | some p => rw [e] at hv; exact hx v (e.trans hv)

theorem combL_low : ∀ (l : List (Option (Ans Q))) {x : Ans Q}, low b x → (∀ y, some y ∈ l → low b y) → low b (combL x l).val
  | [], _, h, _ => h
  | none :: l, x, h, hl => by
    simp only [combL, val_bind]
    exact combL_low l h fun y hy => hl y (List.mem_cons_of_mem _ hy)
  | some y :: l, x, h, hl => by
    simp only [combL, val_bind]
    exact combL_low l (comb_low h (hl y List.mem_cons_self)) fun y hy => hl y (List.mem_cons_of_mem _ hy)

theorem askLay_low (rf : ℕ → Steps ℤ) (ra rb : ℕ → ℕ → Steps ℤ) (D : ℕ) {W : ℕ × ℕ} (hW : W.2 ≤ b) (q : Fin Q) (L : Lay) (z : ℕ) {r : Ans Q} (h : (askLay rf ra rb D W q L z).val = some r) : low b r := by
  unfold askLay at h
  simp only [val_bind] at h
  split at h
  · simp only [val_bind, val_pure] at h
    obtain ⟨x, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 h
    intro v hv
    obtain rfl := Option.some.inj hv
    exact hW
  · exact absurd h (by simp)

variable (rt : σ1 → ℕ → ℕ → Steps ℤ) (ra rb : σ2 → ℕ → ℕ → Steps ℤ)

theorem askWin_low (rf : ℕ → Steps ℤ) (z : ℕ) {w : Win Q σ1 σ2} (hW : w.W.2 ≤ b) {r : Ans Q} (h : some r ∈ (askWin rt ra rb rf z w).val) : low b r := by
  obtain ⟨D, W, T⟩ := w
  cases T with
  | short t s bs =>
    have h : some r ∈ [(askShort Q rf (rt s) t z).val] := h
    have h := (List.mem_singleton.1 h).symm
    unfold askShort at h
    simp only [val_bind, val_pure] at h
    obtain ⟨x, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 h
    intro v hv; exact absurd hv (by simp)
  | long l =>
    have h : some r ∈ (traverseL (fun e => askLay rf (ra e.2.2.1) (rb e.2.2.1) D W e.1 e.2.1 z) l).val := h
    rw [val_traverseL] at h
    obtain ⟨e, -, h⟩ := List.mem_map.1 h
    exact askLay_low rf _ _ D hW e.1 e.2.1 z h

theorem probeS_low (rf : ℕ → Steps ℤ) {G : List (Array (Win Q σ1 σ2))} (hG : tops b G) (z : ℕ) : low b (probeS rt ra rb rf G z).val := by
  unfold probeS
  simp only [val_bind, val_traverseL, val_mapL, joinL_eq]
  refine combL_low _ (fun v hv => absurd hv (by simp)) fun r hr => ?_
  obtain ⟨l, h1, h2⟩ := List.mem_flatten.1 hr
  obtain ⟨o, h3, rfl⟩ := List.mem_map.1 h1
  obtain ⟨l', h4, h5⟩ := List.mem_flatten.1 h3
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h4
  cases o with
  | none => simp at h2
  | some x =>
    obtain ⟨w, hw, rfl⟩ := near_sub h5
    exact askWin_low rt ra rb rf z (hG a ha w hw) h2

/-! ### The columns that `Local` tests -/

/-- The bands end at `b` or before. -/
def bandsIn (b : ℕ) (G : List (Array (Win Q σ1 σ2))) : Prop := ∀ a ∈ G, ∀ w ∈ a, ∀ t s bs, w.B = .short t s bs → ∀ e ∈ bs, e.2.1 ≤ b

theorem bandsT_in (prU : ℕ → Steps (Ans Q)) (S k : ℕ) {G : List (Array (Win Q σ1 σ2))} (h : bandsIn b G) : ∀ t ∈ (bandsT prU S k G).val, t ≤ b := fun t ht => by
  unfold bandsT at ht
  simp only [val_bind, val_mapL, joinL_eq] at ht
  obtain ⟨l, h1, h2⟩ := List.mem_flatten.1 ht
  obtain ⟨o, h3, rfl⟩ := List.mem_map.1 h1
  cases o with
  | none => simp at h2
  | some x =>
    obtain ⟨w, hw, rfl⟩ := near_sub h3
    obtain ⟨a, ha, hw⟩ := findA_sub S G w hw
    have g := h a ha w hw
    unfold bandsW at h2
    split at h2
    · rename_i t' s bs e
      simp only [val_bind, val_traverseL, joinL_eq] at h2
      obtain ⟨l, h5, h6⟩ := List.mem_flatten.1 h2
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h5
      unfold bandT at h6
      simp only [val_bind, val_pure] at h6
      split_ifs at h6 with h7
      · obtain rfl := List.mem_singleton.1 h6
        exact h7.trans (g t' s bs e y hy)
      · simp at h6
    · simp at h2

theorem roundT_in {prL : ℕ → Steps (Ans Q)} (hp : ∀ z, low b (prL z).val) (Gl Gn : List (Array (Win Q σ1 σ2))) (S k : ℕ) {q : ℕ} (hq : q ≤ b) {ts : List ℕ} {q' : ℕ}
    (h : (roundT rb prL Gl Gn S k q).val = some (ts, q')) : ∀ t ∈ ts, t ≤ b := by
  unfold roundT at h
  simp only [val_bind, val_ite, val_pure, ← ite_and] at h
  split_ifs at h
  split at h
  · simp only [val_bind, val_pure, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; simp
  · rename_i v hv
    simp only [val_bind] at h
    split at h
    · simp only [val_bind, val_pure, Option.some.injEq, Prod.mk.injEq] at h
      have g := hp q v hv
      rw [← h.1]
      generalize hs : (TreeAlg.searchS _ (q + 1) (v.2.1.2 + 1)).val = q1
      have g1 : q1 ≤ v.2.1.2 + 1 := by rw [← hs]; exact search_le' _ _ _
      intro t ht
      rcases List.mem_cons.1 ht with rfl | ht
      · exact hq
      rcases List.mem_cons.1 ht with rfl | ht
      · omega
      split_ifs at ht with h2
      · obtain rfl := List.mem_singleton.1 ht
        have := h2.2.trans (min_le_left _ _); omega
      · simp at ht
    · simp at h

theorem walkT_in {rd : ℕ → Steps (Option (List ℕ × ℕ))} (hY : Y ≤ b) (h : ∀ q ≤ b, ∀ ts q', (rd q).val = some (ts, q') → ∀ t ∈ ts, t ≤ b) : ∀ (n q : ℕ), ∀ t ∈ (walkT rd Y n q).val, t ≤ b := by
  intro n; induction n with
  | zero => intro q t ht; simp [walkT] at ht
  | succ n ih =>
    intro q t ht
    simp only [walkT, val_bind, val_ite] at ht
    split_ifs at ht with h1
    · simp at ht
    · split at ht
      · simp at ht
      · rename_i ts q' e
        simp only [val_bind, val_appendL] at ht
        rcases List.mem_append.1 ht with ht | ht
        · exact h q (by omega) ts q' e t ht
        · exact ih q' t ht

theorem firstT_in (test : ℕ → Steps Bool) : ∀ (l : List ℕ) {t : ℕ}, (firstT test l).val = some t → t ∈ l
  | [], _, h => by simp [firstT] at h
  | z :: l, t, h => by
    simp only [firstT, val_bind, val_ite, val_pure] at h
    split_ifs at h
    · exact List.mem_cons.2 (Or.inl (Option.some.inj h).symm)
    · exact List.mem_cons_of_mem _ (firstT_in test l h)

theorem endsI_in (test : ℕ → Steps Bool) (hY : Y ≤ b) {l : List ℕ} (hl : ∀ t ∈ l, t ≤ b) {x y : ℕ} (h : (endsI test Y l).val = some (x, y)) : x ≤ b ∧ y ≤ b := by
  unfold endsI at h
  simp only [val_bind] at h
  split at h
  · simp at h
  · rename_i t e
    simp only [val_bind, val_pure, Option.some.injEq, Prod.mk.injEq] at h
    have h1 := (search_le' test 0 t).trans (hl t (firstT_in test l e))
    have h2 := search_le' (fun z => do let r ← test z; return !r) (t + 1) (Y + 1)
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨h1, by omega⟩

/-- **The interval that `Local` looks for** has its ends in the grid. -/
theorem findJ_in (hY : Y ≤ b) {prL : ℕ → Steps (Ans Q)} (prU : ℕ → Steps (Ans Q)) (hp : ∀ z, low b (prL z).val) (Gl : List (Array (Win Q σ1 σ2))) {Gn : List (Array (Win Q σ1 σ2))} (hb : bandsIn b Gn) (S k N : ℕ) {x y : ℕ}
    (h : (findJ rb prL prU Gl Gn S Y k N).val = some (x, y)) : x ≤ b ∧ y ≤ b := by
  unfold findJ at h
  simp only [val_bind, val_appendL] at h
  refine endsI_in _ hY (fun t ht => ?_) h
  rcases List.mem_append.1 ht with ht | ht
  · exact bandsT_in prU S k hb t ht
  · exact walkT_in hY (fun q hq ts q' e => roundT_in rb hp Gl Gn S k hq e) N k t ht

theorem extI_in (pr : ℕ → Steps (Ans Q)) (hY : Y ≤ b) (x1 x2 : ℕ) {x y : ℕ} (h : (extI pr Y x1 x2).val = some (x, y)) : x ≤ b ∧ y ≤ b := by
  unfold extI at h
  simp only [val_bind, val_pure] at h
  have h1 := search_le' (fun z => do let r ← pr z; return decide (x2 < r.hi)) 0 (Y + 1)
  split_ifs at h with h2
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  omega

/-! ### `Local` and `External` on one copy -/

theorem copyK.tops {G : List (Array (Win Q Short Legs2))} (h : copyK b m k G) : tops b G := fun a ha w hw => by
  have := (h a ha w hw).2.1.2
  change w.W.2 + 1 ≤ b at this; omega

theorem copyK.bandsIn {G : List (Array (Win Q Short Legs2))} (h : copyK b m k G) : bandsIn b G := fun a ha w hw t s bs e x hx => by
  have g := (h a ha w hw).2.2
  rw [e] at g
  exact (g.2.2 x hx).2.1

/-- **`External` on one copy**: for all readers `rfo`, `rfn` of the two profiles and every interval `[x₁,x₂]`, right or not. -/
theorem external_kept {hS : 1 ≤ S} {hτ : scoreCost M Y ≤ τ} (hY : Y ≤ b) (rfo rfn : ℕ → Steps ℤ) (x1 x2 : ℕ) (up : Bool) {G : List (Array (Win Q Short Legs2))} (h : copyK b m k G) :
    copyK b m k (externalS (theScores hS hτ) rfo rfn x1 x2 up G).val.1 ∧ ∀ x y, (externalS (theScores hS hτ) rfo rfn x1 x2 up G).val.2 = some (x, y) → x ≤ b ∧ y ≤ b := by
  unfold externalS
  cases up
  · exact ⟨extCopy_kept _ _ _ rfo rfn x1 x2 _ h, fun x y e => extI_in _ hY x1 x2 e⟩
  · exact ⟨extCopy_kept _ _ _ rfo rfn x1 x2 _ h, fun x y e => extI_in _ hY x1 x2 e⟩

/-- **`Local` on one copy**: for every reader `rf` of the profile, every point `c`, every cap `N`. -/
theorem local_kept {hS : 1 ≤ S} {hτ : scoreCost M Y ≤ τ} (hb : M + Y + 1 ≤ b) (rf : ℕ → Steps ℤ) (N : ℕ) (c : ℕ × ℕ) (new up : Bool) {G : List (Array (Win Q Short Legs2))} (h : copyK b m k G) :
    copyK b m (k+1) (localS (theScores hS hτ) rf N c new up G).val.1 ∧ ∀ x y, (localS (theScores hS hτ) rf N c new up G).val.2 = some (x, y) → x ≤ b ∧ y ≤ b := by
  unfold localS
  have h1 : copyK b m k (if new then keyCopy (theScores hS hτ).rt (theScores hS hτ).ra rf c.2 G else pure G : Steps (List (Array (Win Q Short Legs2)))).val := by
    rw [val_ite]; split_ifs
    · exact keyCopy_kept _ _ rf c.2 h
    · exact h
  have h2 := locCopy_kept (S := S) (read1 M Y) (readA S M Y) (readB S M Y) hb rf c h1
  refine ⟨h2, fun x y e => ?_⟩
  refine findJ_in _ (by omega) _ (fun z => probeS_low _ _ _ rf ?_ z) _ h2.bandsIn S c.2 N e
  cases up
  · exact h2.tops
  · exact h1.tops

end RangeLIS.PaperText.Cube.Sizes
