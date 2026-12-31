import RangeLIS.PaperText.MSizeScore
import RangeLIS.PaperText.CSmallFind

/-!
# The numbers in a stored copy stay small, for the program of the text: `Local`, `External`

As `CSmallCopy.lean` and the last part of `CSmallFind.lean`, for the scores `scoresT` (`partsT`). **The invariant of one copy: `copyK b m k G`**: all numbers in the copy `G` are at most `b`, and its structures for the scores have had at most
`k` events since the build (`shortK b m k`, `legsK b m k`). `local_kept`: `Local` makes `k+1` from `k`; `external_kept`: `External` keeps `k`. Any reader of the profile, any point, any interval, right or not.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.PaperText.Cube.Whole.Sizes

open RangeLIS.PaperText RangeLIS.PaperText.Cube.Sizes Steps

/-! ### Windows -/

variable {Q S M Y τ : ℕ} {b m k : ℕ}

/-- A window whose structures for the scores have had at most `k` events. -/
def winK (b m k : ℕ) {Q : ℕ} : Win Q Short LegsN → Prop := win b (shortK b m k) (legsK b m k)

/-- **The invariant of a copy.** -/
def copyK (b m k : ℕ) {Q : ℕ} : List (Array (Win Q Short LegsN)) → Prop := copy b (shortK b m k) (legsK b m k)

theorem copyK.mono {k' : ℕ} (hk : k ≤ k') {G : List (Array (Win Q Short LegsN))} (h : copyK b m k G) : copyK b m k' G := copy_mono le_rfl (fun _ => shortK.mono hk) (fun _ => legsK.mono hk) h

section
variable (rt : Short → ℕ → ℕ → Steps ℤ) (ra rb : LegsN → ℕ → ℕ → Steps ℤ)

/-- `Local`, step 1, one window. -/
theorem keyCell_kept (rf : ℕ → Steps ℤ) (κ : ℕ) {w : Win Q Short LegsN} (h : winK b m k w) : winK b m k (keyCell rt ra rf κ w).val := by
  unfold keyCell
  simp only [val_bind, val_ite, val_pure]
  split_ifs with hk
  · obtain ⟨D, W, T⟩ := w
    obtain ⟨h1, h2, h3⟩ := h
    dsimp only at hk
    have hb : κ ≤ b := by have := h2.2; change W.2 + 1 ≤ b at this; omega
    cases T with
    | short t s bs => exact ⟨h1, h2, rowShort_duo h2.2 _ _ hb h3.1, h3.2⟩
    | long l =>
      refine ⟨h1, h2, ?_⟩
      intro e he
      rw [val_traverseL] at he
      obtain ⟨e, h4, rfl⟩ := List.mem_map.1 he
      have a := h3 e h4
      exact ⟨a.1, rowLay_lay _ _ hb a.2.1, a.2.2⟩
  · exact h

/-- `Local`, step 2, one window: one more event for its structures. -/
theorem locCell_kept (hb : M + Y + 1 ≤ b) (rf : ℕ → Steps ℤ) (c : ℕ × ℕ) {w : Win Q Short LegsN} (h : winK b m k w) : winK b m (k+1) (locCell rt ra rb (event1 M Y) (eventLT legsT S M Y) rf c w).val := by
  unfold locCell
  simp only [val_bind, val_ite, val_pure]
  split_ifs with hk
  · obtain ⟨D, W, T⟩ := w
    obtain ⟨h1, h2, h3⟩ := h
    cases T with
    | short t s bs =>
      have a := event1_kept (M := M) (Y := Y) h3.2.1 c
      exact ⟨h1, h2, locShort_duo h2.2 _ _ _ h3.1, a.1, a.2⟩
    | long l =>
      refine ⟨h1, h2, ?_⟩
      intro e he
      rw [val_traverseL] at he
      obtain ⟨e, h4, rfl⟩ := List.mem_map.1 he
      have a := h3 e h4
      have u := eventLT_kept (S := S) hb a.2.2.1 c
      exact ⟨a.1, locLay_lay h2.2 _ _ _ _ a.2.1, u.1, u.2⟩
  · exact win_mono le_rfl (fun _ => shortK.mono (Nat.le_succ k)) (fun _ => legsK.mono (Nat.le_succ k)) h

/-- `External`, one window. -/
theorem extBody_kept (rfo rfn : ℕ → Steps ℤ) (x1 x2 : ℕ) (up : Bool) {w : Win Q Short LegsN} (h : winK b m k w) : winK b m k (extBody rt ra rb rfo rfn x1 x2 up w).val := by
  obtain ⟨D, W, T⟩ := w
  obtain ⟨h1, h2, h3⟩ := h
  cases T with
  | short t s bs => exact ⟨h1, h2, extShort_duo h2.2 _ _ x1 x2 h3.1, h3.2⟩
  | long l =>
    refine ⟨h1, h2, ?_⟩
    intro e he
    rw [val_traverseL] at he
    obtain ⟨e, h4, rfl⟩ := List.mem_map.1 he
    have a := h3 e h4
    exact ⟨a.1, extLay_lay h2.2 _ _ _ _ x1 x2 up a.2.1, a.2.2⟩

/-! ### Copies -/

theorem keyCopy_kept (rf : ℕ → Steps ℤ) (κ : ℕ) {G : List (Array (Win Q Short LegsN))} (h : copyK b m k G) : copyK b m k (keyCopy rt ra rf κ G).val := fun a ha => by
  unfold keyCopy at ha; rw [val_traverseL] at ha
  obtain ⟨a, h1, rfl⟩ := List.mem_map.1 ha
  exact mapArr_all (fun w hw => keyCell_kept rt ra rf κ hw) (h a h1)

theorem locCopy_kept (hb : M + Y + 1 ≤ b) (rf : ℕ → Steps ℤ) (c : ℕ × ℕ) {G : List (Array (Win Q Short LegsN))} (h : copyK b m k G) :
    copyK b m (k+1) (locCopy rt ra rb (event1 M Y) (eventLT legsT S M Y) rf c G).val := fun a ha => by
  unfold locCopy at ha; rw [val_traverseL] at ha
  obtain ⟨a, h1, rfl⟩ := List.mem_map.1 ha
  exact mapArr_all (fun w hw => locCell_kept rt ra rb hb rf c hw) (h a h1)

theorem extCopy_kept (rfo rfn : ℕ → Steps ℤ) (x1 x2 : ℕ) (up : Bool) {G : List (Array (Win Q Short LegsN))} (h : copyK b m k G) : copyK b m k (extCopy rt ra rb rfo rfn x1 x2 up G).val := fun a ha => by
  unfold extCopy at ha; rw [val_traverseL] at ha
  obtain ⟨a, h1, rfl⟩ := List.mem_map.1 ha
  unfold extRow
  simp only [val_bind]
  exact change3_all (fun w hw _ => extBody_kept rt ra rb rfo rfn x1 x2 up hw) (change3_all (fun w hw _ => extBody_kept rt ra rb rfo rfn x1 x2 up hw) (h a h1) _) _
end

/-! ### `Local` and `External` on one copy -/

theorem copyK.tops {G : List (Array (Win Q Short LegsN))} (h : copyK b m k G) : tops b G := fun a ha w hw => by
  have := (h a ha w hw).2.1.2
  change w.W.2 + 1 ≤ b at this; omega

theorem copyK.bandsIn {G : List (Array (Win Q Short LegsN))} (h : copyK b m k G) : bandsIn b G := fun a ha w hw t s bs e x hx => by
  have g := (h a ha w hw).2.2
  rw [e] at g
  exact (g.2.2 x hx).2.1

/-- **`External` on one copy**: for all readers `rfo`, `rfn` of the two profiles and every interval `[x₁,x₂]`, right or not. -/
theorem external_kept {hS : 1 ≤ S} {hτ : partsT_k * DynLIS.CubeOuter.lg (M + Y) ^ partsT_e ≤ τ} (hY : Y ≤ b) (rfo rfn : ℕ → Steps ℤ) (x1 x2 : ℕ) (up : Bool) {G : List (Array (Win Q Short LegsN))} (h : copyK b m k G) :
    copyK b m k (externalS (scoresT hS hτ) rfo rfn x1 x2 up G).val.1 ∧ ∀ x y, (externalS (scoresT hS hτ) rfo rfn x1 x2 up G).val.2 = some (x, y) → x ≤ b ∧ y ≤ b := by
  unfold externalS
  cases up
  · exact ⟨extCopy_kept _ _ _ rfo rfn x1 x2 _ h, fun x y e => extI_in _ hY x1 x2 e⟩
  · exact ⟨extCopy_kept _ _ _ rfo rfn x1 x2 _ h, fun x y e => extI_in _ hY x1 x2 e⟩

/-- `Local` on one copy, for any three readers. -/
theorem local_any (rt : Short → ℕ → ℕ → Steps ℤ) (ra rb : LegsN → ℕ → ℕ → Steps ℤ) (hb : M + Y + 1 ≤ b) (rf : ℕ → Steps ℤ) (N : ℕ) (c : ℕ × ℕ) (new up : Bool) {G : List (Array (Win Q Short LegsN))} (h : copyK b m k G) :
    let G1 := (if new then keyCopy rt ra rf c.2 G else pure G : Steps (List (Array (Win Q Short LegsN)))).val
    let G2 := (locCopy rt ra rb (event1 M Y) (eventLT legsT S M Y) rf c G1).val
    copyK b m (k+1) G2 ∧ ∀ x y, (findJ rb (probeS rt ra rb rf (if up then G1 else G2)) (probeS rt ra rb rf (if up then G2 else G1)) (if up then G1 else G2) G2 S Y c.2 N).val = some (x, y) → x ≤ b ∧ y ≤ b := by
  intro G1 G2
  have h1 : copyK b m k G1 := by
    change copyK b m k (if new then keyCopy rt ra rf c.2 G else pure G : Steps (List (Array (Win Q Short LegsN)))).val
    rw [val_ite]; split_ifs
    · exact keyCopy_kept _ _ rf c.2 h
    · exact h
  have h2 : copyK b m (k+1) G2 := locCopy_kept (S := S) rt ra rb hb rf c h1
  refine ⟨h2, fun x y e => ?_⟩
  refine findJ_in rb (by omega) _ (fun z => probeS_low rt ra rb rf ?_ z) _ h2.bandsIn S c.2 N e
  cases up
  · exact h2.tops
  · exact h1.tops

/-- **`Local` on one copy**: for every reader `rf` of the profile, every point `c`, every cap `N`. -/
theorem local_kept {hS : 1 ≤ S} {hτ : partsT_k * DynLIS.CubeOuter.lg (M + Y) ^ partsT_e ≤ τ} (hb : M + Y + 1 ≤ b) (rf : ℕ → Steps ℤ) (N : ℕ) (c : ℕ × ℕ) (new up : Bool) {G : List (Array (Win Q Short LegsN))} (h : copyK b m k G) :
    copyK b m (k+1) (localS (scoresT hS hτ) rf N c new up G).val.1 ∧ ∀ x y, (localS (scoresT hS hτ) rf N c new up G).val.2 = some (x, y) → x ≤ b ∧ y ≤ b :=
  local_any (S := S) (read1 M Y) (readFirstT legsT S M Y) (readSecondT legsT S M Y) hb rf N c new up h

end RangeLIS.PaperText.Cube.Whole.Sizes
