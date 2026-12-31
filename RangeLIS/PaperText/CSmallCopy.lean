import RangeLIS.PaperText.CSmallScore

/-!
# The numbers in a stored copy stay small: the build of the trees, `Local`, `External`

**The invariant of one copy: `copyK b m k G`**: all numbers in the copy `G` are at most `b` (this is `copy` of the list), and its structures for the scores have had at most `k` events since the build (`shortK b m k`, `legsK b m k`).  `b ≥ M + Y + 1`, and `m` bounds the
number of points and pivots at the build.

* `keyCopy_kept`, `extCopy_kept`: `k` stays.  `locCopy_kept`: `k` becomes `k+1`.  `mkCopy_kept`: from a plan (`planK`), with its `k`.
* **Nothing else is asked**: any reader of the profile, any point, any interval `[x₁,x₂]`, right or not.  So these lemmas can be used for a copy that has fallen behind, or for two copies of one block.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.PaperText.Cube.Sizes

open RangeLIS.PaperText Steps

/-! ### Arrays -/

section
variable {α β : Type} [Inhabited α] {f : α → Prop} {g : β → Prop}

theorem all_get {a : Array α} (h : ∀ x ∈ a, f x) (h0 : f default) (i : ℕ) : f a[i]! := by
  by_cases hi : i < a.size
  · rw [getElem!_pos a i hi]; exact h _ (Array.getElem_mem hi)
  · rw [getElem!_neg a i hi]; exact h0

omit [Inhabited α] in
theorem all_set {a : Array α} (h : ∀ x ∈ a, f x) {v : α} (hv : f v) (i : ℕ) : ∀ x ∈ a.setIfInBounds i v, f x := fun x hx => by
  rcases Array.mem_or_eq_of_mem_setIfInBounds hx with h1 | h1
  · exact h x h1
  · rw [h1]; exact hv

theorem modify1_all {t : α → Bool} {u : α → Steps α} (hu : ∀ x, f x → t x = true → f (u x).val) {a : Array α} (h : ∀ x ∈ a, f x) (i : ℕ) : ∀ x ∈ (modify1 t u a i).val, f x := by
  unfold modify1
  simp only [val_bind, val_ite, val_writeA, val_pure]
  split_ifs with h1 h2
  · refine all_set h (hu _ ?_ h2) i
    rw [getElem!_pos a i h1]; exact h _ (Array.getElem_mem h1)
  · exact h
  · exact h

theorem change3_all {W : α → ℕ × ℕ} {t : α → Bool} {u : α → Steps α} (hu : ∀ x, f x → t x = true → f (u x).val) {a : Array α} (h : ∀ x ∈ a, f x) (z : ℕ) : ∀ x ∈ (change3 W t u a z).val, f x := by
  unfold change3
  simp only [val_bind]
  exact modify1_all hu (modify1_all hu (modify1_all hu h _) _) _

theorem mapFrom_all {u : α → Steps β} {a : Array α} (hu : ∀ x, f x → g (u x).val) (h : ∀ x ∈ a, f x) : ∀ (n i : ℕ), i + n ≤ a.size → ∀ y ∈ (mapFrom u a n i).val, g y := by
  intro n; induction n with
  | zero => intro i _ y hy; simp [mapFrom] at hy
  | succ n ih =>
    intro i hi y hy
    simp only [mapFrom, val_bind, val_pure] at hy
    rcases List.mem_cons.1 hy with rfl | hy
    · refine hu _ ?_
      rw [getElem!_pos a i (by omega)]; exact h _ (Array.getElem_mem (by omega))
    · exact ih (i+1) (by omega) y hy

theorem mapArr_all {u : α → Steps β} {a : Array α} (hu : ∀ x, f x → g (u x).val) (h : ∀ x ∈ a, f x) : ∀ y ∈ (mapArr u a).val, g y := fun y hy => by
  unfold mapArr at hy
  simp only [val_bind, val_toArrayL] at hy
  exact mapFrom_all hu h _ 0 (by omega) y (List.mem_toArray.1 hy)
end

/-! ### Windows -/

variable {Q S M Y τ : ℕ} {b m k : ℕ}

/-- A window whose structures for the scores have had at most `k` events. -/
def winK (b m k : ℕ) {Q : ℕ} : Win Q Short Legs2 → Prop := win b (shortK b m k) (legsK b m k)

/-- **The invariant of a copy.** -/
def copyK (b m k : ℕ) {Q : ℕ} : List (Array (Win Q Short Legs2)) → Prop := copy b (shortK b m k) (legsK b m k)

theorem win_mono {b' : ℕ} (hb : b ≤ b') {σ1 σ2 : Type} {f1 f1' : σ1 → Prop} {f2 f2' : σ2 → Prop} (h1 : ∀ s, f1 s → f1' s) (h2 : ∀ s, f2 s → f2' s) : ∀ {w : Win Q σ1 σ2}, win b f1 f2 w → win b' f1' f2' w
  | ⟨_, _, .short _ _ _⟩, ⟨a, c, d⟩ => ⟨a.trans hb, ⟨c.1.trans hb, c.2.trans hb⟩, duo_mono hb d.1, h1 _ d.2.1, fun e he => ⟨(d.2.2 e he).1.trans hb, (d.2.2 e he).2.1.trans hb, (d.2.2 e he).2.2.trans hb⟩⟩
  | ⟨_, _, .long _⟩, ⟨a, c, d⟩ => ⟨a.trans hb, ⟨c.1.trans hb, c.2.trans hb⟩, fun e he => ⟨(d e he).1.trans hb, lay_mono hb (d e he).2.1, h2 _ (d e he).2.2.1, fun I hI => pair_mono hb ((d e he).2.2.2 I hI)⟩⟩

theorem copy_mono {b' : ℕ} (hb : b ≤ b') {σ1 σ2 : Type} {f1 f1' : σ1 → Prop} {f2 f2' : σ2 → Prop} (h1 : ∀ s, f1 s → f1' s) (h2 : ∀ s, f2 s → f2' s) {G : List (Array (Win Q σ1 σ2))} (h : copy b f1 f2 G) : copy b' f1' f2' G :=
  fun a ha w hw => win_mono hb h1 h2 (h a ha w hw)

theorem copyK.mono {k' : ℕ} (hk : k ≤ k') {G : List (Array (Win Q Short Legs2))} (h : copyK b m k G) : copyK b m k' G := copy_mono le_rfl (fun _ => shortK.mono hk) (fun _ => legsK.mono hk) h

section
variable (rt : Short → ℕ → ℕ → Steps ℤ) (ra rb : Legs2 → ℕ → ℕ → Steps ℤ)

/-- `Local`, step 1, one window. -/
theorem keyCell_kept (rf : ℕ → Steps ℤ) (κ : ℕ) {w : Win Q Short Legs2} (h : winK b m k w) : winK b m k (keyCell rt ra rf κ w).val := by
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
theorem locCell_kept (hb : M + Y + 1 ≤ b) (rf : ℕ → Steps ℤ) (c : ℕ × ℕ) {w : Win Q Short Legs2} (h : winK b m k w) : winK b m (k+1) (locCell rt ra rb (event1 M Y) (event2 S M Y) rf c w).val := by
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
      have u := event2_kept (S := S) hb a.2.2.1 c
      exact ⟨a.1, locLay_lay h2.2 _ _ _ _ a.2.1, u.1, u.2⟩
  · exact win_mono le_rfl (fun _ => shortK.mono (Nat.le_succ k)) (fun _ => legsK.mono (Nat.le_succ k)) h

/-- `External`, one window. -/
theorem extBody_kept (rfo rfn : ℕ → Steps ℤ) (x1 x2 : ℕ) (up : Bool) {w : Win Q Short Legs2} (h : winK b m k w) : winK b m k (extBody rt ra rb rfo rfn x1 x2 up w).val := by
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

theorem keyCopy_kept (rf : ℕ → Steps ℤ) (κ : ℕ) {G : List (Array (Win Q Short Legs2))} (h : copyK b m k G) : copyK b m k (keyCopy rt ra rf κ G).val := fun a ha => by
  unfold keyCopy at ha; rw [val_traverseL] at ha
  obtain ⟨a, h1, rfl⟩ := List.mem_map.1 ha
  exact mapArr_all (fun w hw => keyCell_kept rt ra rf κ hw) (h a h1)

theorem locCopy_kept (hb : M + Y + 1 ≤ b) (rf : ℕ → Steps ℤ) (c : ℕ × ℕ) {G : List (Array (Win Q Short Legs2))} (h : copyK b m k G) :
    copyK b m (k+1) (locCopy rt ra rb (event1 M Y) (event2 S M Y) rf c G).val := fun a ha => by
  unfold locCopy at ha; rw [val_traverseL] at ha
  obtain ⟨a, h1, rfl⟩ := List.mem_map.1 ha
  exact mapArr_all (fun w hw => locCell_kept rt ra rb hb rf c hw) (h a h1)

theorem extCopy_kept (rfo rfn : ℕ → Steps ℤ) (x1 x2 : ℕ) (up : Bool) {G : List (Array (Win Q Short Legs2))} (h : copyK b m k G) : copyK b m k (extCopy rt ra rb rfo rfn x1 x2 up G).val := fun a ha => by
  unfold extCopy at ha; rw [val_traverseL] at ha
  obtain ⟨a, h1, rfl⟩ := List.mem_map.1 ha
  unfold extRow
  simp only [val_bind]
  exact change3_all (fun w hw _ => extBody_kept rt ra rb rfo rfn x1 x2 up hw) (change3_all (fun w hw _ => extBody_kept rt ra rb rfo rfn x1 x2 up hw) (h a h1) _) _
end

/-! ### The build of the trees from a plan -/

section
variable {b1 : ℕ} {b2 : ℕ → ℕ → ℕ} {Sc : Scores S M Y τ b1 b2} (f1 : Sc.σ1 → Prop) (f2 : Sc.σ2 → Prop)

/-- A window before its trees are built: the scale, the window, the rows, and the structures for the scores; the pivots of a layer. -/
def pwin (b : ℕ) (w : PWin Q Sc.σ1 Sc.σ2) : Prop := w.D ≤ b ∧ span b w.W ∧ (∀ x ∈ w.xs, x ≤ b) ∧ match w.B with
  | .inl s => f1 s
  | .inr l => ∀ e ∈ l, (e.1 : ℕ) ≤ b ∧ (∀ p ∈ e.2.1, pair b p) ∧ e.2.1.length ≤ b ∧ f2 e.2.2

variable {f1 f2}

theorem mkWin_kept (rf : ℕ → Steps ℤ) {w : PWin Q Sc.σ1 Sc.σ2} (h : pwin f1 f2 b w) : win b f1 f2 (mkWin Sc rf w).val := by
  obtain ⟨D, W, xs, T⟩ := w
  obtain ⟨h1, h2, h3, h4⟩ := h
  cases T with
  | inl s => exact ⟨h1, h2, mkShort_duo h2.2 _ _ h3, h4, fun e he => absurd he List.not_mem_nil⟩
  | inr l =>
    refine ⟨h1, h2, ?_⟩
    intro e he
    rw [val_traverseL] at he
    obtain ⟨e, h5, rfl⟩ := List.mem_map.1 he
    have a := h4 e h5
    exact ⟨a.1, mkLay_lay h2.2 _ _ _ h3 a.2.1 a.2.2.1, a.2.2.2, fun I hI => absurd hI (Array.not_mem_empty I)⟩

/-- **The trees of a new copy.** -/
theorem mkCopy_kept (rf : ℕ → Steps ℤ) {G : List (List (PWin Q Sc.σ1 Sc.σ2))} (h : ∀ l ∈ G, ∀ w ∈ l, pwin f1 f2 b w) : copy b f1 f2 (mkCopy Sc rf G).val := fun a ha => by
  unfold mkCopy at ha; rw [val_traverseL] at ha
  obtain ⟨l, h1, rfl⟩ := List.mem_map.1 ha
  intro w hw
  unfold mkRow at hw
  simp only [val_bind, val_traverseL, val_toArrayL] at hw
  obtain ⟨w, h2, rfl⟩ := List.mem_map.1 (List.mem_toArray.1 hw)
  exact mkWin_kept rf (h l h1 w h2)
end

end RangeLIS.PaperText.Cube.Sizes
