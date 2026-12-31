import RangeLIS.PaperText.CSmallTree

/-!
# The numbers in the structures for the scores, after any events

`shortK b m k` and `legsK b m k` are the invariants for the structures of (F1) and (F2) with at most `k` events since the build: the inside is bounded by the library's `K9.Short` and `K9.Leg` ("for any later events at any places"), whose numbers are at
most `K9.cap b m`, and the sums in the stores at most `K9.grown b m k`; the values in the tree of the positions are at most `b + k` (each event puts `1 - v` in the place of `v`).  Here `b ≥ M + Y + 1`, and `m` bounds the number of the points and of the pivots
at the build.  Nothing is asked of the point of an event.  What an event returns is bounded, too: the bands are cut to the window by `clipB`, the intervals `H_p` to the grid by the library's `jump`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.PaperText.Cube.Sizes

open RangeLIS.PaperText Steps
open DynLIS WaveLIS DynLIS.CubeOuter DynLIS.CubeBlock

variable {b m k M Y S : ℕ}

/-- The structure of a short window after at most `k` events. -/
def shortK (b m k : ℕ) (s : Short) : Prop := K9.Short b m k s.1 ∧ Nums.segMap ((b : ℤ) + k) s.2.1 ∧ s.2.2.1 ≤ b ∧ s.2.2.2 + 1 ≤ b

/-- The structure of a layer after at most `k` events. -/
def legsK (b m k : ℕ) : Legs2 → Prop
  | none => True
  | some s => K9.Leg b m k s.1 ∧ Nums.segMap ((b : ℤ) + k) s.2

/-! ### The tree of the positions -/

theorem seg_get {B : ℤ} (i : ℤ) : ∀ (t : K3.Seg) (lo hi : ℤ), Nums.seg B t → |(K3.look i t lo hi).val| ≤ B
  | .leaf _, _, _, h => h
  | .node l r, lo, hi, h => by
    simp only [K3.look, val_bind, val_ite]
    split_ifs
    · exact seg_get i l _ _ h.1
    · exact seg_get i r _ _ h.2

theorem tag_kept {B : ℤ} {m : SegMap} (h : Nums.segMap B m) (c : ℕ × ℕ) : Nums.segMap (B + 1) (tagS m c).val.2 := by
  have g : |(mapOps.get m c.1).val| ≤ B := by obtain ⟨k, w, t⟩ := m; exact seg_get _ t _ _ h.2.2
  unfold tagS
  simp only [val_bind, val_pure]
  refine Nums.set_map (Nums.segMap_mono (by omega) h) _ _ ?_
  rw [abs_le] at *; omega

theorem fill_kept {B : ℤ} (hB : 1 ≤ B) : ∀ (l : List (ℕ × ℕ)) {m : SegMap}, Nums.segMap B m → Nums.segMap B (fillS l m).val
  | [], _, h => h
  | a :: l, m, h => by
    simp only [fillS, val_bind]
    exact fill_kept hB l (Nums.set_map h _ _ (by simpa using hB))

/-- The tree of the positions at the build. Its range is the one of the library for `M + Y`. -/
theorem fill_new (hb : 2 * (M + Y) + 3 ≤ b) (l : List (ℕ × ℕ)) : Nums.segMap ((b : ℤ) + (0 : ℕ)) (do let m ← mapOps.const (M + Y) 0; fillS l m).val := by
  simp only [val_bind]
  refine fill_kept (by omega) l (Nums.const_map (Nums.wide_of ?_) (by simp))
  push_cast; omega

/-! ### Short windows -/

theorem room (hb : M + Y + 1 ≤ b) : K9.Room (b : ℤ) (M + Y) 0 M := by
  refine ⟨by exact_mod_cast hb, by simp, ?_⟩
  rw [sub_zero, abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast (by omega : M ≤ b)

theorem shortK.mono {k' : ℕ} (hk : k ≤ k') {s : Short} (h : shortK b m k s) : shortK b m k' s :=
  ⟨h.1.mono hk, Nums.segMap_mono (by omega) h.2.1, h.2.2⟩

theorem legsK.mono {k' : ℕ} (hk : k ≤ k') : ∀ {s : Legs2}, legsK b m k s → legsK b m k' s
  | none, _ => trivial
  | some _, h => ⟨h.1.mono hk, Nums.segMap_mono (by omega) h.2⟩

/-- **Build of (F1).** -/
theorem build1_kept (hb : 2 * (M + Y) + 3 ≤ b) {l : List (ℕ × ℕ)} (hl : l.length ≤ m) {W : ℕ × ℕ} (h1 : W.1 ≤ b) (h2 : W.2 + 1 ≤ b) : shortK b m 0 (build1 M Y l W).val := by
  unfold build1
  refine ⟨?_, fill_new hb l, h1, h2⟩
  exact K9.short_new (room (by omega)) (W := wz W 0) (fun x e => by
    have e : (some (W.1 : ℤ)) = some x := e
    obtain rfl := Option.some.inj e
    rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast h1) (by simpa using hl)

theorem mergeS_in {W : ℕ × ℕ} {k : ℕ} : ∀ bs : List Band, ∀ e ∈ (mergeS W k bs).val, k ≤ e.1 ∧ e.1 ≤ W.2 ∧ e.2.1 ≤ W.2 ∧ e.2.2.1 ≤ k := by
  intro bs; induction bs with
  | nil => intro e he; simp [mergeS] at he
  | cons x bs ih =>
    intro e he
    simp only [mergeS, val_bind, val_pure] at he
    generalize (mergeS W k bs).val = L at he ih
    cases hc : clipB W k x with
    | none => rw [hc] at he; exact ih e he
    | some f =>
      obtain ⟨⟨c1, c2, c3⟩, ⟨c4, c5, c6⟩, -⟩ := clipB_some hc
      rw [hc] at he
      rcases L with _ | ⟨g, L⟩
      · obtain rfl := List.mem_singleton.1 he
        omega
      · have hg := ih g List.mem_cons_self
        simp only [joinB] at he
        split_ifs at he
        · rcases List.mem_cons.1 he with rfl | he
          · dsimp only; omega
          · exact ih e (List.mem_cons_of_mem _ he)
        · rcases List.mem_cons.1 he with rfl | he
          · omega
          · exact ih e he

/-- **An event of (F1), at any point**: the new structure, and the bands that it returns. (If the key of the point is behind the window, there are no bands.) -/
theorem event1_kept {s : Short} (h : shortK b m k s) (c : ℕ × ℕ) : shortK b m (k + 1) (event1 M Y s c).val.1 ∧ ∀ e ∈ (event1 M Y s c).val.2.2, band b e := by
  obtain ⟨s, t, W⟩ := s
  obtain ⟨h1, h2, h3, h4⟩ := h
  have a := (K9.short_change (n := M + Y) (l := 0) (r := M) h1 (cz c) (tagS t c).val.1).2
  unfold event1
  simp only [val_bind, val_pure, val_mapL]
  refine ⟨⟨a, ?_, h3, h4⟩, fun e he => ?_⟩
  · have := tag_kept h2 c; rw [show ((k + 1 : ℕ) : ℤ) = k + 1 by push_cast; rfl, ← add_assoc]; exact this
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 he
    obtain ⟨a1, a2, a3, a4⟩ := mergeS_in _ f hf
    change f.1 ≤ b ∧ f.2.1 ≤ b ∧ f.2.2.1 ≤ b
    dsimp only at a2 a3 h4; omega

/-! ### Layers -/

/-- **Build of (F2).** -/
theorem build2_kept (hb : 2 * (M + Y) + 3 ≤ b) {l R : List (ℕ × ℕ)} (hl : l.length ≤ m) (hR : R.length ≤ m) (pl : ∀ p ∈ l, pair b p) (pR : ∀ p ∈ R, pair b p) (W : ℕ × ℕ) (D : ℕ) :
    legsK b m 0 (build2 S M Y l W D R).val := by
  have cast : ∀ {L : List (ℕ × ℕ)}, (∀ p ∈ L, pair b p) → ∀ z ∈ L.map cz, Nums.pt (b : ℤ) z := fun h z hz => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
    have := h p hp
    refine ⟨?_, ?_⟩ <;> · simp only [cz]; rw [abs_of_nonneg (Nat.cast_nonneg _)]; first | exact_mod_cast this.1 | exact_mod_cast this.2
  rcases R with _ | ⟨p, R⟩
  · trivial
  · have r : K9.Room (b : ℤ) (M + Y) 0 M := room (by omega)
    have a := K9.leg_new (m := m) S r (wz W 0) (Z := l.map cz) (ps := (p :: R).map cz) (cast pl) (cast pR) (by rw [List.length_map]; exact hl) (by rw [List.length_map]; exact hR)
    exact ⟨a, fill_new hb l⟩

theorem ceil_nat {a B : ℤ} (h : a ≤ B) (hB : 0 ≤ B) : a.toNat ≤ B.toNat := by omega

theorem jump_in (hb : M + Y + 1 ≤ b) (I : Span) : pair b (spanB Y ((K9.frame (M + Y) 0 M).jump I)) := by
  rcases I with _ | I
  · exact ⟨by omega, Nat.zero_le _⟩
  · have u : (K9.frame (M + Y) 0 M).U = ((M + Y : ℕ) : ℤ) + 1 := rfl
    simp only [K9.Frame.jump]
    generalize (K9.frame (M + Y) 0 M).ceil I.1 = x
    generalize (K9.frame (M + Y) 0 M).ceil (I.2 + 1) = y
    rw [u]; push_cast
    split_ifs with h1 h2
    · simp only [spanB]
      split_ifs
      · exact ⟨by omega, Nat.zero_le _⟩
      · exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩
    · exact ⟨by omega, Nat.zero_le _⟩

theorem bandsS_none {F : K9.Frame} {a : Array Point} : ∀ (os : List Span) (t : ℕ) (acc : List (Option Band × Option Jump)), (∀ e ∈ acc, e.2 = none) → ∀ e ∈ (K9.bandsS F a os t acc).val, e.2 = none
  | [], _, _, h => h
  | o :: os, t, acc, h => by
    rw [K9.bandsS]; simp only [val_bind]
    exact bandsS_none os _ _ fun e he => (List.mem_cons.1 he).elim (fun e' => by rw [e']) (h e)

/-- **An event of (F2), at any point**: the new structure, and the intervals `H_p` that it returns. -/
theorem event2_kept (hb : M + Y + 1 ≤ b) : ∀ {s : Legs2}, legsK b m k s → ∀ c : ℕ × ℕ, legsK b m (k + 1) (event2 S M Y s c).val.1 ∧ ∀ I ∈ (event2 S M Y s c).val.2.2, pair b I
  | none, _, c => ⟨trivial, fun I h => by simp [event2] at h⟩
  | some s, h, c => by
    obtain ⟨h1, h2⟩ := h
    have a := (K9.leg_change (T := S) (n := M + Y) (l := 0) (r := M) h1 (cz c) (tagS s.2 c).val.1).2
    unfold event2
    simp only [val_bind, val_pure, val_mapL, val_toArrayL]
    refine ⟨⟨a, ?_⟩, fun I hI => ?_⟩
    · have := tag_kept h2 c; rw [show ((k + 1 : ℕ) : ℤ) = k + 1 by push_cast; rfl, ← add_assoc]; exact this
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 (List.mem_toArray.1 hI)
      change e ∈ (K9.legEventS sideOps (K9.frame (M + Y) 0 M) s.1 (cz c)).val.2.2 at he
      simp only [K9.legEventS, val_bind, val_ite, val_pure, val_mapL] at he
      have no : ∀ {x : Option Jump}, x = none → pair b (spanB Y x) := fun h => by subst h; exact ⟨by omega, Nat.zero_le _⟩
      split_ifs at he
      · obtain ⟨J, -, rfl⟩ := List.mem_map.1 he
        exact jump_in hb J
      · exact no (bandsS_none _ _ [] (by simp) e he)

end RangeLIS.PaperText.Cube.Sizes
