import RangeLIS.PaperText.CBands

/-! # Counts, 4: the seams of the trees

A tree is given by its rows, by which row is feasible for which column, and by its values. "We call a pair of neighbouring rows a *seam* if the difference
of their values changes at some column where both are feasible" (`lem:switch`). `card_seams` counts the seams. Here: one tree of a copy at one event.
`CCountRepairs.lean` adds up over a copy. -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText

/-- `(x,x')` is a seam of a tree with the rows `R` in the order of `κ`, when the values change from `v` to `v'`. `F x j`: row `x` is feasible for column `j`. -/
def IsSeam {ι J : Type} (R : Finset ι) (κ : ι → ℕ) (F : ι → J → Prop) (v v' : ι → J → ℤ) (x x' : ι) : Prop :=
  (x ∈ R ∧ x' ∈ R ∧ κ x < κ x' ∧ ∀ y ∈ R, κ x < κ y → κ x' ≤ κ y) ∧ ∃ j, F x j ∧ F x' j ∧ v' x' j - v' x j ≠ v x' j - v x j

open Classical in
noncomputable def seams {ι J : Type} (R : Finset ι) (κ : ι → ℕ) (F : ι → J → Prop) (v v' : ι → J → ℤ) : Finset (ι × ι) :=
  (R ×ˢ R).filter fun p => IsSeam R κ F v v' p.1 p.2

section
variable {ι J : Type} {R : Finset ι} {κ : ι → ℕ} {F : ι → J → Prop} {v v' : ι → J → ℤ}

theorem mem_seams {p : ι × ι} : p ∈ seams R κ F v v' ↔ IsSeam R κ F v v' p.1 p.2 := by
  classical
  simp only [seams, mem_filter, mem_product, and_iff_right_iff_imp]; exact fun h => ⟨h.1.1, h.1.2.1⟩

/-- "Each pair of adjacent starts lies between only one pair of neighbouring rows": if every seam `(x,x')` has an element of `B` in `(x,x']`, then there are at
most `#B` seams. -/
theorem card_seams (hκ : ∀ x ∈ R, ∀ y ∈ R, κ x = κ y → x = y) {B : Finset ℕ} (h : ∀ x x', IsSeam R κ F v v' x x' → ∃ t ∈ B, κ x < t ∧ t ≤ κ x') :
    #(seams R κ F v v') ≤ #B := by
  classical
  have h' : ∀ p : ι × ι, ∃ t, p ∈ seams R κ F v v' → t ∈ B ∧ κ p.1 < t ∧ t ≤ κ p.2 := fun p => by
    by_cases hp : p ∈ seams R κ F v v'
    · obtain ⟨t, h1, h2⟩ := h _ _ (mem_seams.1 hp); exact ⟨t, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h1 => absurd h1 hp⟩
  choose t ht using h'
  refine card_le_card_of_injOn t (fun p hp => (ht p hp).1) fun p hp q hq e => ?_
  obtain ⟨⟨p1, p2, p3, p4⟩, -⟩ := mem_seams.1 hp; obtain ⟨⟨q1, q2, q3, q4⟩, -⟩ := mem_seams.1 hq
  have a := (ht p hp).2; have b := (ht q hq).2
  have e1 : κ p.1 = κ q.1 := by
    rcases lt_trichotomy (κ p.1) (κ q.1) with h1 | h1 | h1
    · have := p4 _ q1 h1; omega
    · exact h1
    · have := q4 _ p1 h1; omega
  have e2 : κ p.2 = κ q.2 := le_antisymm (p4 _ q2 (by omega)) (q4 _ p2 (by omega))
  exact Prod.ext (hκ _ p1 _ q1 e1) (hκ _ p2 _ q2 e2)

/-- The definition is not empty: rows `0`, `1`, one column, and the value of row `1` changes. -/
example : (0, 1) ∈ seams {0, 1} id (fun _ (_ : Unit) => True) (fun _ _ => 0) (fun x _ => if x = 1 then 1 else 0) :=
  mem_seams.2 ⟨⟨by simp, by simp, by simp, by simp⟩, (), trivial, trivial, by simp⟩

end

/-! ## The three trees of a copy -/

/-- The seams of the tree of a short window: rows `x`, columns `z ≥ x` of the window, values `f(x) + T(x,z)`. -/
noncomputable def shortSeams (M : ℕ) (P P' : Finset (ℕ × ℕ)) (K : Finset ℕ) (f f' : ℕ → ℕ) (W : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  seams (winRows K W) id (fun x z => x ≤ z ∧ z ≤ W.2) (fun x z => (f x : ℤ) + T M P x z) (fun x z => (f' x : ℤ) + T M P' x z)

/-- The seams of the first tree of a layer `L`: rows `x`, columns the pivots `p ∈ L` with `x < p₂`, values `f(x) + a_p(x)`. -/
noncomputable def firstSeams (P P' : Finset (ℕ × ℕ)) (K : Finset ℕ) (f f' : ℕ → ℕ) (W : ℕ × ℕ) (L : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  seams (winRows K W) id (fun x p => p ∈ L ∧ x < p.2) (fun x p => fstVal P f p x) (fun x p => fstVal P' f' p x)

/-- The seams of the second tree of a layer `L`: rows the pivots `p ∈ L` by their keys, columns `z ≥ p₂` of the window, values `w_p + b_p(z)`. -/
noncomputable def secondSeams (M : ℕ) (P P' : Finset (ℕ × ℕ)) (K : Finset ℕ) (f f' : ℕ → ℕ) (W : ℕ × ℕ) (L : Finset (ℕ × ℕ)) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  seams L (·.2) (fun p z => p.2 ≤ z ∧ z ≤ W.2) (fun p z => sndVal M P K f W z p) (fun p z => sndVal M P' K f' W z p)

variable {Q : ℕ} {C : View Q}

/-! ## External events -/

section
variable {f : ℕ → ℕ} {x1 x2 : ℕ} {W : ℕ × ℕ}

/-- `x₁` or `x₂+1` lies in the window: "This leaves at most four windows of each scale" (`ext_window_count`). -/
def Hit (x1 x2 : ℕ) (W : ℕ × ℕ) : Prop := (W.1 < x1 ∧ x1 ≤ W.2) ∨ (W.1 < x2 + 1 ∧ x2 + 1 ≤ W.2)

/-- A seam of a tree with rows `x` has `x₁` or `x₂+1` between its rows. -/
theorem ext_row_seams {J : Type} {F : ℕ → J → Prop} {σ : ℕ → J → ℤ} {Y : ℕ} {f' : ℕ → ℕ} (h : ∀ x ≤ Y, f' x = f x + if x1 ≤ x ∧ x ≤ x2 then 1 else 0) (hW : W.2 ≤ Y)
    {K : Finset ℕ} : #(seams (winRows K W) id F (fun x j => (f x : ℤ) + σ x j) (fun x j => (f' x : ℤ) + σ x j)) ≤ 2 ∧
      (¬ Hit x1 x2 W → #(seams (winRows K W) id F (fun x j => (f x : ℤ) + σ x j) (fun x j => (f' x : ℤ) + σ x j)) = 0) := by
  classical
  have key : ∀ x x', IsSeam (winRows K W) id F (fun x j => (f x : ℤ) + σ x j) (fun x j => (f' x : ℤ) + σ x j) x x' →
      ((x < x1 ∧ x1 ≤ x') ∨ (x < x2 + 1 ∧ x2 + 1 ≤ x')) ∧ W.1 ≤ x ∧ x' < W.2 := fun x x' ⟨⟨a1, a2, a3, _⟩, j, _, _, hne⟩ => by
    simp only [winRows, mem_filter, mem_Ico] at a1 a2
    exact ⟨ext_seams h a3 (by omega) fun e => hne (by linarith), a1.1.1, a2.1.2⟩
  constructor
  · refine (card_seams (B := {x1, x2 + 1}) (fun _ _ _ _ e => e) fun x x' hs => ?_).trans card_le_two
    rcases (key x x' hs).1 with h1 | h1
    · exact ⟨x1, by simp, h1⟩
    · exact ⟨x2 + 1, by simp, h1⟩
  · intro hn
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro p hp
    have := key _ _ (mem_seams.1 hp)
    exact hn (this.1.imp (fun h1 => by omega) fun h1 => by omega)

/-- **"In the tree of a short window … there are at most two seams, at the two ends of `I`"**, and none if the window contains neither. `K1` is any set of keys: the tree
or its companion. -/
theorem ext_short {K1 : Finset ℕ} (h : ∀ x ≤ C.Y, C.f x = f x + if x1 ≤ x ∧ x ≤ x2 then 1 else 0) (hW : W.2 ≤ C.Y) :
    #(shortSeams C.M C.P C.P K1 f C.f W) ≤ 2 ∧ (¬ Hit x1 x2 W → #(shortSeams C.M C.P C.P K1 f C.f W) = 0) :=
  ext_row_seams h hW

/-- **"… and in the first tree of a layer"**. -/
theorem ext_first {K1 : Finset ℕ} (h : ∀ x ≤ C.Y, C.f x = f x + if x1 ≤ x ∧ x ≤ x2 then 1 else 0) (hW : W.2 ≤ C.Y) (L : Finset (ℕ × ℕ)) :
    #(firstSeams C.P C.P K1 f C.f W L) ≤ 2 ∧ (¬ Hit x1 x2 W → #(firstSeams C.P C.P K1 f C.f W L) = 0) :=
  ext_row_seams h hW

/-- A weight stays or grows by one. -/
theorem ext_wt (hC : IsView C) (h : ∀ x ≤ C.Y, C.f x = f x + if x1 ≤ x ∧ x ≤ x2 then 1 else 0) (hW : W.2 ≤ C.Y) {D q : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ layer C.P0 W D q) : wt C.P C.K C.f W p = wt C.P C.K f W p ∨ wt C.P C.K C.f W p = wt C.P C.K f W p + 1 := by
  obtain ⟨y, hy⟩ := exists_bestIn (fstVal C.P f p) (legRows_nonempty hC hp)
  obtain ⟨y', hy'⟩ := exists_bestIn (fstVal C.P C.f p) (legRows_nonempty hC hp)
  have hv : ∀ x ∈ legRows C.K W p, fstVal C.P C.f p x = fstVal C.P f p x + if x1 ≤ x ∧ x ≤ x2 then 1 else 0 := fun x hx => by
    have := mem_legRows.1 hx
    unfold fstVal; rw [h x (by omega)]; push_cast; ring
  rw [wt_eq hy, wt_eq hy']
  have a := hy.2 y' hy'.1; have b := hy'.2 y hy.1
  have a' := hv y' hy'.1; have b' := hv y hy.1
  split_ifs at a' b' <;> omega

/-- **"The weights change on an interval of pivots. … So here, too, there are at most two seams"**, and none if the window contains neither `x₁` nor `x₂+1`:
"all values in its trees change by the same amount". -/
theorem ext_second (hC : IsView C) (h : ∀ x ≤ C.Y, C.f x = f x + if x1 ≤ x ∧ x ≤ x2 then 1 else 0) {D q : ℕ} (hD : 1 ≤ D) (hW : W ∈ windows C.M C.Y C.P0 D) :
    #(secondSeams C.M C.P C.P C.K f C.f W (layer C.P0 W D q)) ≤ 2 ∧
    (¬ Hit x1 x2 W → #(secondSeams C.M C.P C.P C.K f C.f W (layer C.P0 W D q)) = 0) := by
  classical
  have hWY := (windows_basic hC.P0 hD hC.hY hW).2.1
  let L := layer C.P0 W D q
  let w := wt C.P C.K C.f W; let w0 := wt C.P C.K f W
  let E := L.filter fun p => w p ≠ w0 p
  have hE : ∀ {p}, p ∈ E ↔ p ∈ L ∧ w p ≠ w0 p := mem_filter
  have key : ∀ p p', IsSeam L (·.2) (fun p z => p.2 ≤ z ∧ z ≤ W.2) (fun p z => sndVal C.M C.P C.K f W z p) (fun p z => sndVal C.M C.P C.K C.f W z p) p p' →
      p ∈ L ∧ p' ∈ L ∧ p.2 < p'.2 ∧ ((p ∈ E ∧ p' ∉ E) ∨ (p ∉ E ∧ p' ∈ E)) := fun p p' ⟨⟨a1, a2, a3, _⟩, j, _, _, hne⟩ => by
    refine ⟨a1, a2, a3, ?_⟩
    have h1 := ext_wt hC h hWY a1; have h2 := ext_wt hC h hWY a2
    have h3 : w p' - w p ≠ w0 p' - w0 p := fun e => hne (by
      simp only [sndVal]; change (w p' + _) - (w p + _) = (w0 p' + _) - (w0 p + _); linarith)
    simp only [hE]
    change w p = w0 p ∨ w p = w0 p + 1 at h1; change w p' = w0 p' ∨ w p' = w0 p' + 1 at h2
    by_cases e1 : w p = w0 p <;> by_cases e2 : w p' = w0 p'
    · exact absurd (by rw [e1, e2]) h3
    · exact Or.inr ⟨fun h => h.2 e1, a2, e2⟩
    · exact Or.inl ⟨⟨a1, e1⟩, fun h => h.2 e2⟩
    · exact absurd (by omega) h3
  have hinj : ∀ x ∈ L, ∀ y ∈ L, x.2 = y.2 → x = y := fun x hx y hy e => hC.P0.inj_key x (layer_pts hx).1 y (layer_pts hy).1 e
  constructor
  · rcases E.eq_empty_or_nonempty with h0 | h0
    · have : #(seams L (·.2) (fun p z => p.2 ≤ z ∧ z ≤ W.2) (fun p z => sndVal C.M C.P C.K f W z p) (fun p z => sndVal C.M C.P C.K C.f W z p)) ≤ #(∅ : Finset ℕ) :=
        card_seams hinj fun p p' hs => by
          have := (key p p' hs).2.2.2; rw [h0] at this; simp at this
      exact this.trans (by simp)
    · obtain ⟨a, ha, ha'⟩ := exists_min_image E (·.2) h0
      obtain ⟨b, hb, hb'⟩ := exists_max_image E (·.2) h0
      refine (card_seams (B := {a.2, b.2 + 1}) hinj fun p p' hs => ?_).trans card_le_two
      obtain ⟨p1, p2, p3, p4⟩ := key p p' hs
      have mid : ∀ r ∈ L, a.2 ≤ r.2 → r.2 ≤ b.2 → r ∈ E := fun r hr r1 r2 =>
        hE.2 ⟨hr, ext_weights hC h hD hW (hE.1 ha).1 hr (hE.1 hb).1 r1 r2 (hE.1 ha).2 (hE.1 hb).2⟩
      rcases p4 with ⟨q1, q2⟩ | ⟨q1, q2⟩
      · refine ⟨b.2 + 1, by simp, Nat.lt_succ_of_le (hb' p q1), ?_⟩
        by_contra h5; exact q2 (mid p' p2 ((ha' p q1).trans p3.le) (by omega))
      · refine ⟨a.2, by simp, ?_, ha' p' q2⟩
        by_contra h5; exact q1 (mid p p1 (not_lt.1 h5) (p3.le.trans (hb' p' q2)))
  · intro hn
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro s hs
    obtain ⟨p1, p2, p3, p4⟩ := key _ _ (mem_seams.1 hs)
    -- all rows of the window are in `I`, or none is
    have same : (∀ p ∈ L, w p = w0 p + 1) ∨ ∀ p ∈ L, w p = w0 p := by
      unfold Hit at hn; push Not at hn
      have hv : ∀ p, ∀ x ∈ legRows C.K W p, fstVal C.P C.f p x = fstVal C.P f p x + if x1 ≤ W.1 ∧ W.2 ≤ x2 then 1 else 0 := fun p x hx => by
        have := mem_legRows.1 hx
        unfold fstVal; rw [h x (by omega)]; push_cast
        have e : (x1 ≤ x ∧ x ≤ x2) ↔ (x1 ≤ W.1 ∧ W.2 ≤ x2) := by omega
        simp only [e]; ring
      have hw : ∀ p ∈ L, w p = w0 p + if x1 ≤ W.1 ∧ W.2 ≤ x2 then 1 else 0 := fun p hp => by
        obtain ⟨y, hy⟩ := exists_bestIn (fstVal C.P f p) (legRows_nonempty hC hp)
        have hy' : BestIn (legRows C.K W p) (fstVal C.P C.f p) y := ⟨hy.1, fun x hx => by rw [hv p x hx, hv p y hy.1]; have := hy.2 x hx; omega⟩
        change wt C.P C.K C.f W p = wt C.P C.K f W p + _
        rw [wt_eq hy, wt_eq hy', hv p y hy.1]
      by_cases e : x1 ≤ W.1 ∧ W.2 ≤ x2
      · left; intro p hp; rw [hw p hp, ite_eq_left e]
      · right; intro p hp; rw [hw p hp, ite_eq_right e, add_zero]
    rcases same with e | e
    · have e1 := e _ p1; have e2 := e _ p2
      rcases p4 with ⟨-, q⟩ | ⟨q, -⟩
      · exact q (hE.2 ⟨p2, by omega⟩)
      · exact q (hE.2 ⟨p1, by omega⟩)
    · rcases p4 with ⟨q, -⟩ | ⟨-, q⟩
      · exact (hE.1 q).2 (e _ p1)
      · exact (hE.1 q).2 (e _ p2)

end

end RangeLIS.PaperText.Cube
