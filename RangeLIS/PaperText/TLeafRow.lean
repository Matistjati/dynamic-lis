import RangeLIS.PaperText.TLeafOps
import RangeLIS.BelowHalf.PieceAMask

/-!
# One sampled layer of a high rectangle in a leaf

"For each nonempty one keep both legs by paper 2, Short transfers and legs, part (b) … It supplies exactly the current reads and intervals of Lemma 2." (`lem:pick`; from the draft of a section of an earlier version of the text.)
Here the contract of the legs (`LegsGoodS`, `lem:general` (b)) is brought into the form that the selector asks for: `reads_of` (the readers are right),
`changed_of` (the report of an event has the changed arguments).  Points of the span are a list `Y` by slots; for the selector they are the set `Y.toFinset`.

* `RowFit`: what is true of the pivots of a layer from its build on.  `RowAt`: the state of a layer is right for the points `Y`, and its selector has `j` events in its log.
* `row_new`, `row_edit`, `row_ask`: build, event, query, for any `K` with `Imported` and any `O` with `LayerPick`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.PaperText.Below.Trade
open RangeLIS.Steps RangeLIS.BelowHalf
open WaveLIS (Point Sorted score)
open RangeLIS.BelowHalf.Piece (Spot Keep Imported winOf winOf_covers winOf_holds)
open RangeLIS.PaperText.E (OnePer Anti pivList ch len ch_eq_score sorted_nodup)
open DynLIS.CubeOuter (Price lg Grew Win bump)

variable {σs σl τ : Type}

/-! ### The pivots of a layer, and the points of a span -/

/-- Pivot number `i`, from 1 on. -/
def ptAt (ps : List Point) (i : ℤ) : E.Pt := ps.getD (i - 1).toNat (0, 0)

theorem ptAt_get {ps : List Point} {i : ℕ} (h : i < ps.length) : ps[i]? = some (ptAt ps (i + 1)) := by
  unfold ptAt
  rw [show ((i : ℤ) + 1 - 1).toNat = i by omega, List.getD_eq_getElem _ _ h, List.getElem?_eq_getElem h]

theorem ptAt_mem {ps : List Point} {i : ℤ} (h1 : 1 ≤ i) (h2 : i ≤ ps.length) : ptAt ps i ∈ ps := by
  have h : (i - 1).toNat < ps.length := by omega
  unfold ptAt
  rw [List.getD_eq_getElem _ _ h]
  exact List.getElem_mem h

theorem pivList_ptAt (ps : List Point) : pivList ps.length (ptAt ps) = ps := by
  refine List.ext_getElem? fun i => ?_
  by_cases h : i < ps.length
  · rw [E.pivList_get h, ptAt_get h]
  · rw [List.getElem?_eq_none (by simp [pivList]; omega), List.getElem?_eq_none (by omega)]

/-- The points of a span: by slots, with different heights. -/
structure SpanPts (Y : List Point) : Prop where
  sorted : Sorted Y
  heights : (Y.map Prod.snd).Nodup

theorem SpanPts.one {Y : List Point} (h : SpanPts Y) : OnePer Y.toFinset := fun c hc d hd e => by
  have hc := List.mem_toFinset.1 hc
  have hd := List.mem_toFinset.1 hd
  rcases e with e | e
  · exact Route.sorted_unique h.sorted hc hd e
  · exact List.inj_on_of_nodup_map h.heights hc hd e

theorem SpanPts.score {Y : List Point} (h : SpanPts Y) (u v : Point) : score Y u v = (ch Y.toFinset u v : ℤ) := (ch_eq_score h.sorted (fun _ => List.mem_toFinset.symm) h.one u v).symm

/-- **What is true of the pivots `ps` of a layer.**  `m`: the points of the span at the build. -/
structure RowFit (q : Spot) (t : BelowHalf.Term) (k D m : ℕ) (ps : List Point) : Prop where
  layer : PickLayer (boxQ q t D) q.x₀ q.x₁ ps.length (ptAt ps)
  span : ∀ p ∈ ps, t.l < p.2 ∧ p.2 ≤ t.w
  price : (ps.length + 1) * (1 + 2 ^ k) * q.T ≤ 4 * m

/-! ### The legs, for the selector -/

variable {K : BelowHalf.Piece.Inner σs σl} {V : Keep σs σl} {PL PS : Price} {q : Spot} {t : BelowHalf.Term} {k D m : ℕ} {ps Y Y' : List Point} {z : Point} {up : Bool}

theorem reads_of (H : Imported K V PL PS) (hT : 1 ≤ q.T) (hf : RowFit q t k D m ps) (hY : SpanPts Y) {s : σl} {a : ℕ} (h : V.legs q s (winOf t k) Y ps a) :
    PickReads (rowLegs K q) (PL.unit q.n 0) (boxQ q t D) q.x₀ q.x₁ ps.length (ptAt ps) s Y.toFinset := fun i hi => by
  obtain ⟨r1, r2⟩ := (H.legs q hT).1 s _ Y ps a h i _ (ptAt_get hi)
  have hp := hf.span _ (ptAt_mem (ps := ps) (i := (i : ℤ) + 1) (by omega) (by omega))
  refine ⟨fun x h1 h2 => ?_, fun x h1 h2 => ?_⟩
  · obtain ⟨c1, c2⟩ := r1 x h2 ((winOf_covers t k _ _).2 ⟨h1, hp.2⟩)
    exact ⟨c1.trans (hY.score _ _), c2⟩
  · obtain ⟨c1, c2⟩ := r2 x h1 ((winOf_covers t k _ _).2 ⟨hp.1.le, h2⟩)
    exact ⟨c1.trans (hY.score _ _), c2⟩

/-- One event of the legs. -/
theorem leg_event (H : Imported K V PL PS) (hT : 1 ≤ q.T) (hf : RowFit q t k D m ps) (hY : SpanPts Y) (hY' : SpanPts Y') {s : σl} {a : ℕ} (h : V.legs q s (winOf t k) Y ps a) (ha : a < q.T)
    (hz : t.Sees z.2) (hn : DynLIS.CubeBlock.Fit q.n z.2) (hg : if up then Grew Y Y' z q.x₀ q.x₁ else Grew Y' Y z q.x₀ q.x₁) : let r := (K.legs q).event s z up
    V.legs q r.val.2.1 (winOf t k) Y' ps (a + 1) ∧ PickChanged (boxQ q t D) q.x₀ q.x₁ ps.length (ptAt ps) r.val.2.2 Y.toFinset Y'.toFinset ∧
      r.cost ≤ PL.unit q.n 0 * (q.T + (ps.length + 1) * (1 + 2 ^ k)) := by
  obtain ⟨-, e2, e3, e4, e5⟩ := (H.legs q hT).2.2 s _ Y ps a Y' z up h ha ((winOf_holds t k _).2 hz) hn hg
  refine ⟨e2, fun i hi => ?_, e5⟩
  have hp := hf.span _ (ptAt_mem (ps := ps) (i := (i : ℤ) + 1) (by omega) (by omega))
  have hi' : i < ((K.legs q).event s z up).val.2.2.length := by rw [e3]; exact hi
  refine ⟨_, List.getElem?_eq_getElem hi', ?_⟩
  obtain ⟨c1, c2⟩ := e4 i _ _ (ptAt_get hi) (List.getElem?_eq_getElem hi')
  generalize ((K.legs q).event s z up).val.2.2[i] = o at c1 c2
  refine ⟨fun x h1 h2 => ?_, fun x h1 h2 => ?_⟩
  · have c := c1 x h2 ((winOf_covers t k _ _).2 ⟨h1, hp.2⟩)
    cases up
    · simp only [Bool.false_eq_true, if_false] at c
      rw [hY.score, hY'.score] at c
      rw [← c]; exact ⟨fun h e => h (by exact_mod_cast e), fun h e => h (by exact_mod_cast e)⟩
    · simp only [if_true] at c
      rw [hY.score, hY'.score] at c
      rw [← c]; exact ⟨fun h e => h (by exact_mod_cast e.symm), fun h e => h (by exact_mod_cast e.symm)⟩
  · have c := c2 x h1 ((winOf_covers t k _ _).2 ⟨hp.1.le, h2⟩)
    unfold bump at c
    cases up
    · simp only [Bool.false_eq_true, if_false] at c
      rw [hY.score, hY'.score] at c
      by_cases b : ∃ I ∈ o.2, I.At x
      · rw [if_pos b] at c; exact ⟨fun _ => b, fun _ e => by rw [e] at c; omega⟩
      · rw [if_neg b] at c; exact ⟨fun h => absurd (by omega) h, fun h => absurd h b⟩
    · simp only [if_true] at c
      rw [hY.score, hY'.score] at c
      by_cases b : ∃ I ∈ o.2, I.At x
      · rw [if_pos b] at c; exact ⟨fun _ => b, fun _ e => by rw [e] at c; omega⟩
      · rw [if_neg b] at c; exact ⟨fun h => absurd (by omega) h, fun h => absurd h b⟩

/-- An event changes one point. -/
theorem step_of (hg : if up then Grew Y Y' z q.x₀ q.x₁ else Grew Y' Y z q.x₀ q.x₁) : PickStep Y.toFinset Y'.toFinset := by
  have key : ∀ {A B : List Point}, Grew A B z q.x₀ q.x₁ → z ∈ B.toFinset ∧ A.toFinset = B.toFinset.erase z := fun {A B} h => by
    obtain ⟨h1, h2, h3, -⟩ := h
    refine ⟨List.mem_toFinset.2 h2, ?_⟩
    ext c
    rw [h3, List.mem_toFinset, (sorted_nodup h1).mem_erase_iff, Finset.mem_erase, List.mem_toFinset]
  cases up
  · obtain ⟨a, b⟩ := key hg; exact ⟨z, Or.inr ⟨a, b⟩⟩
  · obtain ⟨a, b⟩ := key hg; exact ⟨z, Or.inl ⟨by rw [b]; exact Finset.notMem_erase _ _, by rw [b, Finset.insert_erase a]⟩⟩

/-! ### The state of a layer -/

/-- The type of the invariants of a selector (`LayerPick`). -/
abbrev RowInvQ (σ τ : Type) := PickBox → PickLegs σ → ℕ → ℤ × ℤ → (k : ℕ) → (ℤ → E.Pt) → ℕ → τ → σ → Finset E.Pt → ℕ → Prop

/-- **The state `x` of a layer is right** for the points `Y`: the legs are at most `age` events old, and the selector has `j` events in its log.  `h` is the bound `H` of `lem:pick`. -/
structure RowAt (K : BelowHalf.Piece.Inner σs σl) (V : Keep σs σl) (inv : RowInvQ σl τ) (κ : ℕ) (q : Spot) (t : BelowHalf.Term) (k D h : ℕ) (ps Y : List Point) (age : ℕ) (x : RowQ σl τ) (j : ℕ) : Prop where
  leg : ∃ a ≤ age, V.legs q x.leg (winOf t k) Y ps a
  pick : inv (boxQ q t D) (rowLegs K q) κ (q.x₀, q.x₁) ps.length (ptAt ps) h x.pick x.leg Y.toFinset j

theorem RowAt.older {inv : RowInvQ σl τ} {κ h age age' j : ℕ} {x : RowQ σl τ} (hx : RowAt K V inv κ q t k D h ps Y age x j) (ha : age ≤ age') : RowAt K V inv κ q t k D h ps Y age' x j :=
  ⟨let ⟨a, h1, h2⟩ := hx.leg; ⟨a, h1.trans ha, h2⟩, hx.pick⟩

variable {O : PickOps σl τ} {inv : RowInvQ σl τ} {R : Price} {h age j : ℕ} {x : RowQ σl τ}

/-- **Build** of a layer, from right legs. -/
theorem row_new (H : Imported K V PL PS) (hO : LayerPick O inv R) (hT : 1 ≤ q.T) {e : Entry} (hf : RowFit q e.term k D m ps) (hY : SpanPts e.pts) (hP : PickPts (boxQ q e.term D) q.x₀ q.x₁ h e.pts.toFinset)
    (hl : V.legs q ((K.legs q).build (winOf e.term k) e.pts ps).val (winOf e.term k) e.pts ps 0) : let r := rowNew K O q e k D ps
    RowAt K V inv (PL.unit q.n 0) q e.term k D h ps e.pts 0 r.val 0 ∧
      r.cost ≤ ((K.legs q).build (winOf e.term k) e.pts ps).cost + R.unit q.n (PL.unit q.n 0) * (1 + ps.length + h) := by
  obtain ⟨b, -, -⟩ := hO (boxQ q e.term D) (rowLegs K q) (PL.unit q.n 0) q.x₀ q.x₁ ps.length h (ptAt ps) hf.layer
  obtain ⟨b1, b2⟩ := b _ _ hP (reads_of H hT hf hY hl)
  rw [pivList_ptAt] at b1 b2
  simp only [rowNew, val_bind, val_pure, cost_bind, cost_pure, Nat.add_zero]
  exact ⟨⟨⟨0, le_rfl, hl⟩, b1⟩, Nat.add_le_add_left b2 _⟩

/-- **An event** in the span.  With `w` steps kept for each event in the log, `D` events pay for a new build of the selector. -/
theorem row_edit (H : Imported K V PL PS) (hO : LayerPick O inv R) (hT : 1 ≤ q.T) (hf : RowFit q t k D m ps) (hY : SpanPts Y) (hY' : SpanPts Y') (hP : PickPts (boxQ q t D) q.x₀ q.x₁ h Y'.toFinset) (ha : age < q.T)
    (hz : t.Sees z.2) (hn : DynLIS.CubeBlock.Fit q.n z.2) (hg : if up then Grew Y Y' z q.x₀ q.x₁ else Grew Y' Y z q.x₀ q.x₁) (hx : RowAt K V inv (PL.unit q.n 0) q t k D h ps Y age x j) {w : ℕ}
    (hw : R.unit q.n (PL.unit q.n 0) * h ≤ D * w) : let r := rowEdit K O q (boxQ q t D) z up x
    ∃ j', RowAt K V inv (PL.unit q.n 0) q t k D h ps Y' (age + 1) r.val j' ∧
      r.cost + j' * w ≤ j * w + (PL.unit q.n 0 * (q.T + (ps.length + 1) * (1 + 2 ^ k)) + R.unit q.n (PL.unit q.n 0) * (1 + ps.length) + w) := by
  obtain ⟨a, a1, a2⟩ := hx.leg
  obtain ⟨e1, e2, e3⟩ := leg_event (D := D) H hT hf hY hY' a2 (by omega) hz hn hg
  obtain ⟨-, ev, -⟩ := hO (boxQ q t D) (rowLegs K q) (PL.unit q.n 0) q.x₀ q.x₁ ps.length h (ptAt ps) hf.layer
  have := ev _ _ _ j _ _ _ hx.pick hP (step_of hg) (reads_of H hT hf hY' e1) e2
  rw [show (boxQ q t D).n = q.n from rfl, show (boxQ q t D).D = D from rfl] at this
  simp only [rowEdit, val_bind, val_pure, cost_bind, cost_pure, Nat.add_zero]
  generalize (K.legs q).event x.leg z up = r at *
  rcases this with ⟨-, c2, c3⟩ | ⟨c1, c2, c3⟩
  · refine ⟨j + 1, ⟨⟨a + 1, by omega, e1⟩, c2⟩, ?_⟩
    rw [Nat.add_mul, Nat.one_mul]; omega
  · refine ⟨0, ⟨⟨a + 1, by omega, e1⟩, c2⟩, ?_⟩
    have c1 : j + 1 = D := c1
    rw [← c1, Nat.add_mul, Nat.one_mul] at hw
    rw [Nat.mul_add] at c3
    omega

/-- **A query**: the maximum over the pivots of the layer that can be used. -/
theorem row_ask (hO : LayerPick O inv R) (hf : RowFit q t k D m ps) {κ : ℕ} (hx : RowAt K V inv κ q t k D h ps Y age x j) {i i' : ℤ} (h1 : t.l ≤ i) (h2 : i ≤ t.h) (h3 : t.v ≤ i') (h4 : i' ≤ t.w) :
    let r := O.read (boxQ q t D) (rowLegs K q) x.pick i i'
    PickAnswer q.x₀ q.x₁ ps.length (ptAt ps) Y.toFinset i i' r.val ∧ r.cost ≤ R.unit q.n κ * (1 + min D ps.length) :=
  (hO (boxQ q t D) (rowLegs K q) κ q.x₀ q.x₁ ps.length h (ptAt ps) hf.layer).2.2 _ _ _ j i i' hx.pick h1 h2 h3 h4

end RangeLIS.PaperText.Below.Trade
