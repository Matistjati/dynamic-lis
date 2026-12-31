import RangeLIS.Short.GroupHighMain
import RangeLIS.Short.GroupOrd
import RangeLIS.Short.SweepItem
import RangeLIS.Short.ClaimsSide

/-!
# Short proof: the situation `At` of the contract in the words of `Contacts*`

* `gAt`: the group `f` at a date, as a `Pass.Group`: `F^{f-1}` and `T_f`; `gAt_ok`, `siteOf_iff`, `val_eq`.
* `fam_path`: `F^{f-1}` changes by at most `3k` signed patches.
* `layer_ok`: a layer of a right view is a `Pass.Layer.Ok` at both dates (lem:steep).
* `con`: which event concerns which term; `seen_card`, `con_few`: "every event concerns `≲ 1` of the terms".
-/

set_option autoImplicit false

namespace RangeLIS.Short.Grp

open RangeLIS.Steps
open RangeLIS.Curve (Screen Piece Runs full tot Path)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L)
open RangeLIS.BelowHalf.Meet (Mat Rising)
open RangeLIS.BelowHalf.Store (Splits)
open RangeLIS.Short.Pass
open OldRow (Old Req)

/-- The group `f` at the date `D`. -/
noncomputable def gAt (C : Calc) (W : Truth) (f D : ℕ) : Group := ⟨C.fst (f - 1), C.i₁, C.I.d, C.I.e, C.F D (f - 1), transAt W (C.slab C.I f) D⟩

section
variable {τ : Type} {b n ω κ cφ cρ : ℕ} {C : Calc} {W : Truth} {K : Desk τ} {X : Parts} {u D : ℕ} {src : ℕ → List PaperText.Below.Pt} {f : ℕ}

theorem cuts_mono (A : At b n ω κ cφ cρ C W K X u D src) : ∀ f g, f ≤ g → g ≤ C.t → C.cut f ≤ C.cut g := fun f g h => by
  induction h with
  | refl => intro _; exact le_rfl
  | @step g _ ih => intro hg; exact (ih (by omega)).trans (A.calc_.cuts.2.2 g (by omega))

theorem slab_ok (A : At b n ω κ cφ cρ C W K X u D src) (hf : 1 ≤ f ∧ f ≤ C.t) : (C.slab C.I f).Ok W := by
  have P := A.calc_.place.1
  have c0 := cuts_mono A 0 (f - 1) (by omega) (by omega)
  have c1 := cuts_mono A (f - 1) f (by omega) hf.2
  have c2 := cuts_mono A f C.t hf.2 le_rfl
  have e := A.calc_.cuts.2.1
  exact ⟨⟨P.slab.1.trans (by rw [← e.1]; exact c0), c1, le_trans (by rw [← e.2]; exact c2) P.slab.2.2⟩, P.labels, P.birth⟩

/-- The dates `u` and `D` are in the life of the calculation. -/
theorem date_ok (A : At b n ω κ cφ cρ C W K X u D src) : (C.I.D₀ ≤ u ∧ u ≤ D) ∧ C.I.D₀ ≤ D ∧ D ≤ D := ⟨A.dates, A.dates.1.trans A.dates.2, le_rfl⟩

/-- Heights. -/
theorem range_ok (A : At b n ω κ cφ cρ C W K X u D src) : 0 ≤ C.I.d ∧ C.I.d ≤ C.I.e ∧ C.I.e ≤ n := by
  have := A.calc_.place.1.labels; rw [A.truth.2.1] at this; exact this

theorem trans_ord (A : At b n ω κ cφ cρ C W K X u D src) (hf : 1 ≤ f ∧ f ≤ C.t) (D' : ℕ) : Ord C.I.d C.I.e C.I.d C.I.e (transAt W (C.slab C.I f) D') := by
  obtain ⟨p1, p2⟩ := pts_ok (I := C.slab C.I f) (u := D') A.truth.1
  exact ord_iff.2 (steep_a_order p1 p2 (by have := (Om_big W.n).2; omega) C.I.d C.I.e C.I.d C.I.e (slab_ok A hf).slab.2.1 (marks_ends (slab_ok A hf).slab.2.1 C.I.d C.I.e)).1

theorem gAt_ok (A : At b n ω κ cφ cρ C W K X u D src) (hf : 1 ≤ f ∧ f ≤ C.t) {D' : ℕ} (h1 : C.I.D₀ ≤ D') (h2 : D' ≤ D) : (gAt C W f D').Ok :=
  ⟨ord_iff.2 (A.calc_.rise D' h1 h2 (f - 1) (by omega)), trans_ord A hf D'⟩

theorem site_iff (A : At b n ω κ cφ cρ C W K X u D src) (hf : 1 ≤ f ∧ f ≤ C.t) {D' : ℕ} (h1 : C.I.D₀ ≤ D') (h2 : D' ≤ D) {i z x : ℤ} (hi : C.fst (f - 1) ≤ i ∧ i ≤ C.i₁) (hz : C.I.d ≤ z ∧ z ≤ C.I.e) :
    First (C.axis C.I f) (C.F D' (f - 1)) (transAt W (C.slab C.I f) D') (C.F D' f) i z x ↔ (gAt C W f D').SiteOf i z x :=
  lbest_first (A.calc_.pass D' h1 h2 f hf.1 hf.2 (hi.1.trans hi.2)) ⟨hi, hz⟩

theorem val_eq (A : At b n ω κ cφ cρ C W K X u D src) (hf : 1 ≤ f ∧ f ≤ C.t) {D' : ℕ} (h1 : C.I.D₀ ≤ D') (h2 : D' ≤ D) {i z : ℤ} (hi : C.fst (f - 1) ≤ i ∧ i ≤ C.i₁) (hz : C.I.d ≤ z ∧ z ≤ C.I.e) :
    C.F D' f i z = (gAt C W f D').val i z := by
  have P := A.calc_.pass D' h1 h2 f hf.1 hf.2 (hi.1.trans hi.2)
  have p : (C.axis C.I f).Has i z := ⟨hi, hz⟩
  obtain ⟨x, hx⟩ := P.first p
  have := ((lbest_first P p).1 hx).mx.symm
  exact ((RangeLIS.Short.best_iff.1 hx.1).2.symm.trans this)

/-- The site of a pair is at most its end. -/
theorem site_le (A : At b n ω κ cφ cρ C W K X u D src) (hf : 1 ≤ f ∧ f ≤ C.t) {D' : ℕ} (h1 : C.I.D₀ ≤ D') (h2 : D' ≤ D) {i z x : ℤ} (hi : C.fst (f - 1) ≤ i ∧ i ≤ C.i₁) (hz : C.I.d ≤ z ∧ z ≤ C.I.e) (hx : (gAt C W f D').SiteOf i z x) : x ≤ z :=
  A.calc_.site D' h1 h2 f hf.1 hf.2 i z x hi.1 hi.2 hz.1 hz.2 ((site_iff A hf h1 h2 hi hz).2 hx)

/-- **The family changes by `3k` signed patches.** -/
theorem fam_path (A : At b n ω κ cφ cρ C W K X u D src) (hf : f ≤ C.t) : Path (full (C.fst f) C.i₁ C.I.d C.I.e) (3 * (C.I.own W u D).length) (C.F u f) (C.F D f) := by
  have key : ∀ D', u ≤ D' → D' ≤ D → Path (full (C.fst f) C.i₁ C.I.d C.I.e) (3 * (C.I.own W u D').length) (C.F u f) (C.F D' f) := fun D' h => by
    induction h with
    | refl =>
      intro _
      exact Curve.Low.Path.more (Curve.Path.refl (A.calc_.rise u A.dates.1 A.dates.2 f hf)) (Nat.zero_le _)
    | @step D' h ih =>
      intro h'
      have a := ih (by omega)
      have e := A.calc_.event D' (A.dates.1.trans h) (by omega) f hf
      rw [Place.own_split (I := C.I) h (Nat.le_succ D'), List.length_append, Nat.mul_add]
      exact a.trans e
  exact key D A.dates.2 le_rfl

/-! ### Layers -/

/-- **A layer of a right view.** -/
theorem layer_ok (A : At b n ω κ cφ cρ C W K X u D src) (hf : 1 ≤ f ∧ f ≤ C.t) {l : LayerView} {t : Term} {k : ℕ} (g : l.Good W (C.slab C.I f) u D ω κ cφ cρ False t k) (ht : t.In C.I.d C.I.e) (sep : t.X₁ < t.C₀) :
    (l.at_ W (C.slab C.I f) u).Ok t (transAt W (C.slab C.I f) u) ∧ (l.at_ W (C.slab C.I f) D).Ok t (transAt W (C.slab C.I f) D) := by
  have r1 := g.fst.rising
  have r2 := g.snd.rising
  have of : ∀ D' x p z, t.Site x → 1 ≤ p → p ≤ l.W → t.End z → (l.at_ W (C.slab C.I f) D').fl x p + (l.at_ W (C.slab C.I f) D').sl p z ≤ transAt W (C.slab C.I f) D' x z := fun D' x p z hx p1 p2 hz => by
    obtain ⟨q1, q2⟩ := pts_ok (I := C.slab C.I f) (u := D') A.truth.1
    have i := g.inside p p1 p2
    have r := range_ok A
    have om := (Om_big W.n).1
    rw [A.truth.2.1] at om
    have := ht.x₀; have := ht.c₁; have := hx.1; have := hx.2; have := hz.1; have := hz.2
    exact (steep_b (h₀ := C.I.d) (h₁ := C.I.e) q1 q2 (by rw [A.truth.2.1]; omega) (g.marks.1 p p1 p2) ⟨by omega, by omega⟩ (by omega) (by omega) (by omega)).1
  exact ⟨⟨ord_iff.2 r1.1, ord_iff.2 r2.1, of u⟩, ⟨ord_iff.2 r1.2, ord_iff.2 r2.2, of D⟩⟩

/-- A layer has not more pivots than there are heights. -/
theorem layer_size (A : At b n ω κ cφ cρ C W K X u D src) {l : LayerView} {t : Term} {k : ℕ} (g : l.Good W (C.slab C.I f) u D ω κ cφ cρ False t k) (ht : t.In C.I.d C.I.e) : l.W ≤ n := by
  by_contra h
  have key : ∀ m : ℕ, (m : ℤ) + 1 ≤ l.W → (l.mk' 1).2 + m ≤ (l.mk' (m + 1)).2 := fun m => by
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm; push_cast at hm ⊢
      have := ih (by omega)
      have := g.up (m + 1) (m + 1 + 1) (by omega) (by omega) hm
      omega
  have a := key n (by omega)
  have b1 := (g.inside 1 le_rfl (by omega)).1
  have b2 := (g.inside (n + 1) (by omega) (by omega)).2
  have := ht.x₀; have := ht.c₁; have := range_ok A
  omega

/-! ### Which event concerns which term -/

/-- The event `v` of the slab concerns the term. -/
def con (C : Calc) (W : Truth) (u D f : ℕ) (P : Placed) (v : Fin (C.evts W u D f)) : Prop := match f, v with
  | 0, _ => False
  | f + 1, v => P.X₀ < (((C.slab C.I (f + 1)).own W u D).get v).c.2 ∧ (((C.slab C.I (f + 1)).own W u D).get v).c.2 ≤ P.C₁

open Classical in
theorem count_get {α : Type} (l : List α) (p : α → Prop) : (Finset.univ.filter fun i : Fin l.length => p (l.get i)).card = (l.filter fun x => decide (p x)).length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have : (Finset.univ.filter fun i : Fin (x :: l).length => p ((x :: l).get i)).card = (if p x then 1 else 0) + (Finset.univ.filter fun i : Fin l.length => p (l.get i)).card := by
      rw [Finset.card_filter, Finset.card_filter]; exact Fin.sum_univ_succ _
    rw [this, ih, List.filter_cons]
    split_ifs <;> simp_all; omega

open Classical in
theorem con_card (hf : 1 ≤ f) (P : Placed) : (Finset.univ.filter fun v => con C W u D f P v).card = seen W (C.slab C.I f) u D P.X₀ P.C₁ := by
  cases f with
  | zero => omega
  | succ f => exact (count_get _ fun v : RangeLIS.PaperText.Below.Ev => P.X₀ < v.c.2 ∧ v.c.2 ≤ P.C₁).trans (by unfold seen; congr 2; funext v; exact decide_eq_decide.2 Iff.rfl)

open Classical in
/-- **"every event concerns `≲ 1` of the terms"**: at most `c` at each of the `δ` depths. -/
theorem con_few {ι : Type} [Fintype ι] {P : ι → Placed} {δ c : ℕ} (H : Tree P δ c) (v : Fin (C.evts W u D f)) : (Finset.univ.filter fun t => con C W u D f (P t) v).card ≤ δ * c := by
  cases f with
  | zero =>
    have e : (Finset.univ.filter fun t => con C W u D 0 (P t) v) = ∅ := Finset.filter_eq_empty_iff.2 fun {t} _ h => h
    rw [e]; exact Nat.zero_le _
  | succ f =>
    set h := (((C.slab C.I (f + 1)).own W u D).get v).c.2 with hh
    have sub : (Finset.univ.filter fun t => con C W u D (f + 1) (P t) v) ⊆ (Finset.range δ).biUnion fun e => Finset.univ.filter fun t => (P t).d = e ∧ (P t).X₀ < h ∧ h ≤ (P t).C₁ := fun t ht => by
      have : (P t).X₀ < h ∧ h ≤ (P t).C₁ := (Finset.mem_filter.1 ht).2
      exact Finset.mem_biUnion.2 ⟨_, Finset.mem_range.2 (H.depth t), by simp [this]⟩
    refine (Finset.card_le_card sub).trans ((Finset.card_biUnion_le_card_mul _ _ c fun e _ => ?_).trans (by rw [Finset.card_range]))
    rcases Finset.eq_empty_or_nonempty (Finset.univ.filter fun t => (P t).d = e ∧ (P t).X₀ < h ∧ h ≤ (P t).C₁) with z | ⟨s, hs⟩
    · rw [z]; simp
    · obtain ⟨s1, s2, s3⟩ := (Finset.mem_filter.1 hs).2
      refine (Finset.card_le_card fun t ht => ?_).trans (H.few s)
      obtain ⟨t1, t2, t3⟩ := (Finset.mem_filter.1 ht).2
      have i := H.inside s; have j := H.inside t
      have := H.disjoint t s (by rw [t1, s1])
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by rw [t1, s1], by omega⟩

end

end RangeLIS.Short.Grp
