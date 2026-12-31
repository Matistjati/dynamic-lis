module

public import RangeLIS.BelowHalf.SelBuild

/-!
# Part 4, the shared cold selector: questions, and `selGood`

* `clip_does`: the sites among `a … b` that a name and an argument both have are an interval.
* `best_does`, **`read_does`**: the maximum over them, and the first and the last best site. The best sites need not be neighbours; the first one is found from the maxima over
  `c … z`, which grow with `z`, the last one from those over `z … e`.
* **`selGood`**: the contract.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Sel

open Steps Ord
open DynLIS.CubeOuter (lg Price)
open DynLIS.CubeBlock.K3 (first last first_iff last_iff first_range last_range first_cost_le last_cost_le Cheap one_le_lg)

variable {B : Frame} {S : Src} {F M : PMat} {lo ad : ℤ → ℤ} {es : List ℤ} {o : ℤ → ℕ} {n κ : ℕ} {i x a b : ℤ}

namespace Tree

/-- The answers in the form that the proofs use: the sites are `c … e`. -/
theorem answer_of {A : PMat} {f : ℤ → ℤ} {c e v : ℤ} (hok : ∀ z, A.ok x z ↔ c ≤ z ∧ z ≤ e) (hval : ∀ z, A.val x z = f z) (h : IsHigh f c e v) :
    Best A x v ∧ ∀ z, Win A x z ↔ (c ≤ z ∧ z ≤ e) ∧ v ≤ f z := by
  have win : ∀ z, Win A x z ↔ (c ≤ z ∧ z ≤ e) ∧ v ≤ f z := fun z => by
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨⟨w, hw, rfl⟩, -⟩ := h
      exact ⟨(hok z).1 h1, by have := h2 w ((hok w).2 hw); rwa [hval, hval] at this⟩
    · rintro ⟨h1, h2⟩
      exact ⟨(hok z).2 h1, fun w hw => by rw [hval, hval]; exact (h.2 w ((hok w).1 hw).1 ((hok w).1 hw).2).trans h2⟩
  obtain ⟨⟨w, hw, e'⟩, -⟩ := id h
  exact ⟨⟨w, (win w).2 ⟨hw, e'.ge⟩, by rw [hval, e']⟩, win⟩

theorem clip_does (H : Family B F M lo ad) (R : S.Reads κ B F M lo ad) (hB : Fits B ad n) (i1 : B.n0 ≤ i) (i2 : i ≤ B.n1) (hx : x ≤ B.x1) (a b : ℤ) :
    let c := clip S B i x a b
    (∀ z, (within (offer F M i) a b).ok x z ↔ c.val.1 ≤ z ∧ z ≤ c.val.2) ∧
      ((B.s0 ≤ c.val.1 ∧ lo i ≤ c.val.1) ∧ c.val.2 ≤ B.s1 ∧ ∀ z, B.s0 ≤ z → z ≤ c.val.2 → ad z ≤ x) ∧ c.cost ≤ κ + (lg n * (κ + 1) + 1) := by
  obtain ⟨l1, l2⟩ := R.low i i1 i2
  have adm : ∀ z, B.s0 ≤ z → z ≤ B.s1 → (ad z ≤ x ↔ z ≤ (last B.s0 B.s1 fun z => do let t ← S.adm z; return decide (t ≤ x)).val) := fun z z1 z2 => by
    rw [← last_iff (fun j k h1 h2 h3 h => ?_) z1 z2]
    · simp only [val_bind, val_pure, decide_eq_true_eq, (R.adm z z1 z2).1]
    · simp only [val_bind, val_pure, decide_eq_true_eq, (R.adm j h1 (h2.trans h3)).1, (R.adm k (h1.trans h2) h3).1] at h ⊢
      exact (H.ad_mono j k h1 h2 h3).trans h
  have le := last_le B.s0 B.s1 fun z => do let t ← S.adm z; return decide (t ≤ x)
  have cst := last_cost_le (κ := κ) (p := fun z => do let t ← S.adm z; return decide (t ≤ x)) hB.sites fun z a b => by simpa using (R.adm z a b).2
  simp only [clip, val_bind, val_pure, cost_bind, cost_pure, l1]
  generalize (last B.s0 B.s1 fun z => do let t ← S.adm z; return decide (t ≤ x)) = e at adm le cst ⊢
  refine ⟨fun z => ?_, ⟨⟨by omega, by omega⟩, by omega, fun z z1 z2 => (adm z z1 (by omega)).2 (by omega)⟩, by omega⟩
  simp only [within, PMat.only, offer, H.okF, H.okM, true_and]
  constructor
  · rintro ⟨h1, ⟨-, h3, h4⟩, -, h6, h7⟩
    have := (adm z h3.1 h3.2).1 h6; omega
  · intro h
    exact ⟨by omega, ⟨⟨i1, i2⟩, by omega, by omega⟩, by omega, (adm z (by omega) (by omega)).2 (by omega), hx⟩

/-- The steps of one `part`, in a tree over at most `n + 1` sites. -/
def partCost (n κ : ℕ) : ℕ := 2 * (lg n + 1) * (lg n * (lg n + 2) + 2 * κ + 4)

/-- A right tree over all sites. -/
structure Whole (B : Frame) (F M : PMat) (lo ad : ℤ → ℤ) (es : List ℤ) (n : ℕ) (T : Tree) : Prop where
  is : T.Is B F M lo ad es n
  dep : T.dep ≤ lg n
  lo : T.lo = B.s0
  hi : T.hi = B.s1

/-- Any part of the sites that are there. -/
theorem part_in (H : Family B F M lo ad) (R : S.Reads κ B F M lo ad) (hr : Runs B F M es) {T : Tree} (hT : T.Whole B F M lo ad es n) (i1 : B.n0 ≤ i) (i2 : i ≤ B.n1)
    (hx : x ≤ B.x1) {c e : ℤ} (h1 : B.s0 ≤ c) (h2 : lo i ≤ c) (h3 : e ≤ B.s1) (h4 : ∀ z, B.s0 ≤ z → z ≤ e → ad z ≤ x) {l h : ℤ} (l1 : c ≤ l) (l2 : l ≤ h) (l3 : h ≤ e) :
    IsHigh (bidV F M i x) l h (part S i x l h T).val ∧ (part S i x l h T).cost ≤ partCost n κ := by
  have a : max l T.lo = l := by rw [hT.lo]; omega
  have b : min h T.hi = h := by rw [hT.hi]; omega
  have := part_does H R hr hT.is hT.dep (i := i) (x := x) (a := l) (b := h) ⟨⟨i1, i2⟩, by omega, by omega, by rw [b]; exact h4 h (by omega) l3, hx⟩
  unfold Does at this
  rwa [a, b] at this

/-- The steps of one question. -/
def readCost (n κ : ℕ) : ℕ := κ + (lg n * (κ + 1) + 1) + partCost n κ + 2 * (lg n * (partCost n κ + 1) + 1)

theorem best_does (H : Family B F M lo ad) (R : S.Reads κ B F M lo ad) (hr : Runs B F M es) (hB : Fits B ad n) {T : Tree} (hT : T.Whole B F M lo ad es n) (i1 : B.n0 ≤ i)
    (i2 : i ≤ B.n1) (hx : x ≤ B.x1) (a b : ℤ) :
    IsBest (within (offer F M i) a b) x (T.best S B i x a b).val ∧ (T.best S B i x a b).cost ≤ readCost n κ := by
  obtain ⟨c1, ⟨⟨c2, c3⟩, c4, c5⟩, c6⟩ := clip_does H R hB i1 i2 hx a b
  simp only [best, val_bind, cost_bind, val_ite, cost_ite, val_pure, cost_pure]
  generalize clip S B i x a b = c at *
  unfold readCost
  split_ifs with h
  · obtain ⟨p1, p2⟩ := part_in H R hr hT i1 i2 hx c2 c3 c4 c5 le_rfl h le_rfl
    exact ⟨(answer_of (A := within (offer F M i) a b) (f := bidV F M i x) c1 (fun z => rfl) p1).1, by omega⟩
  · exact ⟨fun z hz => by have := (c1 z).1 hz; omega, by omega⟩

/-- **One question.** -/
theorem read_does (H : Family B F M lo ad) (R : S.Reads κ B F M lo ad) (hr : Runs B F M es) (hB : Fits B ad n) {T : Tree} (hT : T.Whole B F M lo ad es n) (i1 : B.n0 ≤ i)
    (i2 : i ≤ B.n1) (hx : x ≤ B.x1) (a b : ℤ) :
    IsAnswer (within (offer F M i) a b) x (T.read S B i x a b).val ∧ (T.read S B i x a b).cost ≤ readCost n κ := by
  obtain ⟨c1, ⟨⟨c2, c3⟩, c4, c5⟩, c6⟩ := clip_does H R hB i1 i2 hx a b
  simp only [read, val_bind, cost_bind, val_ite, cost_ite, val_pure, cost_pure]
  generalize clip S B i x a b = c at *
  unfold readCost
  split_ifs with h
  swap
  · exact ⟨fun z hz => by have := (c1 z).1 hz; omega, by omega⟩
  have pin := fun l h l1 l2 l3 => part_in H R hr hT i1 i2 hx c2 c3 c4 c5 (l := l) (h := h) l1 l2 l3
  obtain ⟨p1, p2⟩ := pin _ _ le_rfl h le_rfl
  obtain ⟨bst, win⟩ := answer_of (A := within (offer F M i) a b) (f := bidV F M i x) c1 (fun z => rfl) p1
  have len : c.val.2 - c.val.1 ≤ n := by have := hB.sites; omega
  generalize (part S i x c.val.1 c.val.2 T) = v at *
  -- a best site up to `z`, and from `z` on
  have left : ∀ z, c.val.1 ≤ z → z ≤ c.val.2 → (v.val ≤ (part S i x c.val.1 z T).val ↔ ∃ w, w ≤ z ∧ Win (within (offer F M i) a b) x w) := fun z z1 z2 => by
    obtain ⟨⟨w, w1, hw⟩, q2⟩ := (pin c.val.1 z le_rfl z1 z2).1
    constructor
    · intro h'; exact ⟨w, w1.2, (win w).2 ⟨⟨w1.1, by omega⟩, by rwa [hw]⟩⟩
    · rintro ⟨u, u1, u2⟩; obtain ⟨u3, u4⟩ := (win u).1 u2; exact u4.trans (q2 u u3.1 u1)
  have right : ∀ z, c.val.1 ≤ z → z ≤ c.val.2 → (v.val ≤ (part S i x z c.val.2 T).val ↔ ∃ w, z ≤ w ∧ Win (within (offer F M i) a b) x w) := fun z z1 z2 => by
    obtain ⟨⟨w, w1, hw⟩, q2⟩ := (pin z c.val.2 z1 z2 le_rfl).1
    constructor
    · intro h'; exact ⟨w, w1.1, (win w).2 ⟨⟨by omega, w1.2⟩, by rwa [hw]⟩⟩
    · rintro ⟨u, u1, u2⟩; obtain ⟨u3, u4⟩ := (win u).1 u2; exact u4.trans (q2 u u1 u3.2)
  have up : DynLIS.CubeBlock.K3.Up c.val.1 c.val.2 fun z => do let u ← part S i x c.val.1 z T; return decide (v.val ≤ u) := fun j k j1 j2 j3 h' => by
    simp only [val_bind, val_pure, decide_eq_true_eq] at h' ⊢
    obtain ⟨w, w1, w2⟩ := (left j j1 (j2.trans j3)).1 h'
    exact (left k (j1.trans j2) j3).2 ⟨w, w1.trans j2, w2⟩
  have down : DynLIS.CubeBlock.K3.Down c.val.1 c.val.2 fun z => do let u ← part S i x z c.val.2 T; return decide (v.val ≤ u) := fun j k j1 j2 j3 h' => by
    simp only [val_bind, val_pure, decide_eq_true_eq] at h' ⊢
    obtain ⟨w, w1, w2⟩ := (right k (j1.trans j2) j3).1 h'
    exact (right j j1 (j2.trans j3)).2 ⟨w, j2.trans w1, w2⟩
  have fi := fun z z1 z2 => first_iff up (i := z) z1 z2
  have la := fun z z1 z2 => last_iff down (i := z) z1 z2
  simp only [val_bind, val_pure, decide_eq_true_eq] at fi la
  have fr := first_range (fun z => do let u ← part S i x c.val.1 z T; return decide (v.val ≤ u)) (show c.val.1 ≤ c.val.2 + 1 by omega)
  have lr := last_range (fun z => do let u ← part S i x z c.val.2 T; return decide (v.val ≤ u)) (show c.val.1 ≤ c.val.2 + 1 by omega)
  have fc := first_cost_le (κ := partCost n κ) (p := fun z => do let u ← part S i x c.val.1 z T; return decide (v.val ≤ u)) len fun z z1 z2 => by
    simpa using (pin c.val.1 z le_rfl z1 z2).2
  have lc := last_cost_le (κ := partCost n κ) (p := fun z => do let u ← part S i x z c.val.2 T; return decide (v.val ≤ u)) len fun z z1 z2 => by
    simpa using (pin z c.val.2 z1 z2 le_rfl).2
  generalize (first c.val.1 c.val.2 fun z => do let u ← part S i x c.val.1 z T; return decide (v.val ≤ u)) = f at *
  generalize (last c.val.1 c.val.2 fun z => do let u ← part S i x z c.val.2 T; return decide (v.val ≤ u)) = g at *
  obtain ⟨w, hw, -⟩ := id bst
  have wr := ((win w).1 hw).1
  have fw : ∀ u, Win (within (offer F M i) a b) x u → f.val ≤ u ∧ u ≤ g.val := fun u hu => by
    have ur := ((win u).1 hu).1
    exact ⟨(fi u ur.1 ur.2).1 ((left u ur.1 ur.2).2 ⟨u, le_rfl, hu⟩), (la u ur.1 ur.2).1 ((right u ur.1 ur.2).2 ⟨u, le_rfl, hu⟩)⟩
  have ww := fw w hw
  obtain ⟨u, u1, u2⟩ := (left f.val fr.1 (by omega)).1 ((fi f.val fr.1 (by omega)).2 le_rfl)
  obtain ⟨t, t1, t2⟩ := (right g.val (by omega) lr.2).1 ((la g.val (by omega) lr.2).2 le_rfl)
  obtain rfl : u = f.val := le_antisymm u1 (fw u u2).1
  obtain rfl : t = g.val := le_antisymm (fw t t2).2 t1
  exact ⟨⟨bst, ⟨u2, fun z hz => (fw z hz).1⟩, ⟨t2, fun z hz => (fw z hz).2⟩⟩, by omega⟩

end Tree

/-- **The shared cold selector.** -/
def selGood : {P // SelGood P} := by
  obtain ⟨P₂, h₂⟩ := Store.findGood
  obtain ⟨P, hP⟩ : Cheap fun n κ => (5 + (((lg n * (κ + 1) + 1) + κ + 2 * P₂.unit n (2 * κ) + (lg n * (2 * (lg n * (lg n + 2) + 2 * κ + 1) + 1) + 2) + 4) + 1) * (2 * lg n)) +
      (κ + (lg n * (κ + 1) + 1) + 2 * (lg n + 1) * (lg n * (lg n + 2) + 2 * κ + 4) + 2 * (lg n * (2 * (lg n + 1) * (lg n * (lg n + 2) + 2 * κ + 4) + 1) + 1)) := by cheap
  have hP' : ∀ n κ, (5 + (Tree.joinCost P₂ n κ (Tree.fullCost n κ (lg n)) + 1) * (2 * lg n)) + Tree.readCost n κ ≤ P.unit n κ := hP
  refine ⟨P, fun n κ B S F M lo ad es o H hB R hr ho => ?_⟩
  have hP'' := hP' n κ
  obtain ⟨a, b, c, d⟩ := Tree.build_does H R hr ho hB h₂
  have hT : (Tree.build S B es).val.Whole B F M lo ad es n := ⟨a, b, c.1, c.2⟩
  refine ⟨d.trans ?_, fun i x a b i1 i2 hx => ⟨(Tree.read_does H R hr hB hT i1 i2 hx a b).imp id fun h => by omega,
    (Tree.best_does H R hr hB hT i1 i2 hx a b).imp id fun h => by omega⟩⟩
  generalize ∑ z ∈ Finset.Ico B.s0 B.s1, o z = O
  generalize Tree.joinCost P₂ n κ (Tree.fullCost n κ (lg n)) + 1 = J at *
  have h1 := one_le_lg n
  have h2 : 2 * es.length + 1 + lg n * O ≤ 2 * lg n * (1 + es.length + O) := by nlinarith
  calc _ ≤ 5 * (1 + es.length) + J * (2 * lg n * (1 + es.length + O)) := by gcongr
    _ ≤ (5 + J * (2 * lg n)) * (1 + es.length + O) := by nlinarith
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

end RangeLIS.BelowHalf.Sel
