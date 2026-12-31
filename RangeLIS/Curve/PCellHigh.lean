import RangeLIS.Curve.PCellLife

/-!
# D4, one high cell: **`HighOk`** from the list of the statements

**Paper:** `lem:high-step`.

`high_of`: all statements of `PCellStatements.lean` with `StayOk` (`THStay.lean`) give `Comp.HighOk B highTool`.  Only the numbers of the layers, the names of the fields and the constants are put together here.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Tall

open Steps Comp
open WaveLIS (Point)
open RangeLIS.PaperText.Below (bits Ev)
open RangeLIS.BelowHalf.Meet (Shape Mat)

variable {A : Maker} {Z : Spec A} {W : Truth} {p : Par} {k : ℕ × ℕ} {κ₀ B b κ : ℕ} {I : Place} {q : Plot} {D v : ℕ}

theorem Site.seen_eq {N : Num} (h : Site W I N q v) (t : ℕ) : I.seen W q.dom t = ((home I q).own W t (t + 1)).length := by
  obtain ⟨-, b1, b2⟩ := h.box
  unfold Place.seen Place.own
  rw [List.filter_filter]
  congr 1
  refine List.filter_congr fun e _ => ?_
  rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
  show (q.dom.r₁ < e.c.2 ∧ e.c.2 ≤ q.dom.c₂) ∧ (I.a < e.c.1 ∧ e.c.1 ≤ I.b ∧ I.d < e.c.2 ∧ e.c.2 ≤ I.e) ↔ I.a < e.c.1 ∧ e.c.1 ≤ I.b ∧ q.dom.r₁ < e.c.2 ∧ e.c.2 ≤ q.dom.c₂
  omega

theorem Site.seen_sum {N : Num} (h : Site W I N q v) {u t : ℕ} (hu : u ≤ t) : ∑ s ∈ Finset.Ico u t, I.seen W q.dom s = ((home I q).own W u t).length := by
  induction t, hu using Nat.le_induction with
  | base => simp [Place.own_self]
  | succ t hu ih => rw [Finset.sum_Ico_succ_top hu, ih, h.seen_eq, Place.own_split hu (Nat.le_succ t), List.length_append]

theorem Site.pop_iff {N : Num} (h : Site W I N q v) (t : ℕ) (c : Point) : c ∈ (home I q).pop W t ↔ c ∈ I.pop W t ∧ q.dom.Sees c.2 := by
  obtain ⟨-, b1, b2⟩ := h.box
  unfold Place.pop
  rw [Finset.mem_filter, Finset.mem_filter]
  show c ∈ I.file W t ∧ (I.a < c.1 ∧ c.1 ≤ I.b) ∧ q.dom.r₁ < c.2 ∧ c.2 ≤ q.dom.c₂ ↔ (c ∈ I.file W t ∧ (I.a < c.1 ∧ c.1 ≤ I.b) ∧ I.d < c.2 ∧ c.2 ≤ I.e) ∧ q.dom.r₁ < c.2 ∧ c.2 ≤ q.dom.c₂
  constructor
  · rintro ⟨x1, x2, x3⟩; exact ⟨⟨x1, x2, by omega, by omega⟩, x3⟩
  · rintro ⟨⟨x1, x2, -⟩, x3⟩; exact ⟨x1, x2, x3⟩

theorem _root_.RangeLIS.Curve.Adopted.Good.wider {E : Adopted} {S : Shape} {M : ℕ → Mat} {ev at_ : ℕ → ℕ} {now κ φ κ' φ' Pa H : ℕ} (h : E.Good S M ev at_ now κ φ Pa H) (hκ : κ ≤ κ') (hφ : φ ≤ φ') : E.Good S M ev at_ now κ' φ' Pa H where
  dates := h.dates
  find s a b := ⟨(h.find s a b).1, (h.find s a b).2.1, (h.find s a b).2.2.trans hκ⟩
  date i a := ⟨(h.date i a).1, (h.date i a).2.trans hκ⟩
  index i a := ⟨(h.index i a).1, fun p hp => ⟨((h.index i a).2 p hp).1, ((h.index i a).2 p hp).2.trans hκ⟩⟩
  now_ s a b L hL o := ⟨(h.now_ s a b L hL o).1, (h.now_ s a b L hL o).2.trans (Nat.mul_le_mul_right _ hκ)⟩
  near i u t a b c d L hL o := ⟨(h.near i u t a b c d L hL o).1, (h.near i u t a b c d L hL o).2.1.trans (Nat.mul_le_mul_right _ hφ), (h.near i u t a b c d L hL o).2.2.trans (Nat.mul_le_mul_right _ hκ)⟩
  short := h.short
  allow := h.allow
  path := h.path

theorem _root_.RangeLIS.Curve.Standing.wider {z : Box} {E : List StandLayer} {T : ℕ → Mat} {X Y : StandLayer → ℕ → Mat} {ht : StandLayer → ℤ → ℤ} {ev : ℕ → ℕ} {at_ : StandLayer → ℕ → ℕ} {birth now n κ φ κ' φ' Pa H η : ℕ} {Λ : ℤ}
    (h : Standing z E T X Y ht ev at_ birth now n κ φ Pa H η Λ) (hκ : κ ≤ κ') (hφ : φ ≤ φ') : Standing z E T X Y ht ev at_ birth now n κ' φ' Pa H η Λ where
  some := h.some
  axes := h.axes
  legs l hl := ⟨(h.legs l hl).1, (h.legs l hl).2.1.wider hκ hφ, (h.legs l hl).2.2.wider hκ hφ⟩
  reads l hl i a := ⟨fun x j hx => ⟨((h.reads l hl i a).1 x j hx).1, ((h.reads l hl i a).1 x j hx).2.trans hκ⟩, fun x j hx => ⟨((h.reads l hl i a).2 x j hx).1, ((h.reads l hl i a).2 x j hx).2.trans hκ⟩⟩
  first := h.first
  bounds := h.bounds
  trees l hl s i a e he := ⟨(h.trees l hl s i a e he).1, (h.trees l hl s i a e he).2.trans hκ⟩
  offer := h.offer
  slope := h.slope
  sample := h.sample
  cover := h.cover
  masks := h.masks

/-- All facts about one state of the cell at the date `v`, with one constant `K'`. -/
structure Offer (Z : Spec A) (W : Truth) (p : Par) (st : Stage) (k : ℕ × ℕ) (κ₀ B κ K' : ℕ) (I : Place) (q : Plot) (c : Cell A) (v : ℕ) (shut : Bool) : Prop where
  good : c.Good Z W p k κ₀ B κ I q v
  fin : shut = true → c.Shut W I q κ v
  few : W.Q ≤ K'
  picks : (picks q).length = W.Q ∧ ∀ P ∈ picks q, (P ≠ [] ∧ P.length ≤ W.n ∧ P.Pairwise fun p r => r.1 < p.1 ∧ p.2 < r.2) ∧ (∀ c ∈ P, c ∈ (home I q).pop W q.D) ∧
    P.length * st.N.V ≤ K' * st.N.S ∧ P.length * st.N.S ≤ K' * (st.N.S + q.p)
  depth : ∀ (C : Term) (γ : ℕ) (L : Layer A), c.lays[γ]? = some L → let l := L.stand q.fx γ; let Y := deep W I c
    (∀ t, q.D ≤ t → t ≤ v → Y.A C l t = L.true_ W I q false t ∧ Y.C C l t = L.true_ W I q true t) ∧ (∀ x, Y.ht C l x = L.lay.ht x) ∧ ∀ i, (Y.at_ C l i ≤ v ↔ tms W I q i ≤ v) ∧ (tms W I q i ≤ v → Y.at_ C l i = tms W I q i)
  stand : ∀ C : Term, C.dom = q.dom → let Y := deep W I c
    ∃ H, Standing q.dom ((kit A).stand c) (I.score W) (Y.A C) (Y.C C) (Y.ht C) (I.seen W q.dom) (Y.at_ C) q.D v W.n K' K' (highPC st.N q.p + 1) H (bits W.n ^ 3) Y.steep
  stay : ∀ s : Bool, (s = true → c.Shut W I q κ v) → ∀ C : Term, C.dom = q.dom → ∀ (γ : ℕ) (l : StandLayer), ((kit A).stand c)[γ]? = some l → let u := if s then v else q.D; let F := (kit A).stay c γ s; let Y := deep W I c
    (F.p₀ = l.p₀ ∧ F.p₁ = l.p₁) ∧ F.Good (Y.ht C l) C.dom.r₁ C.dom.r₂ C.dom.c₁ C.dom.c₂ (Y.A C l u) (Y.C C l u) K' W.n
  geo : (∀ t, q.D ≤ t → t ≤ v → (∀ x, x ∈ (ptsT c t).val ↔ x ∈ (home I q).pop W t) ∧ (ptsT c t).val.Pairwise (fun x x' => x.1 < x'.1) ∧ (ptsT c t).cost ≤ K' * ((ptsT c t).val.length + 1)) ∧
    ∀ (γ : ℕ) (L : Layer A), c.lays[γ]? = some L → RangeLIS.BelowHalf.Sel.Marks I.a I.b 0 L.lay.last (fun x => ((kit A).mark c γ x).val) ∧ ∀ x, 0 ≤ x → x ≤ L.lay.last → ((kit A).mark c γ x).cost ≤ K' ∧ q.dom.Sees ((kit A).mark c γ x).val.2 ∧ (x < L.lay.last → ((kit A).mark c γ x).val.2 < ((kit A).mark c γ (x + 1)).val.2)
  shifts : (∀ i, tms W I q i < v → v = tms W I q (i + 1) → ∀ (γ : ℕ) (L : Layer A), c.lays[γ]? = some L → 1 ≤ ((home I q).own W (v - 1) v).length ∧ ∃ (V : List (List Shift × List Shift)) (VA VC : List Shift), c.turned = some V ∧ V[γ]? = some (VA, VC) ∧
      ((∀ x ∈ VA, (0 ≤ x.1 ∧ x.1 ≤ L.lay.last) ∧ x.2.1 ≤ x.2.2.1) ∧ ∀ x ∈ VC, (0 ≤ x.1 ∧ x.1 ≤ L.lay.last) ∧ x.2.1 ≤ x.2.2.1) ∧
      (∀ x a, (L.shape q.dom false).Feas x a → L.true_ W I q false v x a = L.true_ W I q false (tms W I q i) x a + nameLine VA a x) ∧
      (∀ a j, (L.shape q.dom true).Feas a j → L.true_ W I q true v a j = L.true_ W I q true (tms W I q i) a j + nameLine VC a j) ∧
      VA.length + VC.length ≤ K' * (L.lay.ps.size * ((home I q).own W (tms W I q i) v).length)) ∧
    (q.D < v → 1 ≤ ((home I q).own W (v - 1) v).length → c.turned = none ∨ ∃ i, tms W I q i < v ∧ v = tms W I q (i + 1))
  grab : ∀ L ∈ c.lays, ∀ t, q.D ≤ t → t ≤ v → let r := L.grabT q.fx t
    r.cost * st.N.S ≤ K' * q.p ∧ r.val.1.Reads (L.shape q.dom false) (L.true_ W I q false t) K' ∧ r.val.2.Reads (L.shape q.dom true) (L.true_ W I q true t) K'

/-- **`HighTerm` for one state**; `K''` pays the sum over the layers. -/
theorem Offer.term {st : Stage} {K' K'' : ℕ} {M : Meaning} {g : Gen} {C : Term} {shut : Bool} {c : Cell A} (h : Offer Z W p st k κ₀ B κ K' I q c v shut) (hs : Site W I st.N q v) (hS : 1 ≤ st.N.S) (hK : (K' + 1) * (W.Q + 1) ≤ K'')
    (hg : ¬ g.dom.Small) (hl : Living W I st.N M g q D v shut) (hC : C.dom = q.dom) (hP : M.PC C = highPC st.N q.p) (hA : M.AC C = highAC st.N q.p) :
    HighTerm st.N K'' W I M (depthOf ((kit A).one c W.n (bits W.n)) I W.es.length) ((kit A).one c W.n (bits W.n)) D g C := by
  have le : K' ≤ K'' := (Nat.le_succ _).trans ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans hK)
  have fx : c.fx = q.fx := h.good.same.1
  have birth := hl.birth
  have until_ := hl.until_
  have held_ : held (M.recs g.birth) g.dom = q.p := hl.recs.1.symm
  have dq := hs.dates.2.1
  have len : c.lays.length = W.Q := by rw [← h.picks.1, ← h.good.lays, List.length_map]
  -- the layers
  have lay : ∀ (γ : ℕ) (l : StandLayer), ((kit A).stand c)[γ]? = some l → ∃ L, c.lays[γ]? = some L ∧ L ∈ c.lays ∧ l = L.stand q.fx γ := fun γ l hl => by
    simp only [kit, List.getElem?_mapIdx, Option.map_eq_some_iff] at hl
    obtain ⟨L, hL, rfl⟩ := hl
    exact ⟨L, hL, List.mem_of_getElem? hL, by rw [fx]⟩
  have size : ∀ L ∈ c.lays, L.lay.ps.toList ∈ Tall.picks q ∧ 0 < L.lay.ps.size ∧ L.lay.last = (L.lay.ps.size : ℤ) - 1 := fun L hL => by
    have m : L.lay.ps.toList ∈ Tall.picks q := by rw [← h.good.lays]; exact List.mem_map_of_mem hL
    refine ⟨m, ?_, rfl⟩
    rw [← Array.length_toList]
    exact List.length_pos_iff.2 (h.picks.2 _ m).1.1
  have num : ∀ L ∈ c.lays, (L.lay.last + 1 - 0).toNat = L.lay.ps.size := fun L hL => by have := (size L hL).2.2; omega
  have serve : ∀ t, I.Serving W M.G g D t → q.D ≤ t ∧ t ≤ v := fun t ht => by
    unfold Place.Serving at ht; rwa [birth, until_] at ht
  refine ⟨?_, ⟨⟨?_, ?_⟩, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `stand`
    obtain ⟨H, x⟩ := h.stand C hC
    rw [birth, until_, hC, hP]
    exact ⟨H, x.wider le le⟩
  · show ((kit A).stand c).length = _
    simp only [kit, List.length_mapIdx]; exact len
  · exact h.few.trans le
  · intro γ l hl
    obtain ⟨L, hL, hm, rfl⟩ := lay γ l hl
    have := size L hm
    exact ⟨by show (0 : ℤ) ≤ L.lay.last; omega, rfl⟩
  · -- `thin`
    intro l hl
    obtain ⟨γ, hγ⟩ := List.getElem?_of_mem (show l ∈ (kit A).stand c from hl)
    obtain ⟨L, hL, hm, rfl⟩ := lay γ l hγ
    have a1 := (h.picks.2 _ (size L hm).1).2.2
    rw [Array.length_toList] at a1
    rw [show ((L.stand q.fx γ).p₁ + 1 - (L.stand q.fx γ).p₀).toNat = L.lay.ps.size from num L hm, held_]
    exact ⟨fun _ => a1.1.trans (Nat.mul_le_mul_right _ le), a1.2.trans (Nat.mul_le_mul_right _ le)⟩
  · rw [hC]; exact hs.box.1.2.1.le
  · -- `geo`
    refine ⟨fun γ x => ((kit A).mark c γ x).val, ⟨le_rfl, by show (2 : ℤ) * ((4 * W.n + 4 : ℕ) : ℤ) ≤ ((8 * W.n + 8 : ℕ) : ℤ); push_cast; omega⟩, fun t ht => ?_, fun γ l hl => ?_⟩
    · obtain ⟨g1, g2, g3⟩ := h.geo.1 t (serve t ht).1 (serve t ht).2
      refine ⟨fun x => ?_, g2, g3.trans (Nat.mul_le_mul_right _ le)⟩
      rw [hC, ← hs.pop_iff]; exact g1 x
    · obtain ⟨L, hL, hm, rfl⟩ := lay γ l hl
      obtain ⟨m1, m2⟩ := h.geo.2 γ L hL
      refine ⟨m1, fun x a1 a2 => ⟨rfl, (m2 x a1 a2).1.trans le, rfl, by rw [hC]; exact (m2 x a1 a2).2.1⟩, fun x a1 a2 => (m2 x a1 a2.le).2.2 a2, fun t _ => ⟨fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩⟩
  · -- `turned`
    intro hV γ l i hγ t1 t2
    obtain rfl : v = D := until_.symm.trans (by unfold Place.until_; rw [if_pos hV])
    obtain ⟨L, hL, hm, rfl⟩ := lay γ l hγ
    obtain ⟨d1, -, d3⟩ := h.depth C γ L hL
    have e1 := (d3 i).2 ((d3 i).1.1 t1.le)
    have e2 := (d3 (i + 1)).2 ((d3 (i + 1)).1.1 t2.ge)
    change v = _ at t2
    rw [show (depthOf ((kit A).one c W.n (bits W.n)) I W.es.length).at_ C (L.stand q.fx γ) i = tms W I q i from e1] at t1 ⊢
    rw [show (depthOf ((kit A).one c W.n (bits W.n)) I W.es.length).at_ C (L.stand q.fx γ) (i + 1) = tms W I q (i + 1) from e2] at t2
    obtain ⟨s1, V, VA, VC, s2, s3, s4, s5, s6, s7⟩ := h.shifts.1 i t1 t2 γ L hL
    have b0 : q.D ≤ tms W I q i := by
      have x := (h.good.each L hm).legs true
      have m := x.1.log
      have z := x.1.dates.1
      obtain ⟨_, m⟩ := m
      rw [show (L.side true).J.D₀ = q.D from by rw [show L.side true = L.two from rfl, (h.good.each L hm).linked.two.1]; rfl] at z
      rw [← z]; exact m.mono.monotone (Nat.zero_le i)
    refine ⟨⟨v - 1, by omega, by rw [hC, hs.seen_eq, show v - 1 + 1 = v by omega]; exact s1⟩, V, VA, VC, s2, s3, s4, ?_, ?_, ?_⟩
    · intro x a hx
      rw [hC] at hx
      have := s5 x a hx
      rwa [← (d1 v dq le_rfl).1, ← (d1 _ b0 t1.le).1] at this
    · intro a j hx
      rw [hC] at hx
      have := s6 a j hx
      rwa [← (d1 v dq le_rfl).2, ← (d1 _ b0 t1.le).2] at this
    · rw [hC, hs.seen_sum t1.le, show ((L.stand q.fx γ).p₁ + 1 - (L.stand q.fx γ).p₀).toNat = L.lay.ps.size from num L hm]
      exact s7.trans (Nat.mul_le_mul_right _ le)
  · -- `quiet`
    intro hV s hs1 hs2
    obtain rfl : v = D := until_.symm.trans (by unfold Place.until_; rw [if_pos hV])
    subst hs1
    rw [hC, hs.seen_eq] at hs2
    by_cases hD : q.D < s + 1
    · refine (h.shifts.2 hD hs2).imp_right fun ⟨i, i1, i2⟩ γ l hl => ?_
      obtain ⟨L, hL, hm, rfl⟩ := lay γ l hl
      obtain ⟨-, -, d3⟩ := h.depth C γ L hL
      exact ⟨i, by rw [show (depthOf ((kit A).one c W.n (bits W.n)) I W.es.length).at_ C (L.stand q.fx γ) i = tms W I q i from (d3 i).2 i1.le]; exact i1,
        by rw [show (depthOf ((kit A).one c W.n (bits W.n)) I W.es.length).at_ C (L.stand q.fx γ) (i + 1) = tms W I q (i + 1) from (d3 (i + 1)).2 i2.ge]; exact i2⟩
    · left
      have e : q.D = s + 1 := by omega
      show c.turned = none
      rw [h.good.turned, if_neg]
      rintro ⟨-, x⟩
      rw [← e, show (home I q).loc W q.D = 0 from Place.loc_birth (I := home I q)] at x
      omega
  · -- `stay`
    intro γ l hγ s hV
    have out : s = true → c.Shut W I q κ v := fun e => h.fin (by
      have a := hV e
      have b := hl.shut
      cases shut
      · exact absurd b.1 a
      · rfl)
    obtain ⟨x1, x2⟩ := h.stay s out C hC γ l hγ
    refine ⟨x1, ?_⟩
    rw [birth, until_]
    exact ⟨x2.axis, x2.depth, fun x a b => ⟨(x2.lo x a b).1, (x2.lo x a b).2.1, (x2.lo x a b).2.2.trans le⟩, fun j a b => ⟨(x2.hi j a b).1, (x2.hi j a b).2.1, (x2.hi j a b).2.2.trans le⟩,
      fun x j l r a b c d e f g => ⟨(x2.ask x j l r a b c d e f g).1, (x2.ask x j l r a b c d e f g).2.trans le⟩⟩
  · -- `grab`
    intro t ht
    obtain ⟨t1, t2⟩ := serve t ht
    have cost : ∀ L ∈ c.lays, (L.grabT c.fx t).cost ≤ K' * (highAC st.N q.p + 1) := fun L hL => by
      have a := (h.grab L hL t t1 t2).1
      rw [fx]
      unfold highAC
      have hd := Nat.lt_div_mul_add (a := q.p) (b := st.N.S) (by omega)
      refine Nat.le_of_mul_le_mul_right (a.trans ?_) (show 0 < st.N.S by omega)
      rw [Nat.mul_assoc]; refine Nat.mul_le_mul_left _ ?_
      rw [Nat.add_mul, Nat.one_mul]; exact hd.le
    obtain ⟨g1, g2⟩ := each_spec (fun l : Layer A => l.grabT c.fx t) c.lays cost
    have eg : (((kit A).one c W.n (bits W.n)).grab C t) = traverseL (fun l : Layer A => l.grabT c.fx t) c.lays := rfl
    refine ⟨?_, fun γ l hγ => ?_⟩
    · rw [eg, hA]
      refine g2.trans ?_
      rw [len]
      calc (K' * (highAC st.N q.p + 1) + 1) * (W.Q + 1) ≤ ((K' + 1) * (highAC st.N q.p + 1)) * (W.Q + 1) := Nat.mul_le_mul_right _ (by rw [Nat.add_mul, Nat.one_mul]; omega)
        _ = (K' + 1) * (W.Q + 1) * (highAC st.N q.p + 1) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ hK
    · obtain ⟨L, hL, hm, rfl⟩ := lay γ l hγ
      obtain ⟨-, r1, r2⟩ := h.grab L hm t t1 t2
      obtain ⟨d1, -, -⟩ := h.depth C γ L hL
      -- the walk to the layer `γ`
      set G : List (Entry × Entry) := (traverseL (fun l : Layer A => l.grabT c.fx t) c.lays).val with hG
      have gl : G.length = W.Q := by rw [g1, List.length_map, len]
      have walk : (Little.nthT G γ).val = some (L.grabT q.fx t).val ∧ (Little.nthT G γ).cost ≤ W.Q + 1 := by
        obtain ⟨a, b⟩ := Little.nth_spec G γ
        refine ⟨?_, gl ▸ b⟩
        rw [a, g1, List.getElem?_map, hL, fx]; rfl
      have paid : W.Q + 1 + K' ≤ K'' := le_trans (by nlinarith [Nat.zero_le (K' * W.Q)]) hK
      have ev1 : ∀ x a, ((((kit A).one c W.n (bits W.n)).leg G γ).1 x a).val = ((L.grabT q.fx t).val.1 x a).val ∧ ((((kit A).one c W.n (bits W.n)).leg G γ).1 x a).cost ≤ W.Q + 1 + ((L.grabT q.fx t).val.1 x a).cost := fun x a => by
        show ((Little.nthT G γ >>= fun r => (r.getD noEntry).1 x a).val = _) ∧ (Little.nthT G γ >>= fun r => (r.getD noEntry).1 x a).cost ≤ _
        rw [val_bind, cost_bind, walk.1]; exact ⟨rfl, Nat.add_le_add_right walk.2 _⟩
      have ev2 : ∀ x a, ((((kit A).one c W.n (bits W.n)).leg G γ).2 x a).val = ((L.grabT q.fx t).val.2 x a).val ∧ ((((kit A).one c W.n (bits W.n)).leg G γ).2 x a).cost ≤ W.Q + 1 + ((L.grabT q.fx t).val.2 x a).cost := fun x a => by
        show ((Little.nthT G γ >>= fun r => (r.getD noEntry).2 x a).val = _) ∧ (Little.nthT G γ >>= fun r => (r.getD noEntry).2 x a).cost ≤ _
        rw [val_bind, cost_bind, walk.1]; exact ⟨rfl, Nat.add_le_add_right walk.2 _⟩
      rw [eg, ← hG, hC]
      constructor
      · intro x a hx
        obtain ⟨y1, y2⟩ := r1 x a hx
        exact ⟨(ev1 x a).1.trans (y1.trans (congrFun (congrFun (d1 t t1 t2).1 x) a).symm), (ev1 x a).2.trans ((Nat.add_le_add_left y2 _).trans paid)⟩
      · intro x a hx
        obtain ⟨y1, y2⟩ := r2 x a hx
        exact ⟨(ev2 x a).1.trans (y1.trans (congrFun (congrFun (d1 t t1 t2).2 x) a).symm), (ev2 x a).2.trans ((Nat.add_le_add_left y2 _).trans paid)⟩

end RangeLIS.Curve.Ind.Tall
