import RangeLIS.PaperText.PLog

/-!
# A query

* `Best r S`: the number `r` is the current sum of a feasible pivot, and no feasible pivot of `S` has a greater one.
* `askLow_does`, `askHigh_does`: "The saved descent in each still gives a winner there. Evaluate that winner with the **current** legs." (one part, one sublist)
* `partsT_does`: "take the largest value found, returning `-∞` when no pivot is feasible"; `allT_does`: "If `k ≤ D` just enumerate at query time."
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below.Pick

open RangeLIS.Steps RangeLIS.BelowHalf.Ord RangeLIS.BelowHalf.Sel
open RangeLIS.BelowHalf.Store (Dir)
open RangeLIS.PaperText.E (OnePer Anti ch len)
open DynLIS.CubeOuter (Price lg)

variable {σ : Type} {q : PickBox} {L : PickLegs σ} {a b : ℤ} {k H κ U V : ℕ} {p : ℤ → E.Pt} {P P₀ : Finset E.Pt} {x z : ℤ} {st : State σ} {B : Big σ}

structure Best (a b : ℤ) (k : ℕ) (p : ℤ → E.Pt) (P : Finset E.Pt) (x z : ℤ) (r : Option ℤ) (S : ℤ → Prop) : Prop where
  sound : ∀ v, r = some v → ∃ i, feas k p x z i ∧ v = cur a b p P x z i
  top : ∀ i, feas k p x z i → S i → ∃ v, r = some v ∧ cur a b p P x z i ≤ v

theorem Best.mono {r : Option ℤ} {S S' : ℤ → Prop} (h : Best a b k p P x z r S) (hS : ∀ i, feas k p x z i → S' i → S i) : Best a b k p P x z r S' :=
  ⟨h.sound, fun i hi h' => h.top i hi (hS i hi h')⟩

theorem Best.better {r r' : Option ℤ} {S S' : ℤ → Prop} (h : Best a b k p P x z r S) (h' : Best a b k p P x z r' S') : Best a b k p P x z (better r r') fun i => S i ∨ S' i := by
  rcases r with _ | u
  · refine ⟨h'.sound, fun i hi hs => ?_⟩
    rcases hs with hs | hs
    · obtain ⟨v, e, -⟩ := h.top i hi hs; exact absurd e (by simp)
    · exact h'.top i hi hs
  · rcases r' with _ | v
    · refine ⟨h.sound, fun i hi hs => ?_⟩
      rcases hs with hs | hs
      · exact h.top i hi hs
      · obtain ⟨v, e, -⟩ := h'.top i hi hs; exact absurd e (by simp)
    · refine ⟨fun w e => ?_, fun i hi hs => ⟨max u v, rfl, ?_⟩⟩
      · obtain rfl : max u v = w := Option.some.inj e
        rcases max_choice u v with e' | e' <;> rw [e']
        · exact h.sound u rfl
        · exact h'.sound v rfl
      · rcases hs with hs | hs
        · obtain ⟨w, e, c⟩ := h.top i hi hs; obtain rfl := Option.some.inj e; exact c.trans (le_max_left _ _)
        · obtain ⟨w, e, c⟩ := h'.top i hi hs; obtain rfl := Option.some.inj e; exact c.trans (le_max_right _ _)

/-- `none` if there is nothing to find -/
theorem Best.none {S : ℤ → Prop} (h : ∀ i, feas k p x z i → ¬ S i) : Best a b k p P x z none S := ⟨fun _ e => absurd e (by simp), fun i hi hs => absurd hs (h i hi)⟩

theorem Best.answer {r : Option ℤ} (h : Best a b k p P x z r fun _ => True) : PickAnswer a b k p P x z r := by
  rcases r with _ | v
  · intro i hi hf
    obtain ⟨v, e, -⟩ := h.top i ⟨⟨by omega, by omega⟩, hf⟩ trivial
    exact absurd e (by simp)
  · constructor
    · obtain ⟨i, hi, e⟩ := h.sound v rfl
      refine ⟨i.toNat, by have := hi.1; omega, ?_⟩
      rw [Int.toNat_of_nonneg hi.1.1]
      exact ⟨hi.2, e⟩
    · rintro w ⟨i, hi, hf, rfl⟩
      obtain ⟨v', e, c⟩ := h.top i ⟨⟨by omega, by omega⟩, hf⟩ trivial
      obtain rfl := Option.some.inj e
      exact c

/-- two reads -/
theorem sumT_does (hr : PickReads L κ q a b k p st.now P) (hb : InBox q x z) {i : ℤ} (hi : feas k p x z i) :
    (sumT L st.now x z i.toNat).val = cur a b p P x z i ∧ (sumT L st.now x z i.toNat).cost ≤ 2 * κ := by
  obtain ⟨h1, h2⟩ := PickReads_at hr hi.1.1 hi.1.2
  obtain ⟨a1, a2⟩ := h1 x hb.x1 hi.2.1
  obtain ⟨b1, b2⟩ := h2 z hi.2.2 hb.z2
  simp only [sumT, val_bind, cost_bind, val_pure, cost_pure, a1, b1]
  exact ⟨rfl, by omega⟩

/-! ### Enumeration -/

theorem allT_does (hy : Heights k p st.ys) (hr : PickReads L κ q a b k p st.now P) (hb : InBox q x z) : ∀ i : ℕ, i ≤ k →
    Best a b k p P x z (allT L st.now st.ys x z i).val (fun j => j < i) ∧ (allT L st.now st.ys x z i).cost ≤ (2 * κ + 1) * i + 1 := by
  intro i
  induction i with
  | zero => intro _; exact ⟨Best.none fun j hj h => by have := hj.1.1; push_cast at h; omega, by simp [allT]⟩
  | succ i ih =>
    intro hi
    obtain ⟨h1, h2⟩ := ih (by omega)
    simp only [allT, val_bind, cost_bind, cost_tick, val_ite, cost_ite, val_pure, cost_pure, hy.get i hi]
    split_ifs with hf
    · have hf' : feas k p x z i := ⟨⟨by omega, by omega⟩, hf⟩
      obtain ⟨s1, s2⟩ := sumT_does hr hb hf'
      rw [Int.toNat_natCast] at s1 s2
      refine ⟨(h1.better (r' := some _) (S' := fun j => j = i) ⟨fun v e => ⟨i, hf', by rw [← s1]; exact (Option.some.inj e).symm⟩, fun j _ e => ⟨_, rfl, by rw [s1, e]⟩⟩).mono
        fun j _ h => by push_cast at h; omega, ?_⟩
      rw [Nat.mul_succ]; omega
    · refine ⟨h1.mono fun j hj h => ?_, by rw [Nat.mul_succ]; omega⟩
      rcases (show j ≤ i by push_cast at h; omega).eq_or_lt with rfl | h
      · exact absurd hj.2 hf
      · exact h

/-! ### One part -/

/-- "Each part has identical accumulated change": the winner of the last build is a winner now. -/
theorem still (hl : LogOk q a b k p V P₀ P B.log) (hb : InBox q x z) {c d : ℤ} (hw : Whole B.log x z c d) {i l : ℤ} (hi : feas k p x z i) (hl' : feas k p x z l) (i1 : c ≤ i) (i2 : i < d) (l1 : c ≤ l) (l2 : l < d) (h : cur a b p P₀ x z i ≤ cur a b p P₀ x z l) :
    cur a b p P x z i ≤ cur a b p P x z l := by
  have := hl.diff x z hb i l hi hl' (hw i l i1 i2 l1 l2)
  omega

section
variable (hq : PickLayer q a b k p) (hy : Heights k p st.ys) (hm : st.mid = (firstAt st.ys q.z1).val) (hT : Trees q L κ a b k p st.ys U P₀ B)
  (hl : LogOk q a b k p V P₀ P B.log) (hr : PickReads L κ q a b k p st.now P) (hb : InBox q x z) {c d : ℤ} (hw : Whole B.log x z c d)
include hq hy hm hT hl hr hb hw

theorem askLow_does : Best a b k p P x z (askLow q L st B x z c d).val (fun i => (c ≤ i ∧ i < d) ∧ i < st.mid) ∧ (askLow q L st B x z c d).cost ≤ U + 2 * κ := by
  have T := hT.low
  have m := marks_of hq hy; have mi := m.mid_in
  rcases e : B.low with _ | t <;> rw [e] at T <;> simp only [askLow, e, val_pure, cost_pure, val_bind, cost_bind]
  · have T' : (firstAt st.ys q.z1).val - 1 < 0 := T
    exact ⟨Best.none fun i hi h => by have := hi.1; omega, Nat.zero_le _⟩
  · obtain ⟨r1, r2⟩ := read_wins T (i := x) (x := z) hb.x1 hb.x2 hb.z2 c (d - 1)
    rw [hm]
    generalize t.read (srcLow q L st.ys B.old) (frameLow q (firstAt st.ys q.z1).val) x z c (d - 1) = r at *
    have ok : ∀ i, feas k p x z i → i < (firstAt st.ys q.z1).val → (lowF q a p P₀ (firstAt st.ys q.z1).val fun x => (firstAt st.ys x).val).ok x i ∧
        (lowM q b p P₀ (firstAt st.ys q.z1).val).ok i z := fun i hi h =>
      ⟨⟨⟨hb.x1, hb.x2⟩, ⟨hi.1.1, by omega⟩, (m.lo x i hi.1.1 hi.1.2).1 hi.2.1⟩, ⟨hi.1.1, by omega⟩, hb.z1, hb.z2⟩
    rcases hv : r.val with _ | w <;> rw [hv] at r1
    · simp only [val_pure, cost_pure]
      refine ⟨Best.none fun i hi h => ?_, by omega⟩
      exact r1 i h.1.1 (by omega) (ok i hi h.2)
    · simp only [val_pure, cost_pure, val_bind, cost_bind]
      obtain ⟨w1, ⟨⟨-, w2, w3⟩, -⟩, w4⟩ := r1
      have hf : feas k p x z w.2.1 := ⟨⟨w2.1, by omega⟩, (m.lo x _ w2.1 (by omega)).2 w3, by
        have := (m.mid w.2.1 w2.1 (by omega)).not.2 (by omega); have := hb.z1; omega⟩
      obtain ⟨s1, s2⟩ := sumT_does hr hb hf
      refine ⟨⟨fun v e => ⟨_, hf, by rw [← s1]; exact (Option.some.inj e).symm⟩, fun i hi h => ⟨_, rfl, ?_⟩⟩, by omega⟩
      rw [s1]
      exact still hl hb hw hi hf h.1.1 h.1.2 w1.1 (by omega) (w4 i h.1.1 (by omega) (ok i hi h.2).1 (ok i hi h.2).2)

theorem askHigh_does : Best a b k p P x z (askHigh q L st B x z c d).val (fun i => (c ≤ i ∧ i < d) ∧ st.mid ≤ i) ∧ (askHigh q L st B x z c d).cost ≤ U + 2 * κ := by
  have T := hT.high
  have m := marks_of hq hy; have mi := m.mid_in; have hs := hy.size
  rcases e : B.high with _ | t <;> rw [e] at T <;> simp only [askHigh, e, val_pure, cost_pure, val_bind, cost_bind]
  · have T' : -(firstAt st.ys q.z1).val < -((st.ys.size : ℤ) - 1) := T
    exact ⟨Best.none fun i hi h => by have := hi.1; omega, Nat.zero_le _⟩
  · obtain ⟨r1, r2⟩ := read_wins T (i := -z) (x := -x) (neg_le_neg hb.z2) (neg_le_neg hb.z1) (neg_le_neg hb.x1) (-(d - 1)) (-c)
    rw [hm]
    generalize t.read (srcHigh q L st.ys B.old) (frameHigh q st.ys.size (firstAt st.ys q.z1).val) (-z) (-x) (-(d - 1)) (-c) = r at *
    have ok : ∀ i, feas k p x z i → (firstAt st.ys q.z1).val ≤ i → (highF q b k p P₀ (firstAt st.ys q.z1).val fun z => (lastAt st.ys z).val).ok (-z) (-i) ∧
        (highM q a k p P₀ (firstAt st.ys q.z1).val).ok (-i) (-x) := fun i hi h => by
      have h1 := (m.hi z i hi.1.1 hi.1.2).1 hi.2.2
      have := hi.1; have := hb.x1; have := hb.x2; have := hb.z1; have := hb.z2
      exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by beta_reduce at h1 ⊢; rw [neg_neg]; omega⟩, ⟨by omega, by omega⟩, by omega, by omega⟩
    rcases hv : r.val with _ | w <;> rw [hv] at r1
    · simp only [val_pure, cost_pure]
      refine ⟨Best.none fun i hi h => ?_, by omega⟩
      exact r1 (-i) (by omega) (by omega) (ok i hi h.2)
    · simp only [val_pure, cost_pure, val_bind, cost_bind]
      obtain ⟨w1, ⟨⟨-, w2, w3⟩, -⟩, w4⟩ := r1
      beta_reduce at w3
      rw [neg_neg] at w3
      have hf : feas k p x z (-w.2.1) := ⟨⟨by omega, by omega⟩, by
        have := (m.mid (-w.2.1) (by omega) (by omega)).2 (by omega); have := hb.x2; have := hq.order; omega, (m.hi z _ (by omega) (by omega)).2 (by omega)⟩
      obtain ⟨s1, s2⟩ := sumT_does hr hb hf
      refine ⟨⟨fun v e => ⟨_, hf, by rw [← s1]; exact (Option.some.inj e).symm⟩, fun i hi h => ⟨_, rfl, ?_⟩⟩, by omega⟩
      rw [s1]
      refine still hl hb hw hi hf h.1.1 h.1.2 (by omega) (by omega) ?_
      have := w4 (-i) (by omega) (by omega) (ok i hi h.2).1 (ok i hi h.2).2
      simp only [highF, highM, neg_neg] at this
      unfold cur; omega

end

/-! ### All parts -/

/-- **The parts**: `c :: l` is sorted and contains every boundary from `c` on; the pivots before the last cut are done. -/
theorem partsT_does (hq : PickLayer q a b k p) (hy : Heights k p st.ys) (hm : st.mid = (firstAt st.ys q.z1).val) (hT : Trees q L κ a b k p st.ys U P₀ B)
    (hl : LogOk q a b k p V P₀ P B.log) (hr : PickReads L κ q a b k p st.now P) (hb : InBox q x z) : ∀ (l : List ℤ) (c : ℤ), (c :: l).Pairwise (· ≤ ·) →
    (∀ v ∈ (cutsT x z B.log).val, v ≤ c ∨ v ∈ l) → Best a b k p P x z (partsT q L st B x z c l).val (fun i => c ≤ i ∧ ∃ d ∈ l, i < d) ∧
      (partsT q L st B x z c l).cost ≤ (2 * (U + 2 * κ) + 1) * l.length + 1 := by
  intro l
  induction l with
  | nil => intro c _ _; exact ⟨Best.none fun i _ ⟨_, d, h, _⟩ => absurd h List.not_mem_nil, by simp [partsT]⟩
  | cons d l ih =>
    intro c hs hc
    obtain ⟨s1, s2⟩ := List.pairwise_cons.1 hs
    have cd := s1 d List.mem_cons_self
    have hw : Whole B.log x z c d := whole_of (fun v hv => (hc v hv).imp_right fun h => (List.mem_cons.1 h).elim (fun e => e.ge) fun h => (List.pairwise_cons.1 s2).1 v h)
      fun e he => (hl.ends x z hb e he).2
    obtain ⟨l1, l2⟩ := askLow_does hq hy hm hT hl hr hb hw
    obtain ⟨h1, h2⟩ := askHigh_does hq hy hm hT hl hr hb hw
    obtain ⟨r1, r2⟩ := ih d s2 fun v hv => (hc v hv).elim (fun h => Or.inl (h.trans cd)) fun h => (List.mem_cons.1 h).imp_left fun e => e.le
    simp only [partsT, val_bind, cost_bind, cost_tick, val_pure, cost_pure, List.length_cons]
    refine ⟨((l1.better h1).better r1).mono fun i _ ⟨i1, e, he, i2⟩ => ?_, by rw [Nat.mul_succ]; omega⟩
    by_cases h : i < d
    · left; by_cases h' : i < st.mid
      · exact Or.inl ⟨⟨i1, h⟩, h'⟩
      · exact Or.inr ⟨⟨i1, h⟩, by omega⟩
    · right
      rcases List.mem_cons.1 he with rfl | he
      · omega
      · exact ⟨by omega, e, he, i2⟩

end RangeLIS.PaperText.Below.Pick
