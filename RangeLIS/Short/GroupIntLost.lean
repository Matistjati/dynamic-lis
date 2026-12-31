import RangeLIS.Short.GroupIntProg

/-!
# Short proof: lem:group-intervals, the lost layers

**Paper:** eq:lost, for the halving: a layer is lost for an interval if it cannot be used at one of its two ends.  A new end loses only layers that are lost for the interval around it, and those that miss one more pair: at most `ηQ` for each depth (**`cut_lost`**).
-/

set_option autoImplicit false

namespace RangeLIS.Short.Grp

open RangeLIS.Steps
open RangeLIS.Curve (Screen Piece Box)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L)
open RangeLIS.Short.Pass

open Classical in
/-- The layers that cannot be used between two neighbours. -/
noncomputable def lostN (C : Calc) (W : Truth) (D f : ℕ) (lo up : Option Rep) (j : ℕ) (t : Term) (ls : List LayerView) : ℕ :=
  ls.zipIdx.countP fun x => decide ¬ (loUse C W D f lo j x.2 t x.1 ∧ upUse C W D f up j x.2 t x.1)

theorem countP_or_le {α : Type} (l : List α) {p q r : α → Bool} (h : ∀ x ∈ l, p x = true → q x = true ∨ r x = true) : l.countP p ≤ l.countP q + l.countP r := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have a := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    have c := h x List.mem_cons_self
    simp only [List.countP_cons]
    by_cases hp : p x = true
    · rcases c hp with e | e <;> simp only [hp, e, if_true] <;> split_ifs <;> omega
    · rw [if_neg hp]; omega

section
variable {τ : Type} {b n ω κ cφ cρ : ℕ} {C : Calc} {W : Truth} {K : Desk τ} {X : Parts} {u D : ℕ} {src : ℕ → List PaperText.Below.Pt} {f : ℕ}

open Classical in
/-- The layers that miss one pair. -/
theorem miss_le (A : At b n ω κ cφ cρ C W K X u D src) (hf : 1 ≤ f ∧ f ≤ C.t) {j : ℕ} {t : TermView} (ht : ((X.group f).term j).val = some t) {ls : List LayerView} (hb : t.body = .high ls) {x y : ℤ} (hy : t.box.End y) :
    ls.zipIdx.countP (fun l => decide (t.box.Site x ∧ ¬ (l.1.at_ W (C.slab C.I f) D).Hits (transAt W (C.slab C.I f) D) x y)) ≤ ls.length / L n ^ 3 := by
  by_cases hx : t.box.Site x
  · have d := ((term_good A hf ht).high ls hb).2.2.2.2.2 x y hx hy
    rw [A.truth.2.1] at d
    rw [Nat.le_div_iff_mul_le (Nat.pow_pos (by have := Curve.Text.six_le n; omega)), Nat.mul_comm]
    refine le_trans (Nat.mul_le_mul_left _ ?_) d
    have e : ls = ls.zipIdx.map Prod.fst := by simp
    conv_rhs => rw [e]
    rw [List.countP_map]
    exact List.countP_mono_left fun l _ h => decide_eq_true (of_decide_eq_true h).2
  · exact (List.countP_eq_zero.2 fun l _ h => hx (of_decide_eq_true h).1).trans_le (Nat.zero_le _)

/-- **What a solved end loses**, as an upper and as a lower neighbour. -/
theorem end_lost (A : At b n ω κ cφ cρ C W K X u D src) (hf : 1 ≤ f ∧ f ≤ C.t) {q : Quest} {r : Rep} (hr : RepOk C W (X.group f) D f r) (told : Told C W (X.group f) D f q r) {j : ℕ} {t : TermView} (ht : ((X.group f).term j).val = some t)
    {ls : List LayerView} (hb : t.body = .high ls) {z : ℤ} (hz : t.box.End z) :
    (z ≤ r.z → ∃ y, t.box.End y ∧ ∀ (k : ℕ) l, ls[k]? = some l → ¬ upUse C W D f (some r) j k t.box l →
      ¬ (loUse C W D f q.lo j k t.box l ∧ upUse C W D f q.up j k t.box l) ∨ (t.box.Site r.x ∧ ¬ (l.at_ W (C.slab C.I f) D).Hits (transAt W (C.slab C.I f) D) r.x y)) ∧
    (r.z ≤ z → ∃ y, t.box.End y ∧ ∀ (k : ℕ) l, ls[k]? = some l → ¬ loUse C W D f (some r) j k t.box l →
      ¬ (loUse C W D f q.lo j k t.box l ∧ upUse C W D f q.up j k t.box l) ∨ (t.box.Site r.x ∧ ¬ (l.at_ W (C.slab C.I f) D).Hits (transAt W (C.slab C.I f) D) r.x y)) := by
  have cc := (term_good A hf ht).box.2
  have said : t.box.End r.z → t.box.Site r.x → ∀ (k : ℕ) l, ls[k]? = some l → ¬ r.Said j k →
      ¬ (loUse C W D f q.lo j k t.box l ∧ upUse C W D f q.up j k t.box l) ∨ (t.box.Site r.x ∧ ¬ (l.at_ W (C.slab C.I f) D).Hits (transAt W (C.slab C.I f) D) r.x r.z) := fun e s k l hl ns => by
    obtain ⟨ps, h1, -, -⟩ := high_rep A hf hr ht hb ⟨s, e⟩
    rw [told j ps h1 t ls ht hb k l hl, not_and_or] at ns
    exact ns.imp id fun h => ⟨s, h⟩
  constructor
  · intro le
    by_cases c : r.z ≤ t.box.C₁
    · refine ⟨r.z, ⟨hz.1.trans le, c⟩, fun k l hl nu => ?_⟩
      unfold upUse at nu
      push Not at nu
      obtain ⟨r', hr', s, nu⟩ := nu
      cases Option.some.inj hr'
      rw [if_pos c] at nu
      exact said ⟨hz.1.trans le, c⟩ s k l hl nu
    · refine ⟨t.box.C₁, ⟨cc, le_rfl⟩, fun k l hl nu => ?_⟩
      unfold upUse at nu
      push Not at nu
      obtain ⟨r', hr', s, nu⟩ := nu
      cases Option.some.inj hr'
      rw [if_neg c] at nu
      exact Or.inr ⟨s, nu⟩
  · intro le
    by_cases c : t.box.C₀ ≤ r.z
    · refine ⟨r.z, ⟨c, le.trans hz.2⟩, fun k l hl nu => ?_⟩
      unfold loUse at nu
      push Not at nu
      obtain ⟨r', hr', s, nu⟩ := nu
      cases Option.some.inj hr'
      rw [if_pos c] at nu
      exact said ⟨c, le.trans hz.2⟩ s k l hl nu
    · refine ⟨t.box.C₀, ⟨le_rfl, cc⟩, fun k l hl nu => ?_⟩
      unfold loUse at nu
      push Not at nu
      obtain ⟨r', hr', s, nu⟩ := nu
      cases Option.some.inj hr'
      rw [if_neg c] at nu
      exact Or.inr ⟨s, nu⟩

/-- **A new end.**  `q` is solved with the report `r`; then between `q.lo` and `r`, and between `r` and `q.up`, at most `ηQ` more layers are lost. -/
theorem cut_lost (A : At b n ω κ cφ cρ C W K X u D src) (hf : 1 ≤ f ∧ f ≤ C.t) {q : Quest} {r : Rep} (hr : RepOk C W (X.group f) D f r) (told : Told C W (X.group f) D f q r) {j : ℕ} {t : TermView} (ht : ((X.group f).term j).val = some t)
    {ls : List LayerView} (hb : t.body = .high ls) {z : ℤ} (hz : t.box.End z) :
    (z ≤ r.z → lostN C W D f q.lo (some r) j t.box ls ≤ lostN C W D f q.lo q.up j t.box ls + ls.length / L n ^ 3) ∧ (r.z ≤ z → lostN C W D f (some r) q.up j t.box ls ≤ lostN C W D f q.lo q.up j t.box ls + ls.length / L n ^ 3) := by
  classical
  obtain ⟨h1, h2⟩ := end_lost A hf hr told ht hb hz
  constructor
  · intro le
    obtain ⟨y, hy, h⟩ := h1 le
    refine (countP_or_le _ fun x hx p => ?_).trans (Nat.add_le_add_left (miss_le A hf ht hb (x := r.x) hy) _)
    have hl := List.mem_zipIdx_iff_getElem?.1 hx
    have p := of_decide_eq_true p
    rcases not_and_or.1 p with p | p
    · exact Or.inl (decide_eq_true fun c => p c.1)
    · exact (h x.2 x.1 hl p).imp decide_eq_true decide_eq_true
  · intro le
    obtain ⟨y, hy, h⟩ := h2 le
    refine (countP_or_le _ fun x hx p => ?_).trans (Nat.add_le_add_left (miss_le A hf ht hb (x := r.x) hy) _)
    have hl := List.mem_zipIdx_iff_getElem?.1 hx
    have p := of_decide_eq_true p
    rcases not_and_or.1 p with p | p
    · exact (h x.2 x.1 hl p).imp decide_eq_true decide_eq_true
    · exact Or.inl (decide_eq_true fun c => p c.2)

/-- Two new ends of the same question. -/
theorem two_lost (A : At b n ω κ cφ cρ C W K X u D src) (hf : 1 ≤ f ∧ f ≤ C.t) {q q' : Quest} (same : q'.lo = q.lo ∧ q'.up = q.up) {r r' : Rep} (hr : RepOk C W (X.group f) D f r) (hr' : RepOk C W (X.group f) D f r') (told : Told C W (X.group f) D f q r) (told' : Told C W (X.group f) D f q' r')
    {j : ℕ} {t : TermView} (ht : ((X.group f).term j).val = some t) {ls : List LayerView} (hb : t.body = .high ls) {z : ℤ} (hz : t.box.End z) (h1 : r.z ≤ z) (h2 : z ≤ r'.z) :
    lostN C W D f (some r) (some r') j t.box ls ≤ lostN C W D f q.lo q.up j t.box ls + 2 * (ls.length / L n ^ 3) := by
  classical
  obtain ⟨-, a⟩ := end_lost A hf hr told ht hb hz
  obtain ⟨b, -⟩ := end_lost A hf hr' told' ht hb hz
  obtain ⟨y, hy, a⟩ := a h1
  obtain ⟨y', hy', b⟩ := b h2
  rw [same.1, same.2] at b
  have m1 := miss_le A hf ht hb (x := r.x) hy
  have m2 := miss_le A hf ht hb (x := r'.x) hy'
  have s1 := countP_or_le ls.zipIdx (p := fun x => decide ¬ (loUse C W D f (some r) j x.2 t.box x.1 ∧ upUse C W D f (some r') j x.2 t.box x.1)) (q := fun x => decide ¬ (loUse C W D f q.lo j x.2 t.box x.1 ∧ upUse C W D f q.up j x.2 t.box x.1))
    (r := fun l => decide (t.box.Site r.x ∧ ¬ (l.1.at_ W (C.slab C.I f) D).Hits (transAt W (C.slab C.I f) D) r.x y) || decide (t.box.Site r'.x ∧ ¬ (l.1.at_ W (C.slab C.I f) D).Hits (transAt W (C.slab C.I f) D) r'.x y')) fun x hx p => by
      have hl := List.mem_zipIdx_iff_getElem?.1 hx
      rw [Bool.or_eq_true]
      rcases not_and_or.1 (of_decide_eq_true p) with p | p
      · exact (a x.2 x.1 hl p).imp decide_eq_true fun h => Or.inl (decide_eq_true h)
      · exact (b x.2 x.1 hl p).imp decide_eq_true fun h => Or.inr (decide_eq_true h)
  have s2 := countP_or_le ls.zipIdx (p := fun l => decide (t.box.Site r.x ∧ ¬ (l.1.at_ W (C.slab C.I f) D).Hits (transAt W (C.slab C.I f) D) r.x y) || decide (t.box.Site r'.x ∧ ¬ (l.1.at_ W (C.slab C.I f) D).Hits (transAt W (C.slab C.I f) D) r'.x y'))
    (q := fun l => decide (t.box.Site r.x ∧ ¬ (l.1.at_ W (C.slab C.I f) D).Hits (transAt W (C.slab C.I f) D) r.x y)) (r := fun l => decide (t.box.Site r'.x ∧ ¬ (l.1.at_ W (C.slab C.I f) D).Hits (transAt W (C.slab C.I f) D) r'.x y')) fun x _ h => Bool.or_eq_true _ _ ▸ h
  unfold lostN
  omega

end

end RangeLIS.Short.Grp
