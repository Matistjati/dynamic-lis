import RangeLIS.Curve.RStatements

/-!
# Counting: a mask on an ordered list

**Paper:** `lem:signed`, `lem:history`, `lem:new-maxima`.

R1: "If `D` also arises from `k` unit masks, at most `2 k` ordered boxes are genuinely nonconstant, including after transposition."  H1: "A mask is partial on at most two boxes of an ordered list. Every box strictly between two hit boxes is full. … Consequently the sum of internal variations
on ordered line segments of a sum of `r` signed masks is at most `4 r`."

* `partial_two`: a mask is partial on at most two boxes of an ordered list.
* `Masks.nonflat`: a sum of `k` signed masks is not constant on at most `2 k` of them.
* `Masks.lines`: its variation on ordered lines is at most `4 k` in all.
* `Path.masks`: the difference of the ends of a path of `k` steps is a sum of `k` signed masks.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open RangeLIS.BelowHalf.Meet (Shape Mat Rising Boxed Edit Top Wins)

/-- A mask is neither all nor nothing of the box. -/
def Part (A : ℤ → ℤ → Prop) (b : Box) : Prop := (∃ p j, b.Has p j ∧ A p j) ∧ ∃ p j, b.Has p j ∧ ¬ A p j

/-- A box strictly between two boxes that the mask meets is full. -/
theorem between_full {A : ℤ → ℤ → Prop} (hA : Boxed A) {a b c : Box} (h1 : a.r₂ ≤ b.r₁ ∧ a.c₂ ≤ b.c₁) (h2 : b.r₂ ≤ c.r₁ ∧ b.c₂ ≤ c.c₁) (ha : ∃ p j, a.Has p j ∧ A p j)
    (hc : ∃ p j, c.Has p j ∧ A p j) : ∀ p j, b.Has p j → A p j := by
  obtain ⟨p, j, h, hp⟩ := ha
  obtain ⟨q, k, h', hq⟩ := hc
  intro z x hz
  unfold Box.Has at h h' hz
  exact hA p q j k z x hp hq (by omega) (by omega) (by omega) (by omega)

open Classical in
/-- **"A mask is partial on at most two boxes of an ordered list."** -/
theorem partial_two {A : ℤ → ℤ → Prop} (hA : Boxed A) {L : List Box} (hL : Ordered L) : L.countP (fun b => decide (Part A b)) ≤ 2 := by
  rw [List.countP_eq_length_filter]
  have h1 : (L.filter fun b => decide (Part A b)).Pairwise fun a b => a.r₂ ≤ b.r₁ ∧ a.c₂ ≤ b.c₁ := List.Pairwise.filter _ hL
  have h2 : ∀ b ∈ L.filter fun b => decide (Part A b), Part A b := fun b hb => by simpa using (List.mem_filter.1 hb).2
  generalize (L.filter fun b => decide (Part A b)) = F at h1 h2
  match F, h1, h2 with
  | [], _, _ => simp
  | [_], _, _ => simp
  | [_, _], _, _ => simp
  | a :: b :: c :: F, h1, h2 =>
    exfalso
    simp only [List.pairwise_cons, List.mem_cons] at h1
    obtain ⟨p, j, h, n⟩ := (h2 b (by simp)).2
    exact n (between_full hA (h1.1 b (Or.inl rfl)) (h1.2.1 c (Or.inl rfl)) (h2 a (by simp)).1 (h2 c (by simp)).1 p j h)

theorem full_or_empty {A : ℤ → ℤ → Prop} {b : Box} (h : ¬ Part A b) : (∀ p j, b.Has p j → A p j) ∨ ∀ p j, b.Has p j → ¬ A p j := by
  by_contra hc
  push Not at hc
  obtain ⟨⟨p, j, h1, h2⟩, q, k, h3, h4⟩ := hc
  exact h ⟨⟨q, k, h3, h4⟩, p, j, h1, h2⟩

/-! ### One step -/

/-- One step on the entries, as a mask and a sign. -/
theorem OneStep.cases {S : Shape} {M M' : Mat} (h : OneStep S M M') :
    ∃ A, Boxed A ∧ ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ ∀ p j, S.Feas p j → (A p j → M' p j = M p j + e) ∧ (¬ A p j → M' p j = M p j) := by
  obtain ⟨A, h | h⟩ := h
  · exact ⟨A, h.box, 1, Or.inl rfl, fun p j f => ⟨h.gain p j, h.same p j f⟩⟩
  · exact ⟨A, h.box, -1, Or.inr rfl, fun p j f => ⟨fun a => by have := h.gain p j a; omega, fun a => (h.same p j f a).symm⟩⟩

/-- The other way round. -/
theorem OneStep.of {S : Shape} {M M' : Mat} {A : ℤ → ℤ → Prop} (hA : Boxed A) (sub : ∀ p j, A p j → S.Feas p j) (up : Bool)
    (h : ∀ p j, S.Feas p j → (A p j → M' p j = M p j + BelowHalf.Dual.sign up) ∧ (¬ A p j → M' p j = M p j)) : OneStep S M M' := by
  cases up
  · refine ⟨A, Or.inr ⟨sub, hA, fun p j a => ?_, fun p j f a => ((h p j f).2 a).symm⟩⟩
    have := (h p j (sub p j a)).1 a
    simp only [BelowHalf.Dual.sign, Bool.false_eq_true, ↓reduceIte] at this; omega
  · exact ⟨A, Or.inl ⟨sub, hA, fun p j a => by simpa [BelowHalf.Dual.sign] using (h p j (sub p j a)).1 a, fun p j f a => (h p j f).2 a⟩⟩

theorem OneStep.sub {S : Shape} {M M' N : Mat} (h : OneStep S M M') : OneStep S (fun p j => M p j - N p j) (fun p j => M' p j - N p j) := by
  obtain ⟨A, h | h⟩ := h
  · exact ⟨A, Or.inl ⟨h.sub, h.box, fun p j a => by have := h.gain p j a; omega, fun p j f a => by have := h.same p j f a; omega⟩⟩
  · exact ⟨A, Or.inr ⟨h.sub, h.box, fun p j a => by have := h.gain p j a; omega, fun p j f a => by have := h.same p j f a; omega⟩⟩

theorem Path.masks {S : Shape} {k : ℕ} {M M' : Mat} (h : Path S k M M') : Masks S k fun p j => M' p j - M p j := by
  induction h with
  | refl _ => exact Masks.zero fun p j _ => sub_self _
  | step _ h _ ih => exact Masks.step ih h.sub

theorem Path.rising {S : Shape} {k : ℕ} {M M' : Mat} (h : Path S k M M') : Rising S M ∧ Rising S M' := by
  induction h with
  | refl h => exact ⟨h, h⟩
  | step _ _ h ih => exact ⟨ih.1, h⟩

theorem Masks.congr {S : Shape} {k : ℕ} {D D' : Mat} (h : Masks S k D) (e : ∀ p j, S.Feas p j → D' p j = D p j) : Masks S k D' := by
  cases h with
  | zero h => exact Masks.zero fun p j f => (e p j f).trans (h p j f)
  | step h h' =>
    refine Masks.step h ?_
    obtain ⟨A, h | h⟩ := h'
    · exact ⟨A, Or.inl ⟨h.sub, h.box, fun p j a => (e p j (h.sub p j a)).trans (h.gain p j a), fun p j f a => (e p j f).trans (h.same p j f a)⟩⟩
    · exact ⟨A, Or.inr ⟨h.sub, h.box, fun p j a => by rw [e p j (h.sub p j a)]; exact h.gain p j a, fun p j f a => by rw [e p j f]; exact h.same p j f a⟩⟩

/-! ### Boxes that are not constant -/

open Classical in
/-- **"At most `2 k` ordered boxes are genuinely nonconstant."** -/
theorem Masks.nonflat {S : Shape} {k : ℕ} {D : Mat} (h : Masks S k D) {L : List Box} (hL : Ordered L) (hin : ∀ b ∈ L, b.In S) :
    L.countP (fun b => decide (¬ Flat D b)) ≤ 2 * k := by
  induction h with
  | zero h =>
    refine le_of_eq ((List.countP_eq_zero).2 fun b hb => ?_)
    simp only [decide_not, Bool.not_eq_true', decide_eq_false_iff_not, not_not]
    exact ⟨0, fun p j f => h p j ((hin b hb).2 p j f)⟩
  | @step k D D' _ h ih =>
    obtain ⟨A, hA, e, -, he⟩ := h.cases
    have h2 := partial_two hA hL
    have key : L.countP (fun b => decide (¬ Flat D' b)) ≤ L.countP (fun b => decide (¬ Flat D b)) + L.countP (fun b => decide (Part A b)) := by
      clear h2 ih hL
      induction L with
      | nil => simp
      | cons b L ih =>
        have ih := ih fun b hb => hin b (List.mem_cons_of_mem _ hb)
        have hb := (hin b List.mem_cons_self).2
        have : ¬ Flat D' b → ¬ Flat D b ∨ Part A b := by
          intro n
          by_contra hc
          push Not at hc
          obtain ⟨⟨c, hc1⟩, hc2⟩ := hc
          rcases full_or_empty hc2 with hf | hf
          · exact n ⟨c + e, fun p j f => by rw [(he p j (hb p j f)).1 (hf p j f), hc1 p j f]⟩
          · exact n ⟨c, fun p j f => by rw [(he p j (hb p j f)).2 (hf p j f), hc1 p j f]⟩
        simp only [List.countP_cons, decide_eq_true_eq]
        split_ifs <;> first | omega | tauto
    omega

/-! ### Variation on lines -/

theorem vary_mono {g : ℤ → ℤ} {l h l' h' : ℤ} (h1 : l ≤ l') (h2 : h' ≤ h) : vary g l' h' ≤ vary g l h :=
  Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico h1 h2)

theorem vary_add {g : ℤ → ℤ} {l m h : ℤ} (h1 : l ≤ m) (h2 : m ≤ h) : vary g l m + vary g m h = vary g l h := by
  unfold vary
  rw [← Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive l m h), Finset.Ico_union_Ico_eq_Ico h1 h2]

theorem vary_congr {f g : ℤ → ℤ} {l h : ℤ} (e : ∀ p, l ≤ p → p ≤ h → f p = g p) : vary f l h = vary g l h :=
  Finset.sum_congr rfl fun p hp => by rw [Finset.mem_Ico] at hp; rw [e p hp.1 hp.2.le, e (p + 1) (by omega) (by omega)]

theorem vary_const {g : ℤ → ℤ} {l h c : ℤ} (e : ∀ p, l ≤ p → p ≤ h → g p = c) : vary g l h = 0 := by
  rw [vary_congr (g := fun _ => c) e]; simp [vary]

theorem vary_neg (g : ℤ → ℤ) (l h : ℤ) : vary (fun p => -g p) l h = vary g l h :=
  Finset.sum_congr rfl fun p _ => by beta_reduce; omega

/-- A jump up or down on the way costs its height. -/
theorem jump_le_vary {g : ℤ → ℤ} {l h : ℤ} (hl : l ≤ h) : (g h - g l).natAbs ≤ vary g l h := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, h = l + n := ⟨(h - l).toNat, by omega⟩
  clear hl
  induction n with
  | zero => simp
  | succ n ih =>
    have := vary_add (g := g) (l := l) (m := l + n) (h := l + (n + 1 : ℕ)) (by omega) (by omega)
    have e : vary g (l + n) (l + (n + 1 : ℕ)) = (g (l + n + 1) - g (l + n)).natAbs := by
      unfold vary
      rw [show Finset.Ico (l + n : ℤ) (l + (n + 1 : ℕ)) = {l + (n : ℤ)} by ext x; simp; omega, Finset.sum_singleton]
    push_cast at this e ⊢
    rw [← add_assoc] at this e ⊢
    omega

/-- One value on an interval: no jump at all. -/
theorem flat_of_vary {g : ℤ → ℤ} {l h : ℤ} (h0 : vary g l h = 0) {p : ℤ} (h1 : l ≤ p) (h2 : p ≤ h) : g p = g l := by
  have := jump_le_vary (g := g) h1
  have := vary_mono (g := g) (le_refl l) h2
  omega

/-- An interval has at most two ends: the variation of one interval on a line. -/
theorem vary_indicator {P : ℤ → Prop} [DecidablePred P] (e : ℤ) (he : e.natAbs ≤ 1) (hP : ∀ x y z, P x → P z → x ≤ y → y ≤ z → P y) (l h : ℤ) :
    vary (fun p => if P p then e else 0) l h ≤ 2 := by
  classical
  unfold vary
  calc _ ≤ ∑ p ∈ Finset.Ico l h, ((if (P (p + 1) ∧ ¬ P p) then 1 else 0) + if (P p ∧ ¬ P (p + 1)) then 1 else 0) :=
        Finset.sum_le_sum fun p _ => by by_cases a : P (p + 1) <;> by_cases c : P p <;> simp [a, c, he]
    _ = ((Finset.Ico l h).filter fun p => P (p + 1) ∧ ¬ P p).card + ((Finset.Ico l h).filter fun p => P p ∧ ¬ P (p + 1)).card := by
        rw [Finset.sum_add_distrib, Finset.card_filter, Finset.card_filter]
    _ ≤ 1 + 1 := by
        refine Nat.add_le_add ?_ ?_ <;> refine Finset.card_le_one.2 fun x hx y hy => ?_ <;> simp only [Finset.mem_filter] at hx hy <;> by_contra hne
        · rcases lt_or_gt_of_ne hne with c | c
          · exact hy.2.2 (hP _ _ _ hx.2.1 hy.2.1 (by omega) (by omega))
          · exact hx.2.2 (hP _ _ _ hy.2.1 hx.2.1 (by omega) (by omega))
        · rcases lt_or_gt_of_ne hne with c | c
          · exact hx.2.2 (hP _ _ _ hx.2.1 hy.2.1 (by omega) (by omega))
          · exact hy.2.2 (hP _ _ _ hy.2.1 hx.2.1 (by omega) (by omega))

theorem vary_add_le (f g : ℤ → ℤ) (l h : ℤ) : vary (fun p => f p + g p) l h ≤ vary f l h + vary g l h := by
  unfold vary
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun p _ => by beta_reduce; omega

/-- The variation of `D` on the lines of a list, together. -/
def lineSum (D : Mat) (L : List Line) : ℕ := (L.map fun s => vary (fun p => D p s.x) s.l s.r).sum

/-- **"The sum of internal variations on ordered line segments of a sum of `k` signed masks is at most `4 k`."** -/
theorem Masks.lines {S : Shape} {k : ℕ} {D : Mat} (h : Masks S k D) {L : List Line} (hL : Ordered (L.map Line.box)) (hin : ∀ s ∈ L, s.box.In S) :
    lineSum D L ≤ 4 * k := by
  classical
  induction h with
  | zero h =>
    refine le_of_eq (List.sum_eq_zero fun x hx => ?_)
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
    exact vary_const fun p h1 h2 => h p s.x ((hin s hs).2 p s.x ⟨⟨h1, h2⟩, le_rfl, le_rfl⟩)
  | @step k D D' _ h ih =>
    obtain ⟨A, hA, e, he1, he⟩ := h.cases
    have h2 := partial_two hA hL
    have key : lineSum D' L ≤ lineSum D L + 2 * (L.map Line.box).countP (fun b => decide (Part A b)) := by
      clear h2 ih hL
      induction L with
      | nil => simp [lineSum]
      | cons s L ih =>
        have ih := ih fun b hb => hin b (List.mem_cons_of_mem _ hb)
        have hb := (hin s List.mem_cons_self).2
        have hb' : ∀ p, s.l ≤ p → p ≤ s.r → S.Feas p s.x := fun p h1 h2 => hb p s.x ⟨⟨h1, h2⟩, le_rfl, le_rfl⟩
        have : vary (fun p => D' p s.x) s.l s.r ≤ vary (fun p => D p s.x) s.l s.r + if Part A s.box then 2 else 0 := by
          split_ifs with c
          · rw [vary_congr (g := fun p => D p s.x + if A p s.x then e else 0)]
            · refine (vary_add_le _ _ _ _).trans (Nat.add_le_add_left (vary_indicator (P := fun p => A p s.x) e (by omega) (fun x y z h1 h2 h3 h4 => ?_) _ _) _)
              exact hA x z s.x s.x y s.x h1 h2 h3 h4 le_rfl le_rfl
            · intro p h1 h2
              have := he p s.x (hb' p h1 h2)
              split_ifs with a
              · exact this.1 a
              · rw [this.2 a, add_zero]
          · rcases full_or_empty c with hf | hf
            · refine (vary_congr (g := fun p => D p s.x + e) fun p h1 h2 => (he p s.x (hb' p h1 h2)).1 (hf p s.x ⟨⟨h1, h2⟩, le_rfl, le_rfl⟩)).trans_le ?_
              refine (vary_add_le _ _ _ _).trans (Nat.add_le_add_left (le_of_eq (vary_const fun _ _ _ => rfl)) _)
            · exact (vary_congr fun p h1 h2 => (he p s.x (hb' p h1 h2)).2 (hf p s.x ⟨⟨h1, h2⟩, le_rfl, le_rfl⟩)).le
        simp only [lineSum, List.map_cons, List.sum_cons, List.countP_cons, decide_eq_true_eq] at ih ⊢
        split_ifs at this ⊢ <;> omega
    omega

end RangeLIS.Curve
