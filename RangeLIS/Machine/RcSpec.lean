import RangeLIS.Machine.RcOps

/-!
# What `readC`, `dropC`, `moveC`, `litC` do to the words that the registers own
-/

set_option autoImplicit false

namespace RangeLIS.Ram.Rc

open RangeLIS.Final (Word Heap)
open RangeLIS.Machine.Sim (Closed In)

variable {R : Size} {Q H : Post} {r r' : Reg → ℕ} {m : ℕ → ℕ} {M : Final.Machine} {b N K : ℕ} {X : ℕ → ℕ} {h : Heap} {J : ℕ × ℕ × ℕ} {O O' : Slot → Option Word} {g : Place}
  {i d e' : Slot} {u v w : Word} {n : ℕ} {z : ℤ}

theorem ok_iff {i : Slot} : ok i = true ↔ i.val ≠ 3 ∧ i.val ≠ 4 ∧ i.val ≠ 10 ∧ i.val ≠ 11 ∧ i.val ≠ 12 ∧ i.val ≠ 13 ∧ i.val ≠ 15 := by
  revert i; decide

/-- Registers of a good place are not special. -/
theorem ok_ne (hi' : ok i = true) {k : Reg} (hk : k ∈ [(6 : Reg), 7, 8, 9, 20, 21, 22, 23, 24, 25, 26, 27, 30, 31]) : lo i ≠ k ∧ hi i ≠ k := by
  revert i k; decide

theorem lo_hi (i d : Slot) : lo i ≠ hi d ∧ (i ≠ d → lo i ≠ lo d ∧ hi i ≠ hi d) := by revert i d; decide

theorem put_eq (O : Slot → Option Word) (d : Slot) (v : Option Word) : put O d v d = v := ite_eq_left rfl

theorem put_ne {i d : Slot} (O : Slot → Option Word) (v : Option Word) (e : i ≠ d) : put O d v i = O i := ite_eq_right e

theorem put_none {j : Slot} (hw : put O i none j = some w) : O j = some w := by
  by_cases ji : j = i
  · subst ji; rw [put_eq] at hw; cases hw
  · rwa [put_ne _ _ ji] at hw

theorem set_ne' {f : Reg → ℕ} {i j : Reg} {v : ℕ} (e : j ≠ i) : set f i v j = f j := by unfold set; rw [ite_eq_right e]

namespace Held

theorem good (o : Held M b N K X h J O r g) (e : O i = some w) : ok i = true := by
  by_contra c
  rw [o.none' i (by simpa using c)] at e
  cases e

/-- A number in `i`. -/
theorem num (o : Held M b N K X h J O r g) (e : O i = some (.num z)) : r (hi i) = z.natAbs := (o.regs i _ e).2

/-- The scratch registers do not matter. -/
theorem scratch (o : Held M b N K X h J O r g) (e : ∀ j ∉ [(9 : Reg), 22, 23, 24, 25, 26, 27, 30, 31], r' j = r j) : Held M b N K X h J O r' g := by
  have t : ∀ k ∈ [(9 : Reg), 22, 23, 24, 25, 26, 27, 30, 31], k ∈ [(6 : Reg), 7, 8, 9, 20, 21, 22, 23, 24, 25, 26, 27, 30, 31] := by decide
  refine ⟨(e 7 (by decide)).trans o.free, (e 8 (by decide)).trans o.word, fun i w hw => ?_, o.most, o.full, o.near, o.few,
    ⟨(e 6 (by decide)).trans o.mode.1, (e 20 (by decide)).trans o.mode.2.1, (e 21 (by decide)).trans o.mode.2.2⟩, o.none'⟩
  have gd := o.good hw
  rw [e _ fun k => (ok_ne gd (t _ k)).1 rfl, e _ fun k => (ok_ne gd (t _ k)).2 rfl]
  exact o.regs i w hw

/-- Fewer places. -/
theorem less (o : Held M b N K X h J O r g) (e : ∀ i w, O' i = some w → O i = some w) : Held M b N K X h J O' r g := by
  obtain ⟨F, f1, f2, f3, f4⟩ := o.near
  refine ⟨o.free, o.word, fun i w hw => o.regs i w (e i w hw), o.most, o.full, ⟨F, f1, f2, fun i w hw => f3 i w (e i w hw), f4⟩, o.few, o.mode, fun i hi' => ?_⟩
  cases k : O' i with
  | none => rfl
  | some w => have := e i w k; rw [o.none' i hi'] at this; cases this

theorem drop (o : Held M b N K X h J O r g) (i : Slot) : Held M b N K X h J (put O i none) r g := o.less fun _ _ hw => put_none hw

/-- One more word. -/
theorem gain (o : Held M b N K X h J O r g) (hd : ok d = true) (h0 : r' (lo d) = tag w) (h1 : r' (hi d) = payOf (adr b g.ψ) w)
    (near : ∃ F, Closed F h ∧ F.card ≤ K ∧ (∀ i w, O i = some w → In F w) ∧ (∀ x, 0 < X x → x ∈ F) ∧ In F w) (e : ∀ j ∉ [lo d, hi d, 22, 23, 31], r' j = r j) :
    Held M b N K X h J (put O d (some w)) r' g := by
  obtain ⟨G, f1, f2, f3, f4, f5⟩ := near
  have t : ∀ k ∈ [(6 : Reg), 7, 8, 9, 20, 21], k ∈ [(6 : Reg), 7, 8, 9, 20, 21, 22, 23, 24, 25, 26, 27, 30, 31] ∧ k ∉ [(22 : Reg), 23, 31] := by decide
  have sp : ∀ k ∈ [(6 : Reg), 7, 8, 9, 20, 21], r' k = r k := fun k hk => e k (by
    have := ok_ne hd (t k hk).1
    have t2 := (t k hk).2
    rw [List.mem_cons, List.mem_cons, not_or, not_or]
    exact ⟨this.1.symm, this.2.symm, t2⟩)
  refine ⟨(sp 7 (by decide)).trans o.free, (sp 8 (by decide)).trans o.word, fun j w' hw => ?_, o.most, o.full, ⟨G, f1, f2, fun j w' hw => ?_, f4⟩, o.few,
    ⟨(sp 6 (by decide)).trans o.mode.1, (sp 20 (by decide)).trans o.mode.2.1, (sp 21 (by decide)).trans o.mode.2.2⟩, fun j hj => ?_⟩
  · by_cases ji : j = d
    · subst ji; rw [put_eq] at hw; cases hw; exact ⟨h0, h1⟩
    · rw [put_ne _ _ ji] at hw
      obtain ⟨a1, a2⟩ := (lo_hi j d).2 ji
      have a3 := (lo_hi j d).1
      have a4 := (lo_hi d j).1.symm
      have gd := o.good hw
      have t1 := ok_ne gd (k := 22) (by decide)
      have t2 := ok_ne gd (k := 23) (by decide)
      have t3 := ok_ne gd (k := 31) (by decide)
      rw [e (lo j) (by simp [a1, a3, t1.1, t2.1, t3.1]), e (hi j) (by simp [a2, a4, t1.2, t2.2, t3.2])]
      exact o.regs j w' hw
  · by_cases ji : j = d
    · subst ji; rw [put_eq] at hw; cases hw; exact f5
    · rw [put_ne _ _ ji] at hw; exact f3 j w' hw
  · rw [put_ne _ _ (by rintro rfl; rw [hd] at hj; cases hj)]; exact o.none' j hj

end Held

namespace Own

theorem few' (o : Own M b N K X h J O r m g) : ∀ x, roots X O x ≤ b + 16 := fun x => (roots_le X O x).trans (by have := o.few x; omega)

theorem scratch (o : Own M b N K X h J O r m g) (e : ∀ j ∉ [(22 : Reg), 23, 24, 25, 26, 27, 30, 31], r' j = r j) : Own M b N K X h J O r' m g :=
  ⟨o.toHeld.scratch fun j hj => e j fun k => hj (List.mem_cons_of_mem _ k), by rw [e 9 (by decide)]; exact o.mem⟩

/-- Numbers can be forgotten. -/
theorem weak (o : Own M b N K X h J O r m g) (e : ∀ i, O' i = O i ∨ O' i = none ∧ ∃ z, O i = some (.num z)) : Own M b N K X h J O' r m g := by
  have ro : roots X O' = roots X O := funext fun x => by
    unfold roots
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rcases e i with q | ⟨q, z, q'⟩
    · rw [q]
    · rw [q, q']; simp only [one', one_num]
  refine ⟨o.toHeld.less fun i w hw => ?_, by rw [ro]; exact o.mem⟩
  rcases e i with q | ⟨q, _⟩
  · exact q ▸ hw
  · rw [q] at hw; cases hw

/-- Another bound for the pairs that can be reached. -/
theorem bound {K' : ℕ} (o : Own M b N K X h J O r m g) (e : ∃ F, Closed F h ∧ F.card ≤ K' ∧ (∀ i w, O i = some w → In F w) ∧ ∀ x, 0 < X x → x ∈ F) :
    Own M b N K' X h J O r m g := ⟨⟨o.free, o.word, o.regs, o.most, o.full, e, o.few, o.mode, o.none'⟩, o.mem⟩

end Own

/-! ### The two cases of a test -/

theorem wp_yes {a : Reg} {c c' : Cmd} (F : Fit R M b N) (o : Own M b N K X h J O r m g) (e : r a = n) (hn : n < 16) (ha : a ≠ 23)
    (q : ∀ r', Own M b N K X h J O r' m g → (∀ j ≠ 23, r' j = r j) → wp R c Q H r' m) : wp R (isC a n c c') Q H r m :=
  wp_isC (small F n hn) ha (fun _ => q _ (o.scratch fun j hj => set_ne' (by rintro rfl; simp at hj)) fun j hj => set_ne' hj) fun k => absurd e k

theorem wp_no {a : Reg} {c c' : Cmd} (F : Fit R M b N) (o : Own M b N K X h J O r m g) (e : r a ≠ n) (hn : n < 16) (ha : a ≠ 23)
    (q : ∀ r', Own M b N K X h J O r' m g → (∀ j ≠ 23, r' j = r j) → wp R c' Q H r' m) : wp R (isC a n c c') Q H r m :=
  wp_isC (small F n hn) ha (fun k => absurd k e) fun _ => q _ (o.scratch fun j hj => set_ne' (by rintro rfl; simp at hj)) fun j hj => set_ne' hj

/-! ### Words -/

theorem wp_drop (F : Fit R M b N) (o : Own M b N K X h J O r m g) (own : O i = some w) (q : ∀ r' m' g', Own M b N K X h J (put O i none) r' m' g' → Q r' m') :
    wp R (dropC i) Q H r m := by
  have gi := ok_iff.1 (o.good own)
  obtain ⟨h0, h1⟩ := o.regs i w own
  refine wp_dropC F o.mem o.most o.few h0 h1 ⟨by rintro rfl; simp at gi, by rintro rfl; simp at gi, by rintro rfl; simp at gi⟩ own fun r' m' l k e _ =>
    q r' m' { g with dead := l } ⟨?_, k⟩
  have t : ∀ k ∈ [(9 : Reg), 22, 23, 31], k ∈ [(9 : Reg), 22, 23, 24, 25, 26, 27, 30, 31] := by decide
  have o' := (o.toHeld.drop i).scratch (r' := r') fun j hj => e j fun k => hj (t j k)
  exact ⟨o'.free, o'.word, o'.regs, o'.most, o'.full, o'.near, o'.few, o'.mode, o'.none'⟩

theorem wp_lit (F : Fit R M b N) (o : Own M b N K X h J O r m g) (hd : ok d = true) (no : O d = none)
    (q : ∀ r', Own M b N K X h J (put O d (some (.num z))) r' m g → Q r' m) (hn : n < 16 := by norm_num) (hz : z = n := by norm_num) : wp R (litC d n) Q H r m := by
  subst hz
  have ro : roots X (put O d (some (.num n))) = roots X O := funext fun x => by
    have := roots_put X O d (some (.num n)) x
    rw [no] at this; simp only [one', one_num] at this; omega
  have a := (lo_hi d d).1
  refine ⟨small F 0 (by norm_num), small F n hn, q _ ⟨o.gain (w := .num n) hd ?_ ?_ ?_ fun j hj => ?_, ?_⟩⟩
  · simp only [set, a, ite_true, ite_false]
    rw [tag_num, ite_eq_right (by omega)]
  · simp only [set, ite_true, payOf, Int.natAbs_natCast]
  · obtain ⟨G, f1, f2, f3, f4⟩ := o.near
    exact ⟨G, f1, f2, f3, f4, In.num _⟩
  · simp only [List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true, and_true] at hj
    simp only [set, hj, ite_false]
  · have := ok_ne hd (k := 9) (by decide)
    rw [ro, show set (set r (lo d) 0) (hi d) n 9 = r 9 by simp only [set, this.1.symm, this.2.symm, ite_false]]
    exact o.mem

theorem wp_move (o : Own M b N K X h J O r m g) (own : O i = some w) (hd : ok d = true) (no : O d = none)
    (q : ∀ r', Own M b N K X h J (put (put O i none) d (some w)) r' m g → Q r' m) : wp R (moveC d i) Q H r m := by
  have ne : d ≠ i := by rintro rfl; rw [no] at own; cases own
  have a := (lo_hi d d).1
  have c := (lo_hi d i).1.symm
  obtain ⟨h0, h1⟩ := o.regs i w own
  have ro : roots X (put (put O i none) d (some w)) = roots X O := funext fun x => by
    have h1 := roots_put X (put O i none) d (some w) x
    have h2 := roots_put X O i none x
    rw [put_ne _ _ ne, no] at h1
    rw [own] at h2
    simp only [one'] at h1 h2; omega
  refine q _ ⟨(o.drop i).gain hd ?_ ?_ ?_ fun j hj => ?_, ?_⟩
  · simp only [set, a, ite_true, ite_false]; exact h0
  · simp only [set, c, ite_true, ite_false]; exact h1
  · obtain ⟨G, f1, f2, f3, f4⟩ := o.near
    exact ⟨G, f1, f2, fun j w' hw => f3 j w' (put_none hw), f4, f3 i w own⟩
  · simp only [List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true, and_true] at hj
    simp only [set, hj, ite_false]
  · have := ok_ne hd (k := 9) (by decide)
    rw [ro, show set (set r (lo d) (r (lo i))) (hi d) (set r (lo d) (r (lo i)) (hi i)) 9 = r 9 by simp only [set, this.1.symm, this.2.symm, ite_false]]
    exact o.mem

/-- A copy of the word in `i` is in `d`, and one reference more. -/
theorem wp_keep (F : Fit R M b N) (o : Held M b N K X h J O r g) (k : Counted M b h (roots X O) g (r 9) m) (hd : ok d = true) (no : O d = none) (h0 : r (lo d) = tag w)
    (h1 : r (hi d) = payOf (adr b g.ψ) w) (live : ∀ x, w = .ptr x → 0 < refs h g.A (roots X O) x) (near : ∀ F, Closed F h → (∀ i w, O i = some w → In F w) → In F w)
    (q : ∀ r' m', Own M b N K X h J (put O d (some w)) r' m' g → (∀ j ∉ [(22 : Reg), 23, 31], r' j = r j) → Q r' m') : wp R (keepC d) Q H r m := by
  have gi := ok_iff.1 hd
  refine wp_keepC F k o.most o.few h0 h1 ⟨by rintro rfl; simp at gi, by rintro rfl; simp at gi⟩ live no fun r' m' k' e => q r' m' ⟨o.gain hd ?_ ?_ ?_ fun j hj => ?_, ?_⟩ e
  · rw [e _ (by have h1 := ok_ne hd (k := 22) (by decide); have h2 := ok_ne hd (k := 23) (by decide); have h3 := ok_ne hd (k := 31) (by decide); simp [h1.1, h2.1, h3.1])]; exact h0
  · rw [e _ (by have h1 := ok_ne hd (k := 22) (by decide); have h2 := ok_ne hd (k := 23) (by decide); have h3 := ok_ne hd (k := 31) (by decide); simp [h1.2, h2.2, h3.2])]; exact h1
  · obtain ⟨G, f1, f2, f3, f4⟩ := o.near
    exact ⟨G, f1, f2, f3, f4, near G f1 f3⟩
  · exact e j fun k => hj (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ k))
  · rw [e 9 (by decide)]; exact k'

/-- Both words of the pair in `i`. -/
theorem wp_read (F : Fit R M b N) (o : Own M b N K X h J O r m g) (own : O i = some w) (e : h.at w = some (u, v)) (hd : ok d = true) (he : ok e' = true) (no : O d = none)
    (no' : O e' = none) (de : d ≠ e') (q : ∀ r' m', Own M b N K X h J (put (put O d (some u)) e' (some v)) r' m' g → Q r' m') : wp R (readC i d e') Q H r m := by
  cases w with
  | num z => cases e
  | ptr x =>
    have gi := o.good own
    have pos : 0 < refs h g.A (roots X O) x := by have := roots_ge (X := X) own; unfold refs; omega
    have mem := o.mem.refs_pos pos
    obtain ⟨_, inside⟩ := o.mem.room F o.most o.few' x
    have inside := inside x mem
    obtain ⟨u', v', e1, m0, m1, m2, m3⟩ := o.mem.pairs x mem
    cases e1.symm.trans (show h[x]? = some (u, v) from e)
    have kid : ∀ y, 0 < one u y + one v y → 0 < refs h g.A (roots X O) y := fun y hy => by
      have : Rc.kids h x y = one u y + one v y := by unfold Rc.kids; rw [e1]
      have := Finset.single_le_sum (f := fun a => Rc.kids h a y) (fun _ _ => Nat.zero_le _) mem
      unfold refs; omega
    have ha : r (hi i) = adr b g.ψ x := (o.regs i _ own).2
    have a1 := lo_hi d d; have a2 := lo_hi d e'; have a3 := lo_hi e' d; have a4 := lo_hi e' e'
    have a5 := a2.2 de
    have b1 := ok_ne hd (k := 22) (by decide); have b2 := ok_ne hd (k := 23) (by decide)
    have b3 := ok_ne he (k := 22) (by decide); have b4 := ok_ne he (k := 23) (by decide)
    have c1 := ok_ne he (k := 31) (by decide)
    refine wp_get (p := adr b g.ψ x) ha (by omega) F.cells (fun r₁ p0 p1 p2 p3 P => ?_) (ok_ne gi (by decide)).2 (by
      simp [a1.1, a2.1, a3.1.symm, a4.1, a5.1, a5.2, b1.1.symm, b1.2.symm, b2.1.symm, b2.2.symm, b3.1.symm, b3.2.symm, b4.1.symm, b4.2.symm])
    have t : ∀ {k : Reg}, k ∈ [(6 : Reg), 7, 8, 9, 20, 21] → r₁ k = r k := fun {k} hk => P k (by
      have t1 : k ∈ [(6 : Reg), 7, 8, 9, 20, 21, 22, 23, 24, 25, 26, 27, 30, 31] ∧ k ≠ 22 ∧ k ≠ 23 := by revert k; decide
      have q1 := ok_ne hd t1.1; have q2 := ok_ne he t1.1
      simp [t1.2.1, t1.2.2, q1.1.symm, q1.2.symm, q2.1.symm, q2.2.symm])
    have o₁ : Held M b N K X h J O r₁ g := by
      refine ⟨(t (by decide)).trans o.free, (t (by decide)).trans o.word, fun j w hw => ?_, o.most, o.full, o.near, o.few,
        ⟨(t (by decide)).trans o.mode.1, (t (by decide)).trans o.mode.2.1, (t (by decide)).trans o.mode.2.2⟩, o.none'⟩
      have jd : j ≠ d := by rintro rfl; rw [no] at hw; cases hw
      have je : j ≠ e' := by rintro rfl; rw [no'] at hw; cases hw
      have gj := o.good hw
      have q1 := ok_ne gj (k := 22) (by decide); have q2 := ok_ne gj (k := 23) (by decide)
      have s1 := lo_hi j d; have s2 := lo_hi j e'; have s3 := lo_hi d j; have s4 := lo_hi e' j
      rw [P (lo j) (by simp [q1.1, q2.1, s1.1, s2.1, (s1.2 jd).1, (s2.2 je).1]), P (hi j) (by simp [q1.2, q2.2, s3.1.symm, s4.1.symm, (s1.2 jd).2, (s2.2 je).2])]
      exact o.regs j w hw
    have near : ∀ F, Closed F h → (∀ i w, O i = some w → In F w) → In F u ∧ In F v := fun F f1 f3 => f1.parts (f3 i _ own) e
    refine wp_keep F o₁ (by rw [t (by decide)]; exact o.mem) hd no (p0.trans m0) (p1.trans m1) (fun y hy => kid y (by have := one_pos.2 hy; omega)) (fun F f1 f3 => (near F f1 f3).1)
      fun r₂ m₂ o₂ e2 => ?_
    refine wp_keep F o₂.toHeld o₂.mem he (by rw [put_ne _ _ de.symm]; exact no') ?_ ?_ (fun y hy => ?_) (fun F f1 f3 => ?_) fun r₃ m₃ o₃ _ => q r₃ m₃ o₃
    · rw [e2 _ (by simp [b3.1, b4.1, c1.1])]; exact p2.trans m2
    · rw [e2 _ (by simp [b3.2, b4.2, c1.2])]; exact p3.trans m3
    · have h1 := kid y (by have := one_pos.2 hy; omega)
      have h2 := roots_put X O d (some u) y
      rw [no] at h2
      simp only [one'] at h2
      unfold refs at h1 ⊢; omega
    · refine (near F f1 fun j w hw => f3 j w ?_).2
      rw [put_ne _ _ (by rintro rfl; rw [no] at hw; cases hw)]; exact hw

end RangeLIS.Ram.Rc
