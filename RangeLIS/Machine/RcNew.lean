import RangeLIS.Machine.RcSpec

/-!
# `newC` is right

**The point about space**: a new five of cells is used only if no pair is dead. Then all pairs with cells can be reached (`Counted.all_near`), so at most `K` fives are in use.
-/

set_option autoImplicit false

namespace RangeLIS.Ram.Rc

open RangeLIS.Final (Word Heap)
open RangeLIS.Machine.Sim (Closed In)

variable {R : Size} {Q H : Post} {r r' : Reg → ℕ} {m : ℕ → ℕ} {M : Final.Machine} {b N K : ℕ} {X : ℕ → ℕ} {h : Heap} {J : ℕ × ℕ × ℕ} {O O' : Slot → Option Word} {g : Place}
  {i d u v : Slot} {U V w : Word}

/-- The registers that `freeC` uses. -/
def used : List Reg := [7, 9, 22, 23, 24, 25, 26, 27, 30, 31]

theorem used_ne : ∀ j ∉ used, j ≠ 22 ∧ j ≠ 23 := by decide

/-- After `freeC`: register `30` has the address of the free cells number `e`. -/
theorem wp_free (F : Fit R M b N) (o : Own M b N K X h J O r m g) (le : K + 1 ≤ N)
    (q : ∀ r' m' g' e, Counted M b h (roots X O) g' (r' 9) m' → r' 30 = b + 5 * e → e < g'.n → (∀ a ∈ g'.A, g'.ψ a ≠ e) → g'.ψ = g.ψ → r' 7 = b + 5 * g'.n → g'.n ≤ N →
      g'.n ≤ g'.A.card + 1 → (∀ j ∉ used, r' j = r j) → (∀ t < b, m' t = m t) → Q r' m') : wp R freeC Q H r m := by
  have l := small F
  have hc := F.cells
  have hr := F.room
  have k := o.mem
  have most := o.most
  have full := o.full
  refine wp_isC (l 0 (by norm_num)) (by decide) (fun z => ?_) fun z => ?_
  · -- no pair is dead
    have nil : g.dead = [] := by
      have ch := k.chain
      cases hd : g.dead with
      | nil => rfl
      | cons c t => rw [hd] at ch; have c1 := ch.1; have := k.pos; unfold adr at c1; omega
    obtain ⟨G, f1, f2, f3, f4⟩ := o.near
    have := Finset.card_le_card (k.all_near nil f1 fun x hx => by
      rcases roots_pos hx with q | ⟨i, q⟩
      · exact f4 x q
      · exact f3 i _ q x rfl)
    have h7 := o.free
    ev l [h7]
    refine ⟨by omega, q _ m { g with n := g.n + 1 } g.n k.fresh rfl (Nat.lt_succ_self _) (fun a ha => (k.slot a ha).ne) rfl (by simp only [set, Fin.isValue, Fin.reduceEq, ite_true]; omega) (by change g.n + 1 ≤ N; omega)
      (by change g.n + 1 ≤ g.A.card + 1; omega) (fun j hj => ?_) fun _ _ => rfl⟩
    simp only [used, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true, and_true] at hj
    simp only [set, hj, ite_false]
  · cases hd : g.dead with
    | nil => have ch := k.chain; rw [hd] at ch; exact absurd ch z
    | cons c t =>
      obtain ⟨u, v, h9, m0, m1, m2, m3, hcc, mem, k'⟩ := k.pop hd
      obtain ⟨_, inside⟩ := k.room F o.most o.few' 0
      have inside := inside c mem
      have cardc := Finset.card_erase_of_mem mem
      have slotc := k.slot c mem
      have n12 : O 12 = none := o.none' 12 rfl
      have n13 : O 13 = none := o.none' 13 rfl
      rw [h9] at m0 m1 m2 m3 k'
      ev l [h9]
      refine wp_get (p := adr b g.ψ c) rfl (by omega) hc fun r₁ p0 p1 p2 p3 P => ?_
      have q30 : r₁ 30 = adr b g.ψ c := P 30 (by decide)
      ev l [q30]
      refine ⟨by omega, by omega, ?_⟩
      let O₁ := put (put O 12 (some u)) 13 (some v)
      have ro : roots X O₁ = fun y => roots X O y + one u y + one v y := funext fun x => by
        have h1 := roots_put X (put O 12 (some u)) 13 (some v) x
        have h2 := roots_put X O 12 (some u) x
        rw [put_ne _ _ (by decide), n13] at h1
        rw [n12] at h2
        simp only [one'] at h1 h2
        change roots X (put (put O 12 (some u)) 13 (some v)) x = _
        omega
      rw [← ro] at k'
      refine wp_dropC (i := 12) (w := u) F k' o.most o.few (p0.trans m0) (p1.trans m1) (by decide) rfl fun r₂ m₂ l₂ k₂ e₂ t₂ => ?_
      refine wp_dropC (i := 13) (w := v) F k₂ o.most o.few ((e₂ 26 (by decide)).trans (p2.trans m2)) ((e₂ 27 (by decide)).trans (p3.trans m3)) (by decide) rfl fun r₃ m₃ l₃ k₃ e₃ t₃ => ?_
      have back : put (put O₁ 12 none) 13 none = O := funext fun i => by
        by_cases i13 : i = 13
        · subst i13; rw [put_eq, n13]
        · rw [put_ne _ _ i13]
          by_cases i12 : i = 12
          · subst i12; rw [put_eq, n12]
          · rw [put_ne _ _ i12]; change put (put O 12 (some u)) 13 (some v) i = O i; rw [put_ne _ _ i13, put_ne _ _ i12]
      rw [back] at k₃
      have away : ∀ j ∉ used, r₃ j = r j := fun j hj => by
        have t : j ∉ [(9 : Reg), 22, 23, 31] ∧ j ∉ [(22 : Reg), 23, 24, 25, 26, 27] ∧ j ≠ 9 ∧ j ≠ 22 ∧ j ≠ 23 ∧ j ≠ 30 := by revert j; decide
        rw [e₃ j t.1, e₂ j t.1]
        simp only [set, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, ite_false]
        rw [P j t.2.1]
        simp only [set, t.2.2.2.2.1, t.2.2.2.2.2, ite_false]
      refine q r₃ m₃ _ (g.ψ c) k₃ ?_ slotc (fun a ha e => ?_) rfl ?_ o.most ?_ away fun t ht => (t₃ t ht).trans (t₂ t ht)
      · rw [e₃ 30 (by decide), e₂ 30 (by decide)]; exact q30
      · obtain ⟨h1, h2⟩ := Finset.mem_erase.1 ha
        exact h1 (k.inj a h2 c mem e)
      · rw [e₃ 7 (by decide), e₂ 7 (by decide)]; exact (P 7 (by decide)).trans o.free
      · change g.n ≤ (g.A.erase c).card + 1
        omega

/-- **The new pair** `(U, V)` of the heap machine. Nothing below `b` is changed, and words that are kept there stay right. -/
theorem wp_new_full (F : Fit R M b N) (o : Own M b N K X h J O r m g) (le : K + 1 ≤ N) (hu : O u = some U) (hv : O v = some V) (uv : u ≠ v) (hd : ok d = true)
    (no : put (put O u none) v none d = none)
    (q : ∀ r' m' g', Own M b N (K + 1) X (Final.cons h U V).1 J (put (put (put O u none) v none) d (some (Final.cons h U V).2)) r' m' g' →
      (∀ t < b, m' t = m t) → (∀ x, 0 < X x → g'.ψ x = g.ψ x) → Q r' m') : wp R (newC d u v) Q H r m := by
  have l := small F
  have hc := F.cells
  have hr := F.room
  refine wp_free F o le fun r₁ m₁ g₁ e k p30 en ea eψ p7 most full P low => ?_
  have us : ∀ {j : Slot}, ok j = true → lo j ∉ used ∧ hi j ∉ used := by unfold used; decide
  have gu := o.good hu
  have gv := o.good hv
  obtain ⟨u0, u1⟩ := o.regs u U hu
  obtain ⟨v0, v1⟩ := o.regs v V hv
  rw [← P _ (us gu).1] at u0; rw [← P _ (us gu).2] at u1; rw [← P _ (us gv).1] at v0; rw [← P _ (us gv).2] at v1
  have a22 := ok_ne gu (k := 22) (by decide); have a23 := ok_ne gu (k := 23) (by decide)
  have b22 := ok_ne gv (k := 22) (by decide); have b23 := ok_ne gv (k := 23) (by decide)
  obtain ⟨p, hp⟩ : ∃ p, p = b + 5 * e := ⟨_, rfl⟩
  rw [← hp] at p30
  ev l [p30, a22.1, a22.2, a23.1, a23.2, b22.1, b22.2, b23.1, b23.2, u0, u1, v0, v1, Nat.add_assoc, Nat.reduceAdd]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, q _ _ (g₁.new h.size e) ?_ ?_ ?_⟩
  rotate_left
  · intro t ht
    rw [← low t ht]
    simp only [set]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  · intro x hx
    rw [← eψ]
    exact ite_eq_right (by rintro rfl; exact k.not_mem (k.roots _ (by unfold roots; omega)))
  have old : ∀ i w, put (put O u none) v none i = some w → O i = some w := fun i w hw => put_none (put_none hw)
  have mem : ∀ i w x, O i = some w → w = .ptr x → x ∈ g₁.A := fun i w x hw e => k.roots x (roots_ge (e ▸ hw))
  have k' := k.fill (u := U) (v := V) ea en (E₀ := roots X (put (put O u none) v none)) (E' := roots X (put (put (put O u none) v none) d (some (Final.cons h U V).2)))
    (fun y => by
      have h1 := roots_put X O u none y
      have h2 := roots_put X (put O u none) v none y
      rw [hu] at h1
      rw [put_ne _ _ uv.symm, hv] at h2
      simp only [one'] at h1 h2; omega)
    (fun y => by
      have h1 := roots_put X (put (put O u none) v none) d (some (Final.cons h U V).2) y
      rw [no] at h1
      rw [show (Final.cons h U V).2 = Word.ptr h.size from rfl] at h1 ⊢
      simp only [one'] at h1; omega)
  have ad : ∀ i w, O i = some w → payOf (adr b (g₁.new h.size e).ψ) w = payOf (adr b g.ψ) w := fun i w hw => payOf_congr fun x hx => by
    have := mem i w x hw hx
    unfold adr
    rw [← eψ, show (g₁.new h.size e).ψ x = g₁.ψ x from ite_eq_right (by rintro rfl; exact k.not_mem this)]
  have dd := lo_hi d d
  have spec : ∀ j ∉ used, j ≠ lo d → j ≠ hi d → set (set (set (set (set (set (set (set r₁ 22 p) 23 1) 22 (p + 1)) 22 (p + 2)) 22 (p + 3)) 22 (p + 4)) (hi d) p) (lo d) 2 j = r j := by
    intro j hj h1 h2
    have t := used_ne j hj
    simp only [set, h1, h2, t.1, t.2, ite_false]
    exact P j hj
  have s6 := ok_ne hd (k := 6) (by decide); have s7 := ok_ne hd (k := 7) (by decide); have s8 := ok_ne hd (k := 8) (by decide)
  have s9 := ok_ne hd (k := 9) (by decide); have s20 := ok_ne hd (k := 20) (by decide); have s21 := ok_ne hd (k := 21) (by decide)
  obtain ⟨G, f1, f2, f3, f4⟩ := o.near
  obtain ⟨c1, c2⟩ := f1.cons (f3 u U hu) (f3 v V hv)
  refine ⟨⟨?_, (spec 8 (by decide) s8.1.symm s8.2.symm).trans o.word, fun i w hw => ?_, most, ?_, ⟨insert h.size G, c1, (Finset.card_insert_le _ _).trans (by omega), fun i w hw => ?_,
    fun x hx => Finset.mem_insert_of_mem (f4 x hx)⟩, o.few, ⟨(spec 6 (by decide) s6.1.symm s6.2.symm).trans o.mode.1, (spec 20 (by decide) s20.1.symm s20.2.symm).trans o.mode.2.1,
    (spec 21 (by decide) s21.1.symm s21.2.symm).trans o.mode.2.2⟩, fun i hi' => ?_⟩, ?_⟩
  · simp only [set, s7.1.symm, s7.2.symm, Fin.isValue, Fin.reduceEq, ite_false]; exact p7
  · by_cases id : i = d
    · subst id
      rw [put_eq] at hw; cases hw
      refine ⟨by simp only [set, ite_true]; rfl, ?_⟩
      simp only [set, dd.1.symm, ite_true, ite_false]
      change p = adr b (g₁.new h.size e).ψ h.size
      rw [hp]; unfold adr
      rw [show (g₁.new h.size e).ψ h.size = e from ite_eq_left rfl]
    · rw [put_ne _ _ id] at hw
      have hw := old i w hw
      have t1 := (lo_hi i d).2 id
      rw [spec _ (us (o.good hw)).1 t1.1 (lo_hi i d).1, spec _ (us (o.good hw)).2 (lo_hi d i).1.symm t1.2, ad i w hw]
      exact o.regs i w hw
  · change g₁.n ≤ (insert h.size g₁.A).card
    rw [Finset.card_insert_of_notMem k.not_mem]; exact full
  · by_cases id : i = d
    · subst id; rw [put_eq] at hw; cases hw; exact c2
    · rw [put_ne _ _ id] at hw; exact (f3 i w (old i w hw)).mono (Finset.subset_insert _ _)
  · by_cases id : i = d
    · subst id; rw [hd] at hi'; cases hi'
    · rw [put_ne _ _ id]
      cases hw : put (put O u none) v none i with
      | none => rfl
      | some w => have := old i w hw; rw [o.none' i hi'] at this; cases this
  · have : ∀ w, payOf (adr b g₁.ψ) w = payOf (adr b g.ψ) w := fun w => by rw [eψ]
    rw [this, this, ← hp] at k'
    simp only [set, s9.1.symm, s9.2.symm, Fin.isValue, Fin.reduceEq, ite_false]
    exact k'

theorem wp_new (F : Fit R M b N) (o : Own M b N K X h J O r m g) (le : K + 1 ≤ N) (hu : O u = some U) (hv : O v = some V) (uv : u ≠ v) (hd : ok d = true)
    (no : put (put O u none) v none d = none)
    (q : ∀ r' m' g', Own M b N (K + 1) X (Final.cons h U V).1 J (put (put (put O u none) v none) d (some (Final.cons h U V).2)) r' m' g' → Q r' m') : wp R (newC d u v) Q H r m :=
  wp_new_full F o le hu hv uv hd no fun r' m' g' o _ _ => q r' m' g' o

end RangeLIS.Ram.Rc
