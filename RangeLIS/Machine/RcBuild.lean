import RangeLIS.Machine.RcTurn

/-!
# Words that wait in memory

While the input is read, words of the heap machine are also kept in the cells between the tape and the pairs: the word number `k` in `a + 2 k`, `a + 2 k + 1`, for `k < E`. `Built` says what
registers and memory hold: `Y k` is the word that is kept at `k`, with its reference; `Z k` are two numbers at `k` that are not a word of the heap machine.
-/

set_option autoImplicit false

namespace RangeLIS.Ram.Rc

open RangeLIS.Final (Word Heap Op Tree)
open RangeLIS.Machine.Sim

/-- The references from the words that are kept in memory. -/
def held (E : ℕ) (Y : ℕ → Option Word) (x : ℕ) : ℕ := ∑ k ∈ Finset.range E, one' (Y k) x

def putY {α : Type} (Y : ℕ → Option α) (k : ℕ) (v : Option α) : ℕ → Option α := fun i => if i = k then v else Y i

structure Built (M : Final.Machine) (a E N K : ℕ) (h : Heap) (J : ℕ × ℕ × ℕ) (O : Slot → Option Word) (Y : ℕ → Option Word) (Z : ℕ → Option (ℕ × ℕ)) (r : Reg → ℕ) (m : ℕ → ℕ) (g : Place) :
    Prop where
  own : Own M (a + 2 * E + 1) N K (held E Y) h J O r m g
  low : M.tape.length ≤ a
  kept : ∀ k w, Y k = some w → k < E ∧ m (a + 2 * k) = tag w ∧ m (a + 2 * k + 1) = payOf (adr (a + 2 * E + 1) g.ψ) w
  raw : ∀ k p, Z k = some p → k < E ∧ m (a + 2 * k) = p.1 ∧ m (a + 2 * k + 1) = p.2

/-- The word in `i` goes to the cells from register `22` on. -/
def storeC (i : Slot) : Cmd := .op (.store 22 (lo i)) ;; .op (.const 23 1) ;; .op (.add 22 22 23) ;; .op (.store 22 (hi i))

/-- And comes back. -/
def loadC (i : Slot) : Cmd := .op (.load (lo i) 22) ;; .op (.const 23 1) ;; .op (.add 22 22 23) ;; .op (.load (hi i) 22)

variable {R : Size} {Q H : Post} {r r' : Reg → ℕ} {m m' : ℕ → ℕ} {M : Final.Machine} {a b E N K : ℕ} {X X' : ℕ → ℕ} {h : Heap} {J : ℕ × ℕ × ℕ} {O O' : Slot → Option Word}
  {Y Y' : ℕ → Option Word} {Z : ℕ → Option (ℕ × ℕ)} {g : Place} {i d u v : Slot} {w U V : Word} {k n : ℕ} {z : ℤ}

theorem held_put (hk : k < E) (v : Option Word) (x : ℕ) : held E (putY Y k v) x + one' (Y k) x = held E Y x + one' v x := by
  unfold held
  have mem := Finset.mem_range.2 hk
  rw [← Finset.add_sum_erase _ _ mem, ← Finset.add_sum_erase _ (fun i => one' (Y i) x) mem]
  have : ∑ i ∈ (Finset.range E).erase k, one' (putY Y k v i) x = ∑ i ∈ (Finset.range E).erase k, one' (Y i) x :=
    Finset.sum_congr rfl fun i hi => by unfold putY; rw [ite_eq_right (Finset.ne_of_mem_erase hi)]
  rw [this]
  simp only [putY, ite_true]
  omega

theorem held_le (x : ℕ) : held E Y x ≤ E := by
  unfold held
  have : ∑ k ∈ Finset.range E, one' (Y k) x ≤ ∑ _k ∈ Finset.range E, 1 := Finset.sum_le_sum fun k _ => by
    unfold one'
    split
    · exact one_le _ _
    · omega
  simpa using this

theorem held_pos {x : ℕ} (h : 0 < held E Y x) : ∃ k, Y k = some (.ptr x) := by
  obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show ∑ k ∈ Finset.range E, one' (Y k) x ≠ 0 by unfold held at h; omega)
  refine ⟨k, ?_⟩
  unfold one' at hk
  split at hk
  · rename_i w e; rw [e, one_pos.1 (Nat.pos_of_ne_zero hk)]
  · omega

theorem held_ge {x : ℕ} (hk : k < E) (h : Y k = some (.ptr x)) : 0 < held E Y x := by
  have := held_put (Y := Y) hk none x
  rw [h] at this
  simp only [one', one, ite_true] at this
  omega

/-- Cells that are neither tape nor pairs may change. -/
theorem Counted.below {E : ℕ → ℕ} {f : ℕ} (c : Counted M b h E g f m) (t : ∀ i < M.tape.length, m' i = m i) (s : ∀ i, b ≤ i → m' i = m i) : Counted M b h E g f m' := by
  have e : ∀ a j, m' (adr b g.ψ a + j) = m (adr b g.ψ a + j) := fun a j => s _ (by unfold adr; omega)
  refine ⟨c.low, c.pos, fun i z hz => (t i (List.getElem?_eq_some_iff.1 hz).1).trans (c.tape i z hz), c.inj, c.slot, fun a ha => ?_, c.kids, c.roots, fun a ha hl => (e a 4).trans (c.count a ha hl),
    c.dead, c.nodup, c.chain.congr fun a _ => ⟨rfl, e a 4⟩⟩
  obtain ⟨u, v, h0, h1, h2, h3, h4⟩ := c.pairs a ha
  exact ⟨u, v, h0, (e a 0).trans h1, (e a 1).trans h2, (e a 2).trans h3, (e a 3).trans h4⟩

/-- References go over from registers to memory, or back. -/
theorem Held.shift (o : Held M b N K X h J O r g) (few : ∀ x, X' x ≤ b) (hX : ∀ F, (∀ i w, O i = some w → In F w) → (∀ x, 0 < X x → x ∈ F) → ∀ x, 0 < X' x → x ∈ F) :
    Held M b N K X' h J O r g := by
  obtain ⟨F, f1, f2, f3, f4⟩ := o.near
  exact ⟨o.free, o.word, o.regs, o.most, o.full, ⟨F, f1, f2, f3, hX F f3 f4⟩, few, o.mode, o.none'⟩

theorem wp_store (F : Fit R M (a + 2 * E + 1) N) (o : Built M a E N K h J O Y Z r m g) (h22 : r 22 = a + 2 * k) (hk : k < E) (own : O i = some w) (no : Y k = none)
    (q : ∀ r' m', Built M a E N K h J (put O i none) (putY Y k (some w)) (putY Z k none) r' m' g → (∀ j, j ≠ 22 → j ≠ 23 → r' j = r j) → Q r' m') : wp R (storeC i) Q H r m := by
  have l := small F
  have hc := F.cells
  have hr := F.room
  have gi := o.own.good own
  have a22 := ok_ne gi (k := 22) (by decide); have a23 := ok_ne gi (k := 23) (by decide)
  obtain ⟨r0, r1⟩ := o.own.regs i w own
  ev l [storeC, h22, a22.1, a22.2, a23.1, a23.2]
  refine ⟨by omega, by omega, by omega, q _ _ ⟨?_, o.low, fun k' w' hw => ?_, fun k' p hp => ?_⟩ fun j h1 h2 => by simp only [set, h1, h2, ite_false]⟩
  · have same : roots (held E (putY Y k (some w))) (put O i none) = roots (held E Y) O := funext fun x => by
      have h1 := roots_put (held E Y) O i none x
      have h2 := held_put (Y := Y) hk (some w) x
      rw [own] at h1; rw [no] at h2
      simp only [one'] at h1 h2
      unfold roots at h1 ⊢; omega
    refine Own.scratch (r := r) ⟨(o.own.shift (fun x => (held_le x).trans (by omega)) fun F f3 f4 x hx => ?_).drop i, ?_⟩ fun j hj => ?_
    · obtain ⟨k', e⟩ := held_pos hx
      unfold putY at e
      split_ifs at e with c
      · exact f3 i w own x (Option.some.inj e)
      · exact f4 x (held_ge (o.kept k' _ e).1 e)
    · rw [same]
      have := o.low
      refine o.own.mem.below (fun t ht => ?_) fun t ht => ?_ <;> simp only [set] <;> rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    · simp only [List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true, and_true] at hj
      simp only [set, hj, ite_false]
  · unfold putY at hw
    split_ifs at hw with c
    · cases hw
      subst c
      refine ⟨hk, ?_, ?_⟩
      · simp [set]; exact r0
      · simp [set]; exact r1
    · obtain ⟨t0, t1, t2⟩ := o.kept k' w' hw
      refine ⟨t0, ?_, ?_⟩ <;> simp only [set] <;> rw [ite_eq_right (by omega), ite_eq_right (by omega)] <;> assumption
  · unfold putY at hp
    split_ifs at hp with c
    obtain ⟨t0, t1, t2⟩ := o.raw k' p hp
    refine ⟨t0, ?_, ?_⟩ <;> simp only [set] <;> rw [ite_eq_right (by omega), ite_eq_right (by omega)] <;> assumption

theorem wp_load (F : Fit R M (a + 2 * E + 1) N) (o : Built M a E N K h J O Y Z r m g) (h22 : r 22 = a + 2 * k) (hd : ok d = true) (no : O d = none) (own : Y k = some w)
    (q : ∀ r', Built M a E N K h J (put O d (some w)) (putY Y k none) Z r' m g → Q r' m) : wp R (loadC d) Q H r m := by
  have l := small F
  have hc := F.cells
  have hr := F.room
  obtain ⟨hk, m0, m1⟩ := o.kept k w own
  have a22 := ok_ne hd (k := 22) (by decide); have a23 := ok_ne hd (k := 23) (by decide); have a9 := ok_ne hd (k := 9) (by decide)
  have dd := (lo_hi d d).1
  ev l [loadC, h22, a22.1, a22.2, a23.1, a23.2, a22.1.symm, a23.1.symm]
  refine ⟨by omega, by omega, by omega, q _ ⟨⟨(o.own.shift (fun x => (held_le x).trans (by omega)) fun F f3 f4 x hx => ?_).gain hd ?_ ?_ ?_ fun j hj => ?_, ?_⟩, o.low, fun k' w' hw => ?_, o.raw⟩⟩
  · obtain ⟨k', e⟩ := held_pos hx
    unfold putY at e
    split_ifs at e with c
    exact f4 x (held_ge (o.kept k' _ e).1 e)
  · simp only [set, dd, a22.1, a23.1, ite_true, ite_false]; exact m0
  · simp only [set, ite_true]; exact m1
  · obtain ⟨G, f1, f2, f3, f4⟩ := o.own.near
    refine ⟨G, f1, f2, f3, fun x hx => ?_, fun x hx => f4 x (held_ge hk (hx ▸ own))⟩
    have := held_put (Y := Y) hk none x
    simp only [one'] at this
    exact f4 x (by omega)
  · simp only [List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true, and_true] at hj
    simp only [set, hj, ite_false]
  · have same : roots (held E (putY Y k none)) (put O d (some w)) = roots (held E Y) O := funext fun x => by
      have h1 := roots_put (held E Y) O d (some w) x
      have h2 := held_put (Y := Y) hk none x
      rw [no] at h1; rw [own] at h2
      simp only [one'] at h1 h2
      unfold roots at h1 ⊢; omega
    rw [same]
    simp only [set, a9.1.symm, a9.2.symm, Fin.isValue, Fin.reduceEq, ite_false]
    exact o.own.mem
  · unfold putY at hw
    split_ifs at hw with c
    exact o.kept k' w' hw

/-- A new pair, while words wait in memory. -/
theorem Built.new (F : Fit R M (a + 2 * E + 1) N) (o : Built M a E N K h J O Y Z r m g) (le : K + 1 ≤ N) (hu : O u = some U) (hv : O v = some V) (uv : u ≠ v) (hd : ok d = true)
    (no : put (put O u none) v none d = none)
    (q : ∀ r' m' g', Built M a E N (K + 1) (Final.cons h U V).1 J (put (put (put O u none) v none) d (some (Final.cons h U V).2)) Y Z r' m' g' → Q r' m') : wp R (newC d u v) Q H r m :=
  wp_new_full F o.own le hu hv uv hd no fun r' m' g' o' low same => q r' m' g' ⟨o', o.low, fun k w hw => by
      obtain ⟨t0, t1, t2⟩ := o.kept k w hw
      refine ⟨t0, (low _ (by omega)).trans t1, (low _ (by omega)).trans (t2.trans (payOf_congr fun x hx => ?_).symm)⟩
      unfold adr
      rw [same x (held_ge t0 (hx ▸ hw))],
    fun k p hp => by
      obtain ⟨t0, t1, t2⟩ := o.raw k p hp
      exact ⟨t0, (low _ (by omega)).trans t1, (low _ (by omega)).trans t2⟩⟩

/-- What changes registers only. -/
theorem Built.regs {K' : ℕ} {J' : ℕ × ℕ × ℕ} {g' : Place} (o : Built M a E N K h J O Y Z r m g) (o' : Own M (a + 2 * E + 1) N K' (held E Y) h J' O' r' m g') (e : g'.ψ = g.ψ) :
    Built M a E N K' h J' O' Y Z r' m g' := ⟨o', o.low, fun k w hw => by rw [e]; exact o.kept k w hw, o.raw⟩

/-! ### Small changes -/

variable {K' : ℕ} {Z' : ℕ → Option (ℕ × ℕ)}

theorem Built.scratch (o : Built M a E N K h J O Y Z r m g) (e : ∀ j ∉ [(22 : Reg), 23, 24, 25, 26, 27, 30, 31], r' j = r j) : Built M a E N K h J O Y Z r' m g :=
  o.regs (o.own.scratch e) rfl

theorem Built.mono (o : Built M a E N K h J O Y Z r m g) (le : K ≤ K') : Built M a E N K' h J O Y Z r m g :=
  o.regs (o.own.bound (let ⟨F, f1, f2, f3, f4⟩ := o.own.near; ⟨F, f1, f2.trans le, f3, f4⟩)) rfl

/-- Numbers and raw cells can be forgotten. -/
theorem Built.weak (o : Built M a E N K h J O Y Z r m g) (e : ∀ i, O' i = O i ∨ O' i = none ∧ ∃ z, O i = some (.num z)) (e' : ∀ k p, Z' k = some p → Z k = some p) :
    Built M a E N K h J O' Y Z' r m g := ⟨o.own.weak e, o.low, o.kept, fun k p hp => o.raw k p (e' k p hp)⟩

theorem Built.number (o : Built M a E N K h J O Y Z r m g) {i : Slot} {z : ℤ} (hd : ok i = true) (no : O i = none) (h0 : r' (lo i) = tag (.num z)) (h1 : r' (hi i) = z.natAbs)
    (e : ∀ j ∉ [lo i, hi i, 22, 23, 31], r' j = r j) : Built M a E N K h J (put O i (some (.num z))) Y Z r' m g := o.regs (o.own.number hd no h0 h1 e) rfl

theorem put_put (O : Slot → Option Word) (i : Slot) (v v' : Option Word) : put (put O i v) i v' = put O i v' := funext fun j => by unfold put; split_ifs <;> rfl

theorem put_self {O : Slot → Option Word} {i : Slot} {v : Option Word} (e : O i = v) : put O i v = O := funext fun j => by unfold put; split_ifs with c <;> simp_all

theorem putY_putY {α : Type} (Y : ℕ → Option α) (i : ℕ) (v v' : Option α) : putY (putY Y i v) i v' = putY Y i v' := funext fun j => by unfold putY; split_ifs <;> rfl

theorem putY_self {α : Type} {Y : ℕ → Option α} {i : ℕ} {v : Option α} (e : Y i = v) : putY Y i v = Y := funext fun j => by unfold putY; split_ifs with c <;> simp_all

end RangeLIS.Ram.Rc
