import RangeLIS.Machine.RcTable

/-!
# The first round and the last round of the input

`wp_cold`: from the registers and cells of `Ram.input` to the table of the two programs in the heap. `wp_last`: the argument of `init`, when the list of the array is there.
-/

set_option autoImplicit false

namespace RangeLIS.Ram.Rc

open RangeLIS.Final (Word Heap Op Tree listOf cell)
open RangeLIS.Machine.Sim

variable {R : Size} {Q Q' H : Post} {r r' : Reg → ℕ} {m m' : ℕ → ℕ} {M : Final.Machine} {a b E N K K' n x y k k' : ℕ} {h : Heap} {g : Place} {w c p v : Word} {two : Bool} {init prog : Tree}
  {A : List (Option ℤ)} {O O' : Slot → Option Word}

/-! ### The cells of the input -/

theorem input_tape {tape : List ℕ} {L i z : ℕ} (e : tape[i]? = some z) : (input L tape A x y).mem i = z := by
  have hi := (List.getElem?_eq_some_iff.1 e).1
  simp only [input]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi, e]
  rfl

theorem entries : ∀ (A : List (Option ℤ)) (k : ℕ) (q : ℕ × ℕ), (A[k]?).map pairOf = some q → (A.flatMap entry)[2 * k]? = some q.1 ∧ (A.flatMap entry)[2 * k + 1]? = some q.2
  | [], k, q, e => by simp at e
  | o :: l, 0, q, e => by
    simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at e
    subst e
    cases o <;> exact ⟨rfl, rfl⟩
  | o :: l, k + 1, q, e => by
    have := entries l k q (by simpa using e)
    have len : (entry o).length = 2 := by cases o <;> rfl
    rw [List.flatMap_cons, List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), len, show 2 * (k + 1) - 2 = 2 * k by omega,
      show 2 * (k + 1) + 1 - 2 = 2 * k + 1 by omega]
    exact this

theorem input_entry {tape : List ℕ} {L : ℕ} {q : ℕ × ℕ} (e : (A[k]?).map pairOf = some q) :
    (input L tape A x y).mem (tape.length + 2 * k) = q.1 ∧ (input L tape A x y).mem (tape.length + 2 * k + 1) = q.2 := by
  obtain ⟨h1, h2⟩ := entries A k q e
  simp only [input]
  constructor <;> rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
  · rw [show tape.length + 2 * k - tape.length = 2 * k by omega, h1]; rfl
  · rw [show tape.length + 2 * k + 1 - tape.length = 2 * k + 1 by omega, h2]; rfl

/-! ### The first round -/

theorem held_none : held E (fun k => ([] : List Word)[k]?) = fun _ => 0 := funext fun x => by unfold held; simp [one']

theorem roots_given (z : ℕ) : roots (fun _ => 0) (given a n x y (some c) (some p)) z = 0 + one c z + one p z := by
  have h0 : roots (fun _ => 0) (given a n x y none none) z = 0 := by
    by_contra k
    obtain h | ⟨i, h⟩ := roots_pos (Nat.pos_of_ne_zero k)
    · exact absurd h (lt_irrefl _)
    · unfold given at h; split_ifs at h <;> cases h
  have h1 := roots_put (fun _ => 0) (given a n x y none none) 0 (some c) z
  have h2 := roots_put (fun _ => 0) (put (given a n x y none none) 0 (some c)) 14 (some p) z
  have e : put (put (given a n x y none none) 0 (some c)) 14 (some p) = given a n x y (some c) (some p) := funext (all_slots (by simp [put, given]))
  have e0 : given a n x y none none 0 = none := rfl
  have e1 : put (given a n x y none none) 0 (some c) 14 = none := rfl
  rw [h0, e0] at h1
  rw [e, e1] at h2
  simp only [one'] at h1 h2
  omega

/-- What the first round has made. -/
theorem image_waits {tape : List ℕ} {L : ℕ} {T : Heap} (t : Table T c p init prog) (hN : T.size ≤ N)
    (im : Img (tape.length + 2 * A.length + 1) T (fun z => 0 + one c z + one p z) T.size (input L tape A x y).mem m)
    (h7 : r 7 = tape.length + 2 * A.length + 1 + 5 * T.size) (h6 : r 6 = 4) (h20 : r 20 = tape.length + 2 * A.length) (h21 : r 21 = tape.length)
    (c0 : r 0 = tag c ∧ r 1 = payOf (adr (tape.length + 2 * A.length + 1) id) c) (p0 : r 28 = tag p ∧ r 29 = payOf (adr (tape.length + 2 * A.length + 1) id) p)
    (e : ∀ j ∈ [(2 : Reg), 3, 4, 5, 8, 9, 12, 13, 14, 15], r j = (input L tape A x y).reg j) :
    Waits ⟨L, tape⟩ tape.length A.length N T.size T (4, tape.length + 2 * A.length, tape.length) (given tape.length A.length x y (some c) (some p)) [] A r m := by
  have mem : ∀ {a}, a ∈ Finset.range T.size ↔ a < T.size := Finset.mem_range
  have ro : roots (held A.length fun k => ([] : List Word)[k]?) (given tape.length A.length x y (some c) (some p)) = fun z => 0 + one c z + one p z := by
    rw [held_none]; exact funext roots_given
  have kid : ∀ i z, 0 < kids T i z → z < i ∧ i < T.size := fun i z h => ⟨t.older.kids h, by
    unfold kids at h
    split at h
    · rename_i e; exact (Array.getElem?_eq_some_iff.1 e).1
    · omega⟩
  have pos : ∀ a < T.size, 0 < refs T (Finset.range T.size) (fun z => 0 + one c z + one p z) a := fun a ha => by
    unfold refs
    dsimp only
    obtain h | h | ⟨i, h⟩ := t.used a ha
    · have := one_pos.2 h; omega
    · have := one_pos.2 h; omega
    · have := Finset.single_le_sum (f := fun i => kids T i a) (fun _ _ => Nat.zero_le _) (mem.2 (kid i a h).2)
      omega
  refine ⟨⟨id, Finset.range T.size, T.size, []⟩, ⟨⟨⟨h7, e 8 (by decide), ?_, hN, (Finset.card_range _).ge, ⟨_, t.closed (Ext.refl T), (Finset.card_range _).le, fun i w hw => ?_, fun x hx => ?_⟩, fun x => ?_,
    ⟨h6, h20, h21⟩, ?_⟩, ?_⟩, le_rfl, fun k w hw => by simp at hw, fun k q hk => ?_⟩⟩
  · refine all_slots ?_
    simp only [given, Fin.isValue, Fin.reduceEq, ite_true, ite_false, reduceCtorEq, false_implies, implies_true, true_and, and_true, Option.some.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro w rfl
    · exact c0
    · exact ⟨(e _ (by decide)).trans rfl, (e _ (by decide)).trans rfl⟩
    · exact ⟨(e _ (by decide)).trans rfl, (e _ (by decide)).trans rfl⟩
    · exact ⟨(e _ (by decide)).trans rfl, (e _ (by decide)).trans rfl⟩
    · exact ⟨(e _ (by decide)).trans rfl, (e _ (by decide)).trans rfl⟩
    · exact p0
  · obtain ⟨t1, t2⟩ := t.roots_in
    unfold given at hw
    split_ifs at hw <;> cases hw
    exacts [t1, In.num _, In.num _, In.num _, In.num _, t2]
  · rw [held_none] at hx; exact absurd hx (lt_irrefl _)
  · rw [held_none]; exact Nat.zero_le _
  · intro i hi
    revert i
    exact all_slots (by simp [given, ok])
  · rw [ro]
    refine ⟨by dsimp only; omega, by omega, fun i z hz => ?_, fun _ _ _ _ h => h, fun a ha => mem.1 ha, fun a ha => ?_, fun a _ z hz => ⟨mem.2 ((kid a z hz).1.trans (kid a z hz).2), (kid a z hz).1⟩, fun z hz => ?_,
      fun a ha _ => im.count a (mem.1 ha), fun a => ?_, List.nodup_nil, e 9 (by decide)⟩
    · have := (List.getElem?_eq_some_iff.1 hz).1
      dsimp only at this
      exact (im.low i (by omega)).trans (input_tape hz)
    · have lt := mem.1 ha
      have e' : T[a]? = some T[a] := Array.getElem?_eq_getElem lt
      exact ⟨_, _, e', im.cells a lt _ _ e'⟩
    · obtain ⟨t1, t2⟩ := t.roots_in
      by_cases k : 0 < one c z
      · exact t1 z (one_pos.1 k)
      · exact t2 z (one_pos.1 (by omega))
    · constructor
      · intro h; cases h
      · rintro ⟨h1, h2⟩; exact absurd h2 (pos a (mem.1 h1)).ne'
  · simp only [List.length_nil, Nat.zero_le, ite_true, Nat.sub_zero] at hk
    have lt : k < A.length := by
      by_contra c
      rw [List.getElem?_eq_none (by omega)] at hk
      cases hk
    obtain ⟨e1, e2⟩ := input_entry (tape := tape) (x := x) (y := y) (L := L) hk
    exact ⟨lt, (im.low _ (by omega)).trans e1, (im.low _ (by omega)).trans e2⟩

theorem wp_cold {tape : List ℕ} {L : ℕ} {T : Heap} (t : Table T c p init prog) (F : Fit R ⟨L, tape⟩ (tape.length + 2 * A.length + 1) N) (f1 : init.Fits L) (f2 : prog.Fits L)
    (hN : T.size ≤ N) (e : ∀ j ≠ 23, r j = (input L tape A x y).reg j) :
    wp R (coldC T c p) (Waits ⟨L, tape⟩ tape.length A.length N T.size T (4, tape.length + 2 * A.length, tape.length) (given tape.length A.length x y (some c) (some p)) [] A) H r
      (input L tape A x y).mem := by
  have h4 := F.four
  have hc := F.cells
  have hr := F.room
  have r3 : r 3 = tape.length := e 3 (by decide)
  have r5 : r 5 = A.length := e 5 (by decide)
  have l := small F
  obtain ⟨s1, s2, s3⟩ := t.small (b := tape.length + 2 * A.length + 1) f1 f2 F.word hc (by omega)
  have a1 : A.length + A.length + tape.length = tape.length + 2 * A.length := by omega
  simp only [coldC, wp, reg_set, Fin.isValue, Fin.reduceEq, ite_true, ite_false, r3, r5, a1]
  refine ⟨by omega, by omega, l 1 (by norm_num), by omega, ?_⟩
  refine wp_image h4 hc t.older s1 (by omega) T.toList (j := 0) rfl (Nat.zero_le _) ⟨fun _ _ => rfl, fun i hi => absurd hi (Nat.not_lt_zero i), fun i hi => absurd hi (Nat.not_lt_zero i)⟩ rfl rfl rfl
    fun r1 m1 g1 h22 im => ?_
  have cnt : ∀ {E : ℕ → ℕ} {m : ℕ → ℕ} (_ : Img (tape.length + 2 * A.length + 1) T E T.size (input L tape A x y).mem m) (_ : ∀ z, E z ≤ 2) (k : ℕ), k < T.size →
      adr (tape.length + 2 * A.length + 1) id k + 5 ≤ R.cells ∧ m (adr (tape.length + 2 * A.length + 1) id k + 4) + 1 < 2 ^ R.w := fun {E m} im hE k hk => by
    have := im.count k hk
    have := refs_le T E T.size k
    have := hE k
    refine ⟨by simp only [adr, id]; omega, by omega⟩
  refine wp_root h4 hc (g1 _ (by decide)) (g1 _ (by decide)) s2 (fun k e => cnt im (fun _ => by omega) k (rep_lt t.code e)) fun r2 g2 c1 c2 => ?_
  refine wp_root h4 hc ((g2 _ (by decide)).trans (g1 _ (by decide))) ((g2 _ (by decide)).trans (g1 _ (by decide))) s3
    (fun k e => cnt (im.root c) (fun z => by have := one_le c z; omega) k (rep_lt t.rest e)) fun r3 g3 p1 p2 => ?_
  refine ⟨l 4 (by norm_num), image_waits t hN ((im.root c).root p) ?_ rfl ?_ ?_ ⟨?_, ?_⟩ ⟨?_, ?_⟩ fun j hj => ?_⟩
  · exact (g3 22 (by decide)).trans ((g2 22 (by decide)).trans h22)
  · exact (g3 20 (by decide)).trans ((g2 20 (by decide)).trans (g1 20 (by decide)))
  · exact (g3 21 (by decide)).trans ((g2 21 (by decide)).trans (g1 21 (by decide)))
  · exact (g3 0 (by decide)).trans c1
  · exact (g3 1 (by decide)).trans c2
  · exact p1
  · exact p2
  · have q : j ∉ [(28 : Reg), 29, 24, 25] ∧ j ∉ [(0 : Reg), 1, 24, 25] ∧ j ∉ [(22 : Reg), 24, 25] ∧ j ≠ 6 ∧ j ≠ 7 ∧ j ≠ 22 ∧ j ≠ 23 ∧ j ≠ 21 ∧ j ≠ 20 := by revert j; decide
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9⟩ := q
    simp only [reg_set, q4, q5, ite_false]
    rw [g3 j q1, g2 j q2, g1 j q3]
    simp only [reg_set, q5, q6, q7, q8, q9, ite_false]
    exact e j q7

/-! ### The last round -/

theorem wp_last (F : Fit R M (a + 2 * E + 1) N) (hK : K + 2 ≤ N)
    (o : Waits M a E N K h (5, a + 2 * n, a) (put (given a n x y (some c) (some p)) 5 (some v)) [] [] r m) :
    wp R (backC two) (fun r m => ∃ g, Own M (a + 2 * E + 1) N (K + 2) (fun _ => 0) (Final.cons ((param two x y).load h).1 v ((param two x y).load h).2).1 (1, 0, a)
      (words c (Final.cons ((param two x y).load h).1 v ((param two x y).load h).2).2 (.num 0) p) r m g) H r m := by
  obtain ⟨g, o⟩ := o
  have h3 : r 3 = a := o.own.num (i := 1) rfl
  have h21 : r 21 = a := o.own.mode.2.2
  have l := small F
  unfold backC wp
  rw [ite_eq_left (by omega)]
  simp only [wp_seqs]
  have last : ∀ (K' : ℕ) (h' : Heap) (O' : Slot → Option Word) (w : Word) (r : Reg → ℕ) (m : ℕ → ℕ) (g : Place), K' + 1 ≤ K + 2 → O' 5 = some v → O' 6 = some w →
      (∀ i, i ≠ 5 → i ≠ 6 → O' i = given a n x y (some c) (some p) i ∨ i = 7) → Own M (a + 2 * E + 1) N K' (held E fun k => ([] : List Word)[k]?) h' (5, a + 2 * n, a) O' r m g → (O' 7 = none ∨ ∃ z, O' 7 = some (.num z)) →
      wp R (newC 1 5 6) (wp R (litC 2 0) (wp R (.op (.const 20 0)) (wp R (.op (.const 6 1)) (fun r m => ∃ g, Own M (a + 2 * E + 1) N (K + 2) (fun _ => 0) (Final.cons h' v w).1 (1, 0, a)
        (words c (Final.cons h' v w).2 (.num 0) p) r m g) H) H) H) H r m := by
    intro K' h' O' w r m g le o5 o6 oi o o7
    rw [held_none] at o
    have e := fun i h1 h2 h3 => (oi i h1 h2).resolve_right h3
    have o := o.weak (O' := put (put O' 1 none) 2 none) (all_slots (by simp [put, e 1 (by decide) (by decide) (by decide), e 2 (by decide) (by decide) (by decide), given]))
    refine wp_new F o (by omega) (u := 5) (v := 6) (U := v) (V := w) (by simp [put, o5]) (by simp [put, o6]) (by decide) rfl (by simp [put]) fun r m g o => ?_
    refine wp_lit F o (d := 2) (z := 0) rfl (by simp [put]) fun r o => ?_
    refine ⟨l 0 (by norm_num), ?_⟩
    have o : Own M (a + 2 * E + 1) N (K' + 1) (fun _ => 0) (Final.cons h' v w).1 (5, 0, a) _ (set r 20 0) m g :=
      ⟨⟨o.free, o.word, fun i w' hw => by
        have := ok_ne (o.good hw) (k := 20) (by decide)
        simp only [set, this.1, this.2, ite_false]
        exact o.regs i w' hw, o.most, o.full, o.near, o.few, ⟨o.mode.1, rfl, o.mode.2.2⟩, o.none'⟩, o.mem⟩
    refine wp_mode F o fun r o => ⟨g, (o.mono (by omega)).weak ?_⟩
    have e' := fun i h1 h2 h3 => e i h1 h2 h3
    refine all_slots ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    case refine_8 => simpa [put, words, eq_comm] using o7
    all_goals first
      | (left; simp [put, words]; done)
      | (left; simp only [put, words, Fin.isValue, Fin.reduceEq, ite_true, ite_false]; rw [e _ (by decide) (by decide) (by decide)]; simp [given]; done)
  cases two with
  | false =>
    exact last K h _ (.num x) r m g (by omega) rfl rfl (fun i h1 h2 => .inl (by rw [put_ne _ _ h1])) o.own (.inr ⟨_, rfl⟩)
  | true =>
    refine wp_new F o.own (by omega) (u := 6) (v := 7) rfl rfl (by decide) rfl rfl fun r m g o => ?_
    refine last (K + 1) _ _ _ r m g (by omega) rfl rfl (fun i h1 h2 => ?_) o (.inl rfl)
    by_cases h7 : i = 7
    · exact .inr h7
    · left; rw [put_ne _ _ h2, put_ne _ _ h7, put_ne _ _ h2, put_ne _ _ h1]

end RangeLIS.Ram.Rc
