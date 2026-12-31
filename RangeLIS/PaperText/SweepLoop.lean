import RangeLIS.PaperText.SweepMove

/-!
# One move, and all moves of one node after an insertion: right answers
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Sweep
open Steps Gap

variable {p : Par} {C τ : ℕ → ℕ}

/-- The invariant of a node with height `i + 1`. -/
abbrev Nod (p : Par) (C τ : ℕ → ℕ) {i : ℕ} (δ : ℕ) (o : Option (ℕ × Bool)) (x : Nd (T i)) : Prop :=
  Node p.r p.K (p.F i) (C (i + 1)) (τ (i + 1)) (Inv p C τ i) δ o x

theorem Node.idle {i δ δ' : ℕ} {x : Nd (T i)} (h : Nod p C τ δ none x) (hs : x.sw = false) : Nod p C τ δ' none x :=
  ⟨h.len, h.tot, h.num, h.ha, h.hb, .inr ⟨hs, by rcases h.phase with h | h; exacts [absurd h.1 (by simp [hs]), h.2]⟩, fun l y hy => by
    have : kq (p.F i) p.K (none : Option (ℕ × Bool)).isSome δ' x l = none := if_neg (by simp [hs])
    rw [this]; exact h.kid_open hy⟩

theorem Node.stop {i δ δ' : ℕ} {x : Nd (T i)} (h : Nod p C τ δ none x) (h0 : S (ch x.d x.sl) p.K = S (ch x.d x.sl) (x.m + 1)) : Nod p C τ δ' none { x with sw := false } :=
  ⟨h.len, h.tot, h.num, h.ha, h.hb, .inr ⟨rfl, h0⟩, fun l y hy => by
    have : kq (p.F i) p.K (none : Option (ℕ × Bool)).isSome δ' { x with sw := false } l = none := if_neg (by simp)
    rw [this]; exact h.kid_open hy⟩

/-- What a part of an update that moves records only does. -/
structure Keeps (p : Par) (off : ℕ) {i : ℕ} (x x' : Nd (T i)) (ws : Moves) : Prop where
  c : x'.c = x.c
  recs : x'.sl.flatMap (recs i) = x.sl.flatMap (recs i)
  does : Does off (x.sl.flatMap (cells p i)) (x'.sl.flatMap (cells p i)) ws

theorem Node.fits {i δ : ℕ} {o : Option (ℕ × Bool)} {x : Nd (T i)} (z : Sizes p C τ) (hi : i < p.h) (h : Nod p C τ δ o x) : ∀ y ∈ x.sl, Fits p i y := fun y hy => by
  obtain ⟨l, hl⟩ := List.mem_iff_getElem?.1 hy
  exact (h.kids l y hl).fits z (by omega) (h.kid_cap z hi hl)

theorem set_get {β : Type} {l : List β} {j t : ℕ} {y v : β} (h : (l.set j y)[t]? = some v) : (t = j ∧ v = y) ∨ (t ≠ j ∧ l[t]? = some v) := by
  rw [List.getElem?_set] at h
  split_ifs at h with q1 q2
  · exact .inl ⟨q1.symm, (Option.some.inj h).symm⟩
  · exact .inr ⟨fun h => q1 h.symm, h⟩

theorem move_spec (z : Sizes p C τ) (hK : p.K = p.k + 2) (hk : 1 ≤ p.k) {i : ℕ} (hi : i < p.h) {δ : ℕ} {x : Nd (T i)} (h : Nod p C τ (δ + 1) none x) (hs : x.sw = true) (off : ℕ) :
    Nod p C τ δ none (move p x off).val.1 ∧ Keeps p off x (move p x off).val.1 (move p x off).val.2 := by
  obtain ⟨-, f1, f2⟩ : x.sw = true ∧ p.r * x.a ≤ x.m * p.F i + x.g + (δ + 1) ∧ x.m * p.F i + x.g + S (ch x.d x.sl) p.K ≤ C (i + 1) + x.a + S (ch x.d x.sl) (x.m + 1) := by
    rcases h.phase with h | h; exacts [h, absurd h.1 (by simp [hs])]
  have hsk := seekS_val x.d (x.m + 1) x.sl
  have room := h.num.room
  rcases ho : (seekS x.d (x.m + 1) x.sl).val with _ | j
  · rw [ho] at hsk
    rw [move_none off ho]
    exact ⟨h.stop (S_zero (fun t a _ => hsk t a) (by omega)), rfl, rfl, Does.refl _ _⟩
  rw [ho] at hsk
  obtain ⟨j1, j2, j3⟩ := hsk
  have jK := ch_out h.len j2
  have src : S (ch x.d x.sl) (x.m + 1) + ch x.d x.sl j ≤ S (ch x.d x.sl) p.K := (Nat.add_le_add_right (S_mono _ j1) _).trans (S_lt jK)
  have := h.ha
  have rm := z.room i hi
  obtain ⟨A, hg, sm⟩ := adv_spec z (by omega) hi h fun hg => by
    have : (x.m + 1) * p.F i < p.k * p.F i := by rw [Nat.succ_mul]; omega
    have := Nat.lt_of_mul_lt_mul_right this
    omega
  generalize hx1 : (adv p x).val = x1 at A hg sm
  have mj : x1.m < j := by
    by_contra hh
    have a1 := sm.sum
    have a2 := S_lt (c := ch x.d x.sl) (show j < x1.m + 1 by omega)
    have a3 := S_mono (ch x.d x.sl) j1
    omega
  have cj : 0 < ch x1.d x1.sl j := by rw [sm.d, sm.ch]; exact j2
  have cz : ∀ t, x1.m < t → t < j → ch x1.d x1.sl t = 0 := fun t a b => by rw [sm.d, sm.ch]; exact j3 t (by have := sm.m; omega) b
  have hm : x1.m < p.K := by omega
  have ne : ab x1.d p.K x1.m ≠ ab x1.d p.K j := fun h => by have := ab_inj hm jK h; omega
  -- the source
  obtain ⟨ys, hys⟩ := A.get (ab_lt (d := x1.d) jK)
  have cys : ch x1.d x1.sl j = cnt i ys := ch_get A.len jK hys
  obtain ⟨s1, s2, s3, s4, s5⟩ := sub_spec z none (show i ≤ p.h by omega) (A.kid_open hys) (q := if x1.d then 0 else cnt i ys - 1) (by split <;> omega) (A.kid_cap z hi hys) (off + ab x1.d p.K j * p.sz i)
  have lys := (A.kid_open hys).length_recs
  generalize hw1 : (sub p none i ys (if x1.d then 0 else cnt i ys - 1) (off + ab x1.d p.K j * p.sz i)).val = w1 at s1 s2 s3 s4 s5
  -- the target
  obtain ⟨y, hy⟩ := A.get (ab_lt (d := x1.d) hm)
  have hy' : (x1.sl.set (ab x1.d p.K j) w1.1)[ab x1.d p.K x1.m]? = some y := by rw [List.getElem?_set, if_neg (Ne.symm ne)]; exact hy
  have cy : ch x1.d x1.sl x1.m = cnt i y := ch_get A.len hm hy
  have ky := A.kids _ y hy
  have hkq : kq (p.F i) p.K (none : Option (ℕ × Bool)).isSome (δ + 1) x1 (ab x1.d p.K x1.m) = some (δ + 1, x1.g, x1.d) := if_pos ⟨.inr (sm.sw.trans hs), rfl, hg⟩
  rw [hkq] at ky
  have capy : cnt i y + 1 ≤ C i := by have := A.num.target; have := A.ha; have := z.cap i hi; omega
  obtain ⟨t1, t2, t3, t4⟩ := put_spec z hK hk x1.d w1.2.1 (by omega) ky hg capy (off + ab x1.d p.K x1.m * p.sz i)
  generalize hw2 : (put p x1.d w1.2.1 i y (off + ab x1.d p.K x1.m * p.sz i)).val = w2 at t1 t2 t3 t4
  rw [move_some off ho hx1 hys hw1 hy' hw2]
  -- the numbers
  have hch : ch x1.d ((x1.sl.set (ab x1.d p.K j) w1.1).set (ab x1.d p.K x1.m) w2.1) =
      Function.update (Function.update (ch x1.d x1.sl) j (ch x1.d x1.sl j - 1)) x1.m (ch x1.d x1.sl x1.m + 1) := by
    rw [ch_set (by simp [A.len]) hm, ch_set A.len jK, t2, s2, cy, cys]; rfl
  have mv := S_move (c := ch x1.d x1.sl) (show x1.m ≠ j by omega) cj
  have e1 := mv p.K
  have e2 := mv (x1.m + 1)
  simp only [jK, hm, Nat.lt_succ_self, if_true, show ¬ j < x1.m + 1 by omega, if_false] at e1 e2
  have len' : ((x1.sl.set (ab x1.d p.K j) w1.1).set (ab x1.d p.K x1.m) w2.1).length = p.K := by simp [A.len]
  refine ⟨⟨len', ?_, by simp only [hch]; exact A.num.move hg mj jK cj cz, A.ha, A.hb, .inl ⟨sm.sw.trans hs, ?_, ?_⟩, fun l u hu => ?_⟩, sm.c, ?_, ?_⟩
  · rw [← S_tot len' x1.d, hch]
    have := S_tot A.len x1.d; have := A.tot; simp only at *; omega
  · have := sm.got; have := sm.a; simp only at *; rw [sm.a]; omega
  · simp only [hch]
    have := sm.got
    have a1 := sm.sum
    rw [sm.d, sm.ch] at e1 e2 ⊢
    rw [sm.a]; omega
  · rcases set_get hu with ⟨rfl, rfl⟩ | ⟨n1, hu⟩
    · unfold kq; split_ifs
      · exact t1
      · exact t1.opened
    · have e : ∀ s : List (T i), kq (p.F i) p.K (none : Option (ℕ × Bool)).isSome δ { x1 with g := x1.g + 1, sl := s } l = none := fun s => if_neg fun h => n1 h.2.1
      rw [e]
      rcases set_get hu with ⟨rfl, rfl⟩ | ⟨n2, hu⟩
      · exact s1
      · exact A.kid_open hu
  · rw [← sm.recs]
    refine move_recs (d := x1.d) (v := w1.2.1) hys hy ?_ (fun u w hw hb => ?_) ?_ t3
    · cases x1.d <;> simp [ab] <;> omega
    · refine (A.kid_open hw).nil ?_
      have uK : u < p.K := by rw [← A.len]; exact (List.getElem?_eq_some_iff.1 hw).1
      rw [← ch_get A.len (ab_lt (d := x1.d) uK) (by rw [ab_ab uK]; exact hw)]
      refine cz _ ?_ ?_ <;> (cases hd : x1.d <;> simp only [hd, ab] at hb ⊢ <;> simp at hb ⊢ <;> omega)
    · have c1 : 0 < cnt i ys := by omega
      cases hd : x1.d with
      | true =>
        simp only [hd, if_true] at s3 s4 ⊢
        rw [s3]
        rcases hr : recs i ys with _ | ⟨v, l⟩
        · rw [hr] at lys; simp at lys; omega
        · rw [hr] at s4; simp at s4; simp [repl, s4]
      | false =>
        simp only [hd, Bool.false_eq_true, if_false] at s3 s4 ⊢
        rw [s3]
        obtain ⟨g1, g2⟩ := List.getElem?_eq_some_iff.1 s4
        have g3 := List.take_append_getElem g1
        have g4 : (recs i ys).take (cnt i ys - 1 + 1) = recs i ys := List.take_of_length_le (by omega)
        rw [g2, g4] at g3
        rw [repl, List.drop_eq_nil_of_le (by omega)]
        simpa using g3.symm
  · rw [← sm.cells]
    have ft := A.fits z hi
    refine (Does.kid ft hys s5).trans (Does.kid (fun u hu => ?_) hy' t4)
    rcases List.mem_or_eq_of_mem_set hu with hu | rfl
    · exact ft u hu
    · exact s1.fits z (by omega) (by have := A.kid_cap z hi hys; omega)

theorem loop_spec (z : Sizes p C τ) (hK : p.K = p.k + 2) (hk : 1 ≤ p.k) {i : ℕ} (hi : i < p.h) (off : ℕ) : ∀ (t : ℕ) {x : Nd (T i)}, Nod p C τ t none x →
    Nod p C τ 0 none (loop p off t x).val.1 ∧ Keeps p off x (loop p off t x).val.1 (loop p off t x).val.2
  | 0, x, h => ⟨h, rfl, rfl, Does.refl _ _⟩
  | t + 1, x, h => by
    by_cases c : x.sw = true
    · obtain ⟨a1, a2⟩ := move_spec z hK hk hi h c off
      obtain ⟨b1, b2⟩ := loop_spec z hK hk hi off t a1
      have e : (loop p off (t + 1) x).val = ((loop p off t (move p x off).val.1).val.1, (move p x off).val.2 ++ (loop p off t (move p x off).val.1).val.2) := by
        simp only [loop, val_bind, if_pos c]; rfl
      rw [e]
      exact ⟨b1, b2.c.trans a2.c, b2.recs.trans a2.recs, a2.does.trans b2.does⟩
    · have e : (loop p off (t + 1) x).val = (x, []) := by simp only [loop, val_bind, if_neg c]; rfl
      rw [e]
      exact ⟨h.idle (by simpa using c), rfl, rfl, Does.refl _ _⟩

end RangeLIS.PaperText.Sweep
