import RangeLIS.PaperText.SweepPut

/-!
# A record comes to a node that is filled (`put`)
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Sweep
open Steps Gap

variable {p : Par} {C τ : ℕ → ℕ}

theorem put_val (d : Bool) (z : ℤ) {i : ℕ} (x : T (i + 1)) (off : ℕ) {x1 : Nd (T i)} (hx : (adv p x).val = x1) {y : T i} (hy : x1.sl[ab x1.d p.K x1.m]? = some y) :
    (put p d z (i + 1) x off).val = (({ x1 with c := x1.c + 1, g := x1.g + 1, sl := x1.sl.set (ab x1.d p.K x1.m) (put p d z i y (off + ab x1.d p.K x1.m * p.sz i)).val.1 } : Nd (T i)),
      (put p d z i y (off + ab x1.d p.K x1.m * p.sz i)).val.2) := by
  subst hx
  simp only [put, val_bind, szS_val]
  rw [atL_val _ _ _ _ _ _ _ hy]; rfl

/-- The records of all children on one side of the child number `l` are none. -/
theorem side_nil {i K : ℕ} {sl X Y : List (T i)} {y : T i} {l : ℕ} (hl : sl.length = K) (e : sl = X ++ y :: Y) (hX : X.length = l) (hn : ∀ (t : ℕ) (w : T i), sl[t]? = some w → cnt i w = 0 → recs i w = []) :
    ((∀ t, l < t → t < K → ch true sl t = 0) → Y.flatMap (recs i) = []) ∧ ((∀ t, t < l → ch true sl t = 0) → X.flatMap (recs i) = []) := by
  have len : X.length + (Y.length + 1) = K := by rw [← hl, e]; simp
  constructor
  · refine fun h => flat_nil fun w hw => ?_
    obtain ⟨t, ht⟩ := List.mem_iff_getElem?.1 hw
    have tl := (List.getElem?_eq_some_iff.1 ht).1
    have g : sl[l + 1 + t]? = some w := by
      rw [e, List.getElem?_append_right (by omega), show l + 1 + t - X.length = t + 1 by omega]; exact ht
    refine hn _ w g ?_
    rw [← h (l + 1 + t) (by omega) (by omega), ch_get hl (by omega) (by simpa [ab] using g)]
  · refine fun h => flat_nil fun w hw => ?_
    obtain ⟨t, ht⟩ := List.mem_iff_getElem?.1 hw
    have tl := (List.getElem?_eq_some_iff.1 ht).1
    have g : sl[t]? = some w := by rw [e, List.getElem?_append_left tl]; exact ht
    refine hn _ w g ?_
    rw [← h t (by omega), ch_get hl (by omega) (by simpa [ab] using g)]

/-- In the direction `d` the slot number `j`, from the left. -/
theorem ch_true {i K : ℕ} {sl : List (T i)} (hl : sl.length = K) (d : Bool) {t : ℕ} (ht : t < K) : ch true sl t = ch d sl (ab d K t) := by
  obtain ⟨y, hy⟩ : ∃ y, sl[t]? = some y := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  rw [ch_get hl ht (by simpa [ab] using hy), ch_get hl (ab_lt ht) (by rw [ab_ab ht]; exact hy)]

/-- What a target receives comes to the end of the records. -/
def ext (d : Bool) (l : List ℤ) (z : ℤ) : List ℤ := if d then l ++ [z] else z :: l

theorem put_spec (z : Sizes p C τ) (hK : p.K = p.k + 2) (hk : 1 ≤ p.k) (d : Bool) (v : ℤ) : ∀ {i : ℕ} {x : T i} {δ f : ℕ}, i ≤ p.h → Inv p C τ i (some (δ + 1, f, d)) x → f < p.F i → cnt i x + 1 ≤ C i → ∀ off,
    let x' := (put p d v i x off).val
    Inv p C τ i (some (δ, f + 1, d)) x'.1 ∧ cnt i x'.1 = cnt i x + 1 ∧ recs i x'.1 = ext d (recs i x) v ∧ Does off (cells p i x) (cells p i x'.1) x'.2 := by
  intro i
  induction i with
  | zero =>
    intro x δ f _ _ _ hc off
    have hc : List.length (α := ℤ) x + 1 ≤ p.P := le_trans hc z.page
    have e : (put p d v 0 x off).val = ((ext d x v : List ℤ), (pageS p.P off (ext d x v)).val) := by cases d <;> rfl
    have l : ∀ l : List ℤ, (ext d l v).length = l.length + 1 := fun l => by cases d <;> simp [ext]
    have l := l x
    simp only [e]
    exact ⟨trivial, l, rfl, pageS_does (by omega) (by omega)⟩
  | succ i ih =>
    intro x δ f hi h hf hc off
    have N := (inv_succ _ x).1 h
    obtain ⟨p1, p2, p3, p4, p5, p6⟩ := N.phase
    have hi' : i < p.h := by omega
    obtain ⟨A, hg, sm⟩ := adv_spec z (by omega) hi' N fun hg => by
      have h1 := z.fill i hi'
      have : (x.m + 1) * p.F i < p.k * p.F i := by rw [Nat.succ_mul]; omega
      have := Nat.lt_of_mul_lt_mul_right this
      omega
    generalize hx1 : (adv p x).val = x1 at A hg sm
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := A.phase
    have q6 : x1.m * p.F i + x1.g = f := q6
    have q5 : p.r * x1.a ≤ f + (δ + 1) := q5
    have hm : x1.m < p.K := by have := A.num.room; omega
    obtain ⟨y, hy⟩ := A.get (ab_lt (d := x1.d) hm)
    have e := put_val d v x off hx1 hy
    have ky := A.kids _ y hy
    have hkq : kq (p.F i) p.K (rest (some (δ + 1, f, d))).isSome (debt (some (δ + 1, f, d))) x1 (ab x1.d p.K x1.m) = some (δ + 1, x1.g, d) := by
      unfold kq; rw [if_pos ⟨.inl rfl, rfl, hg⟩, q1]; rfl
    rw [hkq] at ky
    have cy : ch x1.d x1.sl x1.m = cnt i y := ch_get A.len hm hy
    have capy : cnt i y + 1 ≤ C i := by
      have := A.num.target; have := A.ha; have := z.cap i hi'; omega
    obtain ⟨i1, i2, i3, i4⟩ := ih (by omega) ky hg capy (off + ab x1.d p.K x1.m * p.sz i)
    simp only [e]
    generalize hw : (put p d v i y (off + ab x1.d p.K x1.m * p.sz i)).val = w at i1 i2 i3 i4
    have hch : ch x1.d (x1.sl.set (ab x1.d p.K x1.m) w.1) = Function.update (ch x1.d x1.sl) x1.m (ch x1.d x1.sl x1.m + 1) := by rw [ch_set A.len hm, i2, cy]
    have M := A.num.put hg q4
    refine ⟨⟨by simp [A.len], ?_, by simp only [hch]; exact M, A.ha, A.hb, ⟨q1, q2, q3, ?_, by simp only; omega, by simp only; omega⟩, fun l u hu => ?_⟩, ?_, ?_, ?_⟩
    · have := tot_set A.len (ab_lt (d := x1.d) hm) (y' := w.1) hy
      have := A.tot; simp only at *; omega
    · simp only [hch]
      have e1 := S_upd (ch x1.d x1.sl) x1.m (ch x1.d x1.sl x1.m + 1) p.K
      have e2 := S_upd (ch x1.d x1.sl) x1.m (ch x1.d x1.sl x1.m + 1) (x1.m + 1)
      simp only [hm, Nat.lt_succ_self, if_true] at e1 e2; omega
    · simp only [List.getElem?_set] at hu
      by_cases ql : ab x1.d p.K x1.m = l
      · have hl : ab x1.d p.K x1.m < x1.sl.length := by rw [A.len]; exact ab_lt hm
        rw [if_pos ql, if_pos hl, Option.some.injEq] at hu
        subst hu
        unfold kq; split_ifs
        · simp only [q1]; exact i1
        · exact i1.opened
      · rw [if_neg ql] at hu
        have e : ∀ o : Bool, ∀ s : List (T i), kq (p.F i) p.K o δ { x1 with c := x1.c + 1, g := x1.g + 1, sl := s } l = none := fun o s => if_neg fun h => ql h.2.1.symm
        rw [e]; exact A.kid_open hu
    · exact congrArg (· + 1) sm.c
    · obtain ⟨X, Y, e1, e2, e3⟩ := split_at hy
      obtain ⟨n1, n2⟩ := side_nil A.len e1 e2 fun t w ht h0 => (A.kids t w ht).nil h0
      show (x1.sl.set _ w.1).flatMap (recs i) = ext d ((Nd.sl x).flatMap (recs i)) v
      rw [← sm.recs, e3, e1, List.flatMap_append, List.flatMap_append, List.flatMap_cons, List.flatMap_cons, i3]
      have z0 : ∀ t, x1.m < t → t < p.K → ch d x1.sl t = 0 := fun t a b => by rw [← q1]; exact A.num.zero q4 a b
      cases d with
      | true =>
        rw [n1 fun t a b => z0 t (by simpa [ab, q1] using a) b]; simp [ext]
      | false =>
        rw [n2 fun t a => by
          have a : t < p.K - 1 - x1.m := by simpa [ab, q1] using a
          rw [ch_true A.len false (by omega)]; exact z0 _ (by simp [ab]; omega) (ab_lt (by omega))]
        simp [ext]
    · show Does off ((Nd.sl x).flatMap (cells p i)) _ _
      rw [← sm.cells]
      exact Does.kid (fun u hu => by
        obtain ⟨l, hl⟩ := List.mem_iff_getElem?.1 hu
        exact (A.kids l u hl).fits z (by omega) (A.kid_cap z hi' hl)) hy i4

end RangeLIS.PaperText.Sweep
