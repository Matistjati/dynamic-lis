import RangeLIS.PaperText.SweepLoop

/-!
# An insertion: right answers

**Paper:** `lem:sweeps`.  `ins_spec`: the record comes directly behind the record number `q`, the invariant holds again (for a closed node with the debt `r`), and the returned assignments change the array of the old tree into that of the new one.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Sweep
open Steps Gap

variable {p : Par} {C τ : ℕ → ℕ}

/-! ### A sweep begins -/

theorem flip_spec (z : Sizes p C τ) (hK : 3 ≤ p.K) {i : ℕ} (hi : i < p.h) {x : Nd (T i)} (h : Nod p C τ 0 none x) (hs : x.sw = false) (hc : x.c ≤ C (i + 1)) (off : ℕ) :
    Nod p C τ 0 none (flip p x).val ∧ (flip p x).val.sw = true ∧ Keeps p off x (flip p x).val [] := by
  have h0 : S (ch x.d x.sl) p.K = S (ch x.d x.sl) (x.m + 1) := by rcases h.phase with h | h; exacts [absurd h.1 (by simp [hs]), h.2]
  obtain ⟨N, e0⟩ := h.num.turn h0 (c' := ch (!x.d) x.sl) (fun j hj => ch_not h.len x.d hj) (fun j hj => S_not h.len x.d hj)
  have hm : 0 < p.K := by omega
  obtain ⟨y, hy⟩ := h.get (ab_lt (d := !x.d) hm)
  have ex : (flip p x).val = { x with d := !x.d, sw := true, m := 0, g := 0, a := 0, b := x.a, sl := x.sl.set (ab (!x.d) p.K 0) (fresh p (!x.d) i y).val } := by
    simp only [flip, val_bind]
    rw [atL_val _ _ _ _ _ _ _ hy]; rfl
  have c0 : cnt i y = 0 := by rw [← ch_get h.len hm hy]; exact e0
  obtain ⟨i1, i2, i3, i4⟩ := fresh_spec z hK (!x.d) (by omega) (h.kid_open hy) c0
  have hch : ch (!x.d) (x.sl.set (ab (!x.d) p.K 0) (fresh p (!x.d) i y).val) = ch (!x.d) x.sl := by
    rw [ch_set h.len hm, i2]
    exact (congrArg (Function.update _ 0) e0.symm).trans (Function.update_eq_self _ _)
  have ht : tot (x.sl.set (ab (!x.d) p.K 0) (fresh p (!x.d) i y).val) = tot x.sl := by
    have := tot_set h.len (ab_lt (d := !x.d) hm) (y' := (fresh p (!x.d) i y).val) hy; omega
  rw [ex]
  refine ⟨⟨by simp [h.len], h.tot.trans ht.symm, by simp only [hch]; exact N, Nat.zero_le _, h.ha, .inl ⟨rfl, by simp, ?_⟩, fun l u hu => ?_⟩, rfl, rfl, recs_same hy (i3.trans ((h.kid_open hy).nil c0).symm), ?_⟩
  · simp only [hch, S_tot h.len]
    rw [h.tot] at hc; omega
  · rcases set_get hu with ⟨rfl, rfl⟩ | ⟨n1, hu⟩
    · unfold kq; split_ifs
      · exact i1
      · exact i1.opened
    · have e : ∀ s : List (T i), kq (p.F i) p.K (none : Option (ℕ × Bool)).isSome 0 { x with d := !x.d, sw := true, m := 0, g := 0, a := 0, b := x.a, sl := s } l = none := fun s => if_neg fun h => n1 h.2.1
      rw [e]; exact h.kid_open hu
  · simp only [cells_same hy i4]; exact Does.refl _ _

/-! ### The insertion -/

def insA (l : List ℤ) (q : ℕ) (v : ℤ) : List ℤ := l.take (q + 1) ++ v :: l.drop (q + 1)

theorem insA_mid {A L B : List ℤ} {r : ℕ} (hr : r < L.length) (v : ℤ) : insA (A ++ L ++ B) (A.length + r) v = A ++ insA L r v ++ B := by
  have e1 : (A ++ L ++ B).take (A.length + r + 1) = A ++ L.take (r + 1) := by
    rw [List.append_assoc, Nat.add_assoc, List.take_length_add_append, List.take_append_of_le_length (by omega)]
  have e2 : (A ++ L ++ B).drop (A.length + r + 1) = L.drop (r + 1) ++ B := by
    rw [List.append_assoc, Nat.add_assoc, List.drop_length_add_append, List.drop_append_of_le_length (by omega)]
  rw [insA, e1, e2]; simp [insA]

/-- With the debt `δ`. -/
def cq (δ : ℕ) (o : Option (ℕ × Bool)) : Q := o.map fun u => (δ, u.1, u.2)

theorem inv_cq {i δ : ℕ} {o : Option (ℕ × Bool)} {x : T (i + 1)} (ho : o = none → δ = 0) : Inv p C τ (i + 1) (cq δ o) x ↔ Nod p C τ δ o x := by
  rcases o with _ | ⟨f, d⟩
  · rw [ho rfl]; exact Iff.rfl
  · exact Iff.rfl

/-- The part of `ins` below the sweeps of this node. -/
def into (p : Par) (v : ℤ) {i : ℕ} (x : Nd (T i)) (q off : ℕ) : Steps (Nd (T i) × Moves) := do
  let f ← FS p i
  let j ← rankL x.sl q
  let s ← szS p i
  let r ← atL (fun y off => ins p v i (decide (j.1 = ab x.d p.K x.m ∧ x.g < f)) y j.2 off) s [] off j.1 x.sl
  return ({ x with c := x.c + 1, a := x.a + 1, sl := r.1 }, r.2)

theorem ins_eq (v : ℤ) {i : ℕ} (cl : Bool) (x : T (i + 1)) (q off : ℕ) : (ins p v (i + 1) cl x q off).val =
    let x0 := if (Nd.sw x || cl) = true then x else (flip p x).val
    let r := (into p v x0 q off).val
    if cl = true then (r.1, r.2) else ((loop p off p.r r.1).val.1, r.2 ++ (loop p off p.r r.1).val.2) := by
  cases cl <;> cases hs : Nd.sw x <;> simp only [ins, into, val_bind, hs] <;> rfl

theorem into_spec (z : Sizes p C τ) (v : ℤ) {i : ℕ} (hi : i < p.h)
    (ih : ∀ {x : T i} {o : Option (ℕ × Bool)} {q : ℕ}, Inv p C τ i (cq 0 o) x → (∀ f d, o = some (f, d) → f ≤ p.F i) → q < cnt i x → cnt i x + 1 ≤ C i → ∀ off,
      let x' := (ins p v i o.isSome x q off).val
      Inv p C τ i (cq (if o.isSome then p.r else 0) o) x'.1 ∧ cnt i x'.1 = cnt i x + 1 ∧ recs i x'.1 = insA (recs i x) q v ∧ Does off (cells p i x) (cells p i x'.1) x'.2)
    {x : Nd (T i)} {o : Option (ℕ × Bool)} {q : ℕ} (N : Nod p C τ 0 o x) (act : o.isSome = true ∨ x.sw = true) (hf : ∀ f d, o = some (f, d) → f ≤ p.F (i + 1)) (hq : q < x.c) (off : ℕ) :
    let x' := (into p v x q off).val
    Nod p C τ p.r o x'.1 ∧ x'.1.c = x.c + 1 ∧ x'.1.sl.flatMap (recs i) = insA (x.sl.flatMap (recs i)) q v ∧ Does off (x.sl.flatMap (cells p i)) (x'.1.sl.flatMap (cells p i)) x'.2 := by
  have ha : x.a + 1 ≤ τ (i + 1) := by
    refine z.few i hi _ ?_
    have h1 : (p.r - 1) * x.a + x.a = p.r * x.a := by rw [← Nat.succ_mul]; congr 1; have := z.one; omega
    have h2 := z.le (i + 1) hi
    rcases o with _ | ⟨f, d⟩
    · rcases N.phase with ⟨-, a2, a3⟩ | ⟨a1, -⟩
      · have := S_mono (ch x.d x.sl) (show x.m + 1 ≤ p.K by have := N.num.room; omega); omega
      · simp [a1] at act
    · obtain ⟨-, -, -, -, a5, -⟩ := N.phase
      have := hf f d rfl; omega
  obtain ⟨j, r, y, h1, h2, h3, h4⟩ := rankL_val x.sl q (N.tot ▸ hq)
  have hj : j < p.K := by rw [← N.len]; exact (List.getElem?_eq_some_iff.1 h2).1
  have hj' : ab x.d p.K (ab x.d p.K j) = j := ab_ab hj
  have hl := ab_lt (d := x.d) hj
  have cy : ch x.d x.sl (ab x.d p.K j) = cnt i y := ch_get N.len hl (by rw [hj']; exact h2)
  have num := N.num.arrive hl (by omega)
  have capy : cnt i y + 1 ≤ C i := by
    have := num.cap hl; have := N.hb; have := z.cap i hi
    simp only [Function.update_self] at *; omega
  obtain ⟨o', ho', hb', hf'⟩ : ∃ o' : Option (ℕ × Bool), (∀ δ, kq (p.F i) p.K o.isSome δ x j = cq δ o') ∧ o'.isSome = decide (j = ab x.d p.K x.m ∧ x.g < p.F i) ∧ (∀ f d, o' = some (f, d) → f ≤ p.F i) := by
    by_cases c : j = ab x.d p.K x.m ∧ x.g < p.F i
    · exact ⟨some (x.g, x.d), fun δ => if_pos ⟨act, c⟩, by simp [c], fun f d h => by cases h; exact c.2.le⟩
    · exact ⟨none, fun δ => if_neg fun h => c h.2, by simp [c], fun f d h => by cases h⟩
  have ky := N.kids j y h2
  rw [ho' 0] at ky
  obtain ⟨i1, i2, i3, i4⟩ := ih ky hf' h3 capy (off + j * p.sz i)
  rw [hb'] at i1 i2 i3 i4
  have e : (into p v x q off).val = ({ x with c := x.c + 1, a := x.a + 1, sl := x.sl.set j (ins p v i (decide (j = ab x.d p.K x.m ∧ x.g < p.F i)) y r (off + j * p.sz i)).val.1 },
      (ins p v i (decide (j = ab x.d p.K x.m ∧ x.g < p.F i)) y r (off + j * p.sz i)).val.2) := by
    simp only [into, val_bind, FS_val, szS_val, h1]
    rw [atL_val _ _ _ _ _ _ _ h2]; rfl
  rw [e]
  generalize (ins p v i (decide (j = ab x.d p.K x.m ∧ x.g < p.F i)) y r (off + j * p.sz i)).val = w at i1 i2 i3 i4
  have hch : ch x.d (x.sl.set j w.1) = Function.update (ch x.d x.sl) (ab x.d p.K j) (ch x.d x.sl (ab x.d p.K j) + 1) := by
    conv_lhs => rw [← hj']
    rw [ch_set N.len hl, i2, cy]
  have room := N.num.room
  have e1 := S_upd (ch x.d x.sl) (ab x.d p.K j) (ch x.d x.sl (ab x.d p.K j) + 1) p.K
  have e2 := S_upd (ch x.d x.sl) (ab x.d p.K j) (ch x.d x.sl (ab x.d p.K j) + 1) (x.m + 1)
  rw [← hch] at e1 e2
  simp only [hl, if_true] at e1
  refine ⟨⟨by simp [N.len], ?_, by simp only [hch]; exact num, ha, N.hb, ?_, fun l u hu => ?_⟩, rfl, ?_, Does.kid (N.fits z hi) h2 i4⟩
  · have := tot_set N.len hj (y' := w.1) h2
    have := N.tot; simp only at *; omega
  · have ma : p.r * (x.a + 1) = p.r * x.a + p.r := Nat.mul_succ _ _
    rcases o with _ | ⟨f, d⟩
    · rcases N.phase with ⟨a1, a2, a3⟩ | ⟨a1, -⟩
      · refine .inl ⟨a1, by simp only; omega, ?_⟩
        simp only
        split_ifs at e2 <;> omega
      · simp [a1] at act
    · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := N.phase
      refine ⟨a1, a2, a3, ?_, by simp only; omega, a6⟩
      simp only
      have : ab x.d p.K j < x.m + 1 := by
        by_contra hh
        have := S_lt (c := ch x.d x.sl) hl; have := S_mono (ch x.d x.sl) (show x.m + 1 ≤ ab x.d p.K j by omega); omega
      simp only [this, if_true] at e2; omega
  · have ek : ∀ s : List (T i), ∀ δ, kq (p.F i) p.K o.isSome δ { x with c := x.c + 1, a := x.a + 1, sl := s } l = kq (p.F i) p.K o.isSome δ x l := fun s δ => rfl
    rw [ek]
    rcases set_get hu with ⟨rfl, rfl⟩ | ⟨n1, hu⟩
    · rw [ho']
      cases o' with
      | none => exact i1
      | some u => rw [← hb'] at i1; exact i1
    · have := N.kids l u hu
      unfold kq at this ⊢
      split_ifs at this ⊢
      · exact this.mono (Nat.zero_le _)
      · exact this
  · obtain ⟨A, B, m1, m2, m3, m4⟩ := recs_mid (fun w hw => by
      obtain ⟨l, hl⟩ := List.mem_iff_getElem?.1 hw
      exact (N.kids l w hl).length_recs) h2 h3 h4
    show (x.sl.set j w.1).flatMap (recs i) = _
    rw [m2, m1, i3, ← m3, insA_mid m4]

theorem ins_spec (z : Sizes p C τ) (hK : p.K = p.k + 2) (hk : 1 ≤ p.k) (v : ℤ) : ∀ {i : ℕ}, i ≤ p.h → ∀ {x : T i} {o : Option (ℕ × Bool)} {q : ℕ}, Inv p C τ i (cq 0 o) x →
    (∀ f d, o = some (f, d) → f ≤ p.F i) → q < cnt i x → cnt i x + 1 ≤ C i → ∀ off,
      let x' := (ins p v i o.isSome x q off).val
      Inv p C τ i (cq (if o.isSome then p.r else 0) o) x'.1 ∧ cnt i x'.1 = cnt i x + 1 ∧ recs i x'.1 = insA (recs i x) q v ∧ Does off (cells p i x) (cells p i x'.1) x'.2 := by
  intro i
  induction i with
  | zero =>
    intro _ x o q _ _ hq hc off
    have hc : List.length (α := ℤ) x + 1 ≤ p.P := le_trans hc z.page
    have hq : q < List.length (α := ℤ) x := hq
    have l : ∀ l : List ℤ, q < l.length → (insA l q v).length = l.length + 1 := fun l h => by simp [insA]; omega
    exact ⟨trivial, l x hq, rfl, pageS_does (by omega) (le_trans (le_of_eq (l x hq)) hc)⟩
  | succ i ih =>
    intro hi x o q h hf hq hc off
    have N := (inv_cq fun _ => rfl).1 h
    have hq : q < Nd.c x := hq
    have hc : Nd.c x + 1 ≤ C (i + 1) := hc
    obtain ⟨x0, e0, N0, act, k0⟩ : ∃ x0 : Nd (T i), (if (Nd.sw x || o.isSome) = true then x else (flip p x).val) = x0 ∧ Nod p C τ 0 o x0 ∧ (o.isSome = true ∨ x0.sw = true) ∧ Keeps p off x x0 [] := by
      by_cases c : (Nd.sw x || o.isSome) = true
      · exact ⟨x, if_pos c, N, by simpa [or_comm] using c, rfl, rfl, Does.refl _ _⟩
      · have c1 : Nd.sw x = false ∧ o = none := by simpa using c
        obtain ⟨rfl⟩ := c1.2
        obtain ⟨f1, f2, f3⟩ := flip_spec z (by omega) hi N c1.1 (by omega) off
        exact ⟨_, if_neg c, f1, .inr f2, f3⟩
    obtain ⟨r1, r2, r3, r4⟩ := into_spec z v hi (ih (by omega)) N0 act hf (k0.c ▸ hq) off
    rw [k0.recs] at r3
    have r4 := k0.does.trans r4
    simp only [ins_eq, e0]
    generalize (into p v x0 q off).val = w at r1 r2 r3 r4
    rcases o with _ | ⟨f, d⟩
    · obtain ⟨l1, l2⟩ := loop_spec z hK hk hi off p.r r1
      exact ⟨l1, l2.c.trans (r2.trans (congrArg (· + 1) k0.c)), l2.recs.trans r3, r4.trans l2.does⟩
    · exact ⟨r1, r2.trans (congrArg (· + 1) k0.c), r3, r4⟩

end RangeLIS.PaperText.Sweep
