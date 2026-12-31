import RangeLIS.PaperText.SweepPut

/-!
# A record is replaced or goes away (`sub`): a deletion, an assignment, and the taking of a source
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Sweep
open Steps Gap

variable {p : Par} {C τ : ℕ → ℕ}

theorem rankL_val {i : ℕ} : ∀ (l : List (T i)) (q : ℕ), q < tot l → ∃ j r y, (rankL l q).val = (j, r) ∧ l[j]? = some y ∧ r < cnt i y ∧ tot (l.take j) + r = q
  | [], q, h => by simp [tot] at h
  | y :: l, q, h => by
    by_cases c : q < cnt i y
    · exact ⟨0, q, y, by simp [rankL, cntS_val, c], rfl, c, by simp [tot]⟩
    · have e : tot (y :: l) = cnt i y + tot l := by simp [tot]
      obtain ⟨j, r, w, h1, h2, h3, h4⟩ := rankL_val l (q - cnt i y) (by omega)
      refine ⟨j + 1, r, w, by simp [rankL, cntS_val, c, h1], by simpa using h2, h3, ?_⟩
      have : tot (List.take (j + 1) (y :: l)) = cnt i y + tot (l.take j) := by simp [tot]
      omega

theorem sub_val (o : Option ℤ) {i : ℕ} (x : T (i + 1)) (q off : ℕ) {j r : ℕ} (h : (rankL (Nd.sl x) q).val = (j, r)) {y : T i} (hy : (Nd.sl x)[j]? = some y) :
    (sub p o (i + 1) x q off).val = (({ x with c := if o.isNone then Nd.c x - 1 else Nd.c x, sl := (Nd.sl x).set j (sub p o i y r (off + j * p.sz i)).val.1 } : Nd (T i)), (sub p o i y r (off + j * p.sz i)).val.2) := by
  simp only [sub, val_bind, szS_val, h]
  rw [atL_val _ _ _ _ _ _ _ hy]; rfl

/-- Records of children, replaced in the child number `j`. -/
theorem recs_mid {i : ℕ} {l : List (T i)} {j r q : ℕ} {y : T i} (hn : ∀ w ∈ l, (recs i w).length = cnt i w) (hy : l[j]? = some y) (hr : r < cnt i y) (hq : tot (l.take j) + r = q) :
    ∃ A B : List ℤ, l.flatMap (recs i) = A ++ recs i y ++ B ∧ (∀ y', (l.set j y').flatMap (recs i) = A ++ recs i y' ++ B) ∧ A.length + r = q ∧ r < (recs i y).length := by
  obtain ⟨X, Y, e, hX, hs⟩ := split_at hy
  refine ⟨X.flatMap (recs i), Y.flatMap (recs i), by rw [e]; simp, fun y' => by rw [hs]; simp, ?_, ?_⟩
  · have : l.take j = X := by rw [e, ← hX]; simp
    rw [← hq, this, List.length_flatMap, tot]
    congr 2
    exact List.map_congr_left fun w hw => hn w (e ▸ List.mem_append_left _ hw)
  · rw [hn y (List.mem_iff_getElem?.2 ⟨j, hy⟩)]; exact hr

def repl (l : List ℤ) (q : ℕ) (o : Option ℤ) : List ℤ := l.take q ++ o.toList ++ l.drop (q + 1)

theorem repl_mid {A L B : List ℤ} {r : ℕ} (hr : r < L.length) (o : Option ℤ) : repl (A ++ L ++ B) (A.length + r) o = A ++ repl L r o ++ B := by
  have e1 : (A ++ L ++ B).take (A.length + r) = A ++ L.take r := by
    rw [List.append_assoc, List.take_length_add_append, List.take_append_of_le_length (by omega)]
  have e2 : (A ++ L ++ B).drop (A.length + r + 1) = L.drop (r + 1) ++ B := by
    rw [List.append_assoc, Nat.add_assoc, List.drop_length_add_append, List.drop_append_of_le_length (by omega)]
  rw [repl, e1, e2]; simp [repl]

theorem sub_spec (z : Sizes p C τ) (o : Option ℤ) : ∀ {i : ℕ} {x : T i} {u : Q} {q : ℕ}, i ≤ p.h → Inv p C τ i u x → q < cnt i x → cnt i x ≤ C i → ∀ off,
    let x' := (sub p o i x q off).val
    Inv p C τ i u x'.1 ∧ cnt i x'.1 = cnt i x - (if o.isNone then 1 else 0) ∧ recs i x'.1 = repl (recs i x) q o ∧ (recs i x)[q]? = some x'.2.1 ∧ Does off (cells p i x) (cells p i x'.1) x'.2.2 := by
  intro i
  induction i with
  | zero =>
    intro x u q _ _ hq hc off
    have hc : List.length (α := ℤ) x ≤ p.P := le_trans hc z.page
    have hq : q < List.length (α := ℤ) x := hq
    have key : ∀ l : List ℤ, q < l.length → l.length ≤ p.P → ∃ y, l[q]? = some y ∧ (sub p o 0 l q off).val = ((repl l q o : List ℤ), y, (pageS p.P off (repl l q o)).val) ∧ (repl l q o).length = l.length - (if o.isNone then 1 else 0) := by
      intro l h1 h2
      refine ⟨l[q], List.getElem?_eq_getElem h1, ?_, ?_⟩
      · have : l.drop q = l[q] :: l.drop (q + 1) := List.drop_eq_getElem_cons h1
        simp only [sub, val_bind, val_takeL, val_dropL, this]
        simp [repl]; rfl
      · cases o <;> simp [repl] <;> omega
    obtain ⟨y, k1, k2, k3⟩ := key x hq hc
    simp only [k2]
    exact ⟨trivial, k3, rfl, k1, pageS_does hc (by omega)⟩
  | succ i ih =>
    intro x u q hi h hq hc off
    have N := (inv_succ _ x).1 h
    have hi' : i < p.h := by omega
    obtain ⟨j, r, y, h1, h2, h3, h4⟩ := rankL_val (Nd.sl x) q (N.tot ▸ hq)
    have hj : j < p.K := by rw [← N.len]; exact (List.getElem?_eq_some_iff.1 h2).1
    obtain ⟨i1, i2, i3, i4, i5⟩ := ih (by omega) (N.kids j y h2) h3 (N.kid_cap z hi' h2) (off + j * p.sz i)
    simp only [sub_val o x q off h1 h2]
    generalize (sub p o i y r (off + j * p.sz i)).val = w at i1 i2 i3 i4 i5
    have hj' : ab x.d p.K (ab x.d p.K j) = j := ab_ab hj
    have cy : ch (Nd.d x) (Nd.sl x) (ab x.d p.K j) = cnt i y := ch_get N.len (ab_lt hj) (by rw [hj']; exact h2)
    have hch : ch (Nd.d x) ((Nd.sl x).set j w.1) = Function.update (ch (Nd.d x) (Nd.sl x)) (ab x.d p.K j) (cnt i w.1) := by
      conv_lhs => rw [← hj']
      exact ch_set N.len (ab_lt hj) _
    have num : Num p.K (p.F i) (ch (Nd.d x) ((Nd.sl x).set j w.1)) x.m x.g x.a x.b := by
      rw [hch, i2, ← cy]
      cases o with
      | none => exact N.num.delete (by omega)
      | some v => simpa using N.num
    have le : ∀ t, t ≤ p.K → S (ch (Nd.d x) (Nd.sl x)) p.K + S (ch (Nd.d x) ((Nd.sl x).set j w.1)) t ≥ S (ch (Nd.d x) ((Nd.sl x).set j w.1)) p.K + S (ch (Nd.d x) (Nd.sl x)) t := fun t ht => by
      have e1 := S_upd (ch (Nd.d x) (Nd.sl x)) (ab x.d p.K j) (cnt i w.1) t
      have e2 := S_upd (ch (Nd.d x) (Nd.sl x)) (ab x.d p.K j) (cnt i w.1) p.K
      rw [hch]
      have := ab_lt (d := x.d) hj
      rw [cy] at e1 e2
      split_ifs at e1 e2 <;> omega
    have l1 := le (x.m + 1) (by have := N.num.room; omega)
    have mo := S_mono (ch (Nd.d x) ((Nd.sl x).set j w.1)) (show x.m + 1 ≤ p.K by have := N.num.room; omega)
    have T := tot_set N.len hj (y' := w.1) h2
    have hcy : cnt i y ≤ tot (Nd.sl x) := by rw [← S_tot N.len x.d, ← cy]; have := S_lt (c := ch (Nd.d x) (Nd.sl x)) (ab_lt (d := x.d) hj); omega
    have ht := N.tot
    obtain ⟨A, B, m1, m2, m3, m4⟩ := recs_mid (fun w hw => by
      obtain ⟨l, hl⟩ := List.mem_iff_getElem?.1 hw
      exact (N.kids l w hl).length_recs) h2 h3 h4
    refine ⟨(inv_succ _ _).2 ⟨by simp [N.len], ?_, num, N.ha, N.hb, ?_, fun l v hv => ?_⟩, ?_, ?_, ?_, ?_⟩
    · cases o with
      | none => simp only [Option.isNone_none, if_true] at *; omega
      | some v => simp at *; omega
    · have ph := N.phase
      rcases hu : rest u with _ | ⟨f, d⟩
      · rw [hu] at ph
        rcases ph with ⟨a1, a2, a3⟩ | ⟨a1, a2⟩
        · exact .inl ⟨a1, a2, by simp only at *; omega⟩
        · exact .inr ⟨a1, by simp only at *; omega⟩
      · rw [hu] at ph
        obtain ⟨a1, a2, a3, a4, a5, a6⟩ := ph
        exact ⟨a1, a2, a3, by simp only at *; omega, a5, a6⟩
    · simp only [List.getElem?_set] at hv
      by_cases ql : j = l
      · subst ql
        rw [if_pos rfl, if_pos (by rw [N.len]; exact hj), Option.some.injEq] at hv
        subst hv; exact i1
      · rw [if_neg ql] at hv; exact N.kids l v hv
    · show (if o.isNone then Nd.c x - 1 else Nd.c x) = Nd.c x - _
      cases o <;> simp
    · show ((Nd.sl x).set j w.1).flatMap (recs i) = repl ((Nd.sl x).flatMap (recs i)) q o
      rw [m2, m1, i3, ← m3, repl_mid m4]
    · show ((Nd.sl x).flatMap (recs i))[q]? = _
      rw [m1, ← m3, List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_append_left m4, i4]
    · exact Does.kid (fun u hu => by
        obtain ⟨l, hl⟩ := List.mem_iff_getElem?.1 hu
        exact (N.kids l u hl).fits z (by omega) (N.kid_cap z hi' hl)) h2 i5

end RangeLIS.PaperText.Sweep
