import RangeLIS.PaperText.SweepIns

/-!
# The start, the array, and the position of a record: right answers
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Sweep
open Steps Gap

variable {p : Par} {C τ : ℕ → ℕ}

/-! ### The array -/

theorem foldB_val {β : Type} (f : β → List (Option ℤ) → Steps (List (Option ℤ))) (g : β → List (Option ℤ)) (h : ∀ y acc, (f y acc).val = g y ++ acc) : ∀ (l : List β) (acc : List (Option ℤ)), (foldB f l acc).val = l.flatMap g ++ acc
  | [], acc => rfl
  | y :: l, acc => by simp [foldB, h, foldB_val f g h l acc]

theorem cellsS_val : ∀ {i : ℕ} (x : T i) (acc : List (Option ℤ)), (cellsS p i x acc).val = cells p i x ++ acc := by
  intro i
  induction i with
  | zero =>
    have : ∀ (l : List ℤ) acc, (cellsS p 0 l acc).val = page p.P l ++ acc := fun l acc => by simp [cellsS, page]
    exact this
  | succ i ih => exact fun x acc => foldB_val _ _ ih (Nd.sl x) acc

theorem vals_app (a b : List (Option ℤ)) : vals (a ++ b) = vals a ++ vals b := by simp [vals]

theorem vals_somes (l : List ℤ) : vals (l.map some) = l := by simp [vals]

theorem vals_cells : ∀ {i : ℕ} (x : T i), vals (cells p i x) = recs i x := by
  intro i
  induction i with
  | zero =>
    have : ∀ l : List ℤ, vals (page p.P l) = l := fun l => by
      rw [page, vals_app, vals_somes]; simp [vals]
    exact this
  | succ i ih =>
    intro x
    show vals ((Nd.sl x).flatMap (cells p i)) = (Nd.sl x).flatMap (recs i)
    induction Nd.sl x with
    | nil => rfl
    | cons y l h => rw [List.flatMap_cons, List.flatMap_cons, vals_app, ih, h]

/-! ### The position of a record -/

theorem pos_val {i : ℕ} (x : T (i + 1)) (q off : ℕ) {j r : ℕ} (h : (rankL (Nd.sl x) q).val = (j, r)) {y : T i} (hy : (Nd.sl x)[j]? = some y) :
    (pos p (i + 1) x q off).val = (pos p i y r (off + j * p.sz i)).val := by
  obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 hy
  have e : (Nd.sl x).drop j = y :: (Nd.sl x).drop (j + 1) := by rw [← h2]; exact List.drop_eq_getElem_cons h1
  simp only [pos, val_bind, szS_val, h, val_dropL, e]

/-- In front of the position of the record number `q` are the first `q` records. -/
theorem pos_spec : ∀ {i : ℕ} {u : Q} {x : T i} {q : ℕ}, Inv p C τ i u x → Fits p i x → q < cnt i x → ∀ off, ∃ s v, (pos p i x q off).val = off + s ∧ vals ((cells p i x).take s) = (recs i x).take q ∧
    (cells p i x)[s]? = some (some v) ∧ (recs i x)[q]? = some v := by
  intro i
  induction i with
  | zero =>
    intro u x q _ _ hq off
    have key : ∀ l : List ℤ, q < l.length → ∃ v, vals ((page p.P l).take q) = l.take q ∧ (page p.P l)[q]? = some (some v) ∧ l[q]? = some v := fun l h => by
      refine ⟨l[q], ?_, ?_, List.getElem?_eq_getElem h⟩
      · rw [page, List.take_append_of_le_length (by simp; omega), ← List.map_take, vals_somes]
      · rw [page, List.getElem?_append_left (by simpa using h), List.getElem?_map, List.getElem?_eq_getElem h]; rfl
    obtain ⟨v, k1, k2, k3⟩ := key x hq
    exact ⟨q, v, rfl, k1, k2, k3⟩
  | succ i ih =>
    intro u x q h hf hq off
    have N := (inv_succ _ x).1 h
    obtain ⟨j, r, y, h1, h2, h3, h4⟩ := rankL_val (Nd.sl x) q (N.tot ▸ hq)
    obtain ⟨X, Y, e, hX, -⟩ := split_at h2
    have fy : Fits p i y := hf.2 y (List.mem_iff_getElem?.2 ⟨j, h2⟩)
    obtain ⟨s, v, s1, s2, s3, s4⟩ := ih (N.kids j y h2) fy h3 (off + j * p.sz i)
    have lX : (X.flatMap (cells p i)).length = j * p.sz i := by rw [← hX]; exact cells_flat fun y h => hf.2 y (e ▸ List.mem_append_left _ h)
    have sl : s < (cells p i y).length := (List.getElem?_eq_some_iff.1 s3).1
    have rl : r < (recs i y).length := (List.getElem?_eq_some_iff.1 s4).1
    have ec : cells p (i + 1) x = X.flatMap (cells p i) ++ cells p i y ++ Y.flatMap (cells p i) := by
      show (Nd.sl x).flatMap (cells p i) = _
      rw [e]; simp
    have er : recs (i + 1) x = X.flatMap (recs i) ++ recs i y ++ Y.flatMap (recs i) := by
      show (Nd.sl x).flatMap (recs i) = _
      rw [e]; simp
    have vX : vals (X.flatMap (cells p i)) = X.flatMap (recs i) := by
      clear e hX lX ec er
      induction X with
      | nil => rfl
      | cons w l hh => rw [List.flatMap_cons, List.flatMap_cons, vals_app, vals_cells, hh]
    have lr : (X.flatMap (recs i)).length + r = q := by
      have : (Nd.sl x).take j = X := by rw [e, ← hX]; simp
      rw [← h4, this, List.length_flatMap, Sweep.tot]
      congr 2
      refine List.map_congr_left fun w hw => ?_
      obtain ⟨l, hl⟩ := List.mem_iff_getElem?.1 (show w ∈ Nd.sl x from e ▸ List.mem_append_left _ hw)
      exact (N.kids l w hl).length_recs
    refine ⟨j * p.sz i + s, v, by rw [pos_val x q off h1 h2, s1, Nat.add_assoc], ?_, ?_, ?_⟩
    · rw [ec, er, ← lX, ← lr, List.append_assoc, List.append_assoc, List.take_length_add_append, List.take_length_add_append, vals_app, vX,
        List.take_append_of_le_length sl.le, List.take_append_of_le_length rl.le, s2]
    · rw [ec, ← lX, List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_append_left sl, s3]
    · rw [er, ← lr, List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_append_left rl, s4]

/-! ### The start -/

theorem mk_spec (hK : 3 ≤ p.K) : ∀ i : ℕ, Inv p C τ i none (mk p i).val ∧ cnt i (mk p i).val = 0 := by
  intro i
  induction i with
  | zero => exact ⟨trivial, rfl⟩
  | succ i ih =>
    have ex : (mk p (i + 1)).val = (⟨0, false, false, 0, 0, 0, 0, List.replicate p.K (mk p i).val⟩ : Nd (T i)) := by simp only [mk, val_bind, val_replicateL]; rfl
    have t0 : tot (List.replicate p.K (mk p i).val) = 0 := by simp [tot, ih.2]
    have s0 : S (ch false (List.replicate p.K (mk p i).val)) p.K = 0 := (S_tot (by simp) false).trans t0
    rw [ex]
    refine ⟨⟨by simp, t0.symm, Num.empty hK s0, Nat.zero_le _, Nat.zero_le _, .inr ⟨rfl, ?_⟩, fun l y hy => ?_⟩, rfl⟩
    · have := S_mono (ch false (List.replicate p.K (mk p i).val)) (show 0 + 1 ≤ p.K by omega)
      simp only [s0] at this ⊢; omega
    · have e : kq (p.F i) p.K (none : Option (ℕ × Bool)).isSome 0 (⟨0, false, false, 0, 0, 0, 0, List.replicate p.K (mk p i).val⟩ : Nd (T i)) l = none := if_neg (by simp)
      rw [e, List.eq_of_mem_replicate (List.mem_iff_getElem?.2 ⟨l, hy⟩)]; exact ih.1

theorem puts_spec (z : Sizes p C τ) (hK : p.K = p.k + 2) (hk : 1 ≤ p.k) {i : ℕ} (hi : i ≤ p.h) : ∀ (zs : List ℤ) {f : ℕ} {x : T i}, Inv p C τ i (some (0, f, false)) x → cnt i x = f → f + zs.length ≤ p.F i →
    Inv p C τ i (some (0, f + zs.length, false)) (puts p zs x).val ∧ cnt i (puts p zs x).val = f + zs.length ∧ recs i (puts p zs x).val = zs.reverse ++ recs i x
  | [], f, x, h, hc, _ => ⟨h, hc, rfl⟩
  | v :: zs, f, x, h, hc, hf => by
    rw [List.length_cons] at hf ⊢
    have := z.le i hi
    obtain ⟨a1, a2, a3, -⟩ := put_spec z hK hk false v hi (h.mono (Nat.zero_le 1)) (by omega) (by omega) 0
    obtain ⟨b1, b2, b3⟩ := puts_spec z hK hk hi zs a1 (a2.trans (congrArg (· + 1) hc)) (by omega)
    have e : f + 1 + zs.length = f + (zs.length + 1) := by omega
    rw [e] at b1 b2
    refine ⟨b1, b2, b3.trans ?_⟩
    rw [a3]; simp [ext]

/-- **The start.** -/
theorem build_spec (z : Sizes p C τ) (hK : p.K = p.k + 2) (hk : 1 ≤ p.k) (zs : List ℤ) (hl : zs.length ≤ p.F p.h) :
    Inv p C τ p.h none (build p zs).val ∧ cnt p.h (build p zs).val = zs.length ∧ recs p.h (build p zs).val = zs := by
  obtain ⟨m1, m2⟩ := mk_spec (p := p) (C := C) (τ := τ) (by omega) p.h
  obtain ⟨f1, f2, f3, -⟩ := fresh_spec z (by omega) false le_rfl m1 m2
  obtain ⟨a1, a2, a3⟩ := puts_spec z hK hk le_rfl zs.reverse f1 f2 (by simpa using hl)
  have e : (build p zs).val = (puts p zs.reverse (fresh p false p.h (mk p p.h).val).val).val := by simp only [build, val_bind, revT_val, List.append_nil]
  rw [e]
  exact ⟨a1.opened, by simpa using a2, by simpa [f3] using a3⟩

end RangeLIS.PaperText.Sweep
