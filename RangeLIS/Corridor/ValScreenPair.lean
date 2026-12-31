module

public import RangeLIS.Corridor.ValScreenGo
public import RangeLIS.Corridor.CertStmts
public import RangeLIS.Corridor.FrozenKer

/-!
# Asks for single pairs, and the certificate of one box

* `askOK_pair`, `IsNow.pair`, `IsOld.pair`: the ask `pairAsk x z` may be given, and its path is a best path from `x` to `z` with the score
  of the transfer.
* `missS_val`: the test whether two corridors miss each other.
* `Four`: the four corner paths of a box; `Four.apart`: if they miss each other, every pair of the box is feasible; `Four.const`: the
  certificate (`certStmt`) for one box.
-/

@[expose] public section

namespace RangeLIS.Corridor.Alg.V8

open Steps

variable {C : Type} {n : ℕ} {b : Block C} {v : View} {rev : Bool}

/-! ### Single pairs -/

/-- The ask for the pair `(x, z)`. -/
def pairAsk (x z : ℕ) : Ask := ⟨pairJob x z, x⟩

theorem mkJob_pair (S : Split) (x z : ℕ) : (mkJob S (pairReq x z)).val = pairJob x z := by
  simp [mkJob, pairReq, pairJob, mkSel]

theorem reqOK_pair {x z : ℕ} (h : x ≤ z) (hz : z ≤ n) : ReqOK n (pairReq x z) :=
  ⟨⟨le_rfl, le_rfl, h, h⟩, le_rfl, hz, rfl, rfl, le_rfl⟩

theorem askOK_pair (b : Block C) (rev : Bool) {x z : ℕ} (h : x ≤ z) (hz : z ≤ n) : AskOK n b rev (pairAsk x z) :=
  ⟨reqOK_pair h hz, le_rfl, le_rfl, (mkJob_pair _ x z).symm⟩

theorem pairAsk_le {x z x' z' : ℕ} (hx : x ≤ x') (hz : z ≤ z') : (pairAsk x z).Le (pairAsk x' z') := Or.inr ⟨hx, hz⟩

/-- The best weighted end of a single pair. -/
theorem gain_pair (F : ℕ → ℕ → ℤ) (u : Word) {x z : ℕ} (h : x ≤ z) : gain F (wt u (pairReq x z)) ⟨x, x, z, z⟩ x = F x z := by
  have h1 : wt u (pairReq x z) z = 0 := by simp [wt, pairReq, runAt, T_empty]
  change opt _ (max x z) z = _
  rw [max_eq_right h, opt_self, h1, add_zero]

/-- What the paths of a single pair satisfy; `A`, `P`: the transfers of the children and of the first children together. -/
theorem canon_pair (h1 : CanonOptStmt) {k : ℕ} {A P : ℕ → ℕ → ℕ → ℤ} (hk : 1 ≤ k) (hJ : ∀ t, 1 ≤ t → t ≤ k → Joins A t (P t)) (u : Word)
    {x z : ℕ} (h : x ≤ z) {p : ℕ → ℕ} (hp : Canon A k P (wt u (pairReq x z)) ⟨x, x, z, z⟩ p x) : IsOpt A k (P k) p x z := by
  obtain ⟨h2, h3, h4, _⟩ := h1 k A P _ ⟨x, x, z, z⟩ p x hk hJ ⟨le_rfl, le_rfl, h, h⟩ le_rfl hp
  dsimp only at h3 h4
  have e : p k = z := by omega
  rwa [e] at h2

/-- The four paths from the corners `(x0, z0)` and `(x1, z1)`: present `p`, `p'`, snapshot `q`, `q'`. -/
structure Four (n : ℕ) (v : View) (rev : Bool) (b : Box) (p : Pane) : Prop where
  now0 : IsNow n v rev (pairAsk b.x0 b.z0) p.now0
  now1 : IsNow n v rev (pairAsk b.x1 b.z1) p.now1
  old0 : IsOld n v rev (pairAsk b.x0 b.z0) p.old0
  old1 : IsOld n v rev (pairAsk b.x1 b.z1) p.old1

/-- Present minus snapshot. -/
def dif (n : ℕ) (v : View) (rev : Bool) (x z : ℕ) : ℤ := v.C n rev x z - v.C₀ n rev x z

theorem now_score {x z : ℕ} (h : x ≤ z) {p : Path} (hp : IsNow n v rev (pairAsk x z) p) : p.score = v.C n rev x z :=
  hp.2.2.trans (gain_pair _ _ h)

theorem old_score {x z : ℕ} (h : x ≤ z) {p : Path} (hp : IsOld n v rev (pairAsk x z) p) : p.score = v.C₀ n rev x z :=
  hp.2.2.trans (gain_pair _ _ h)

section
variable (h0 : FactsStmt) (h1 : CanonOptStmt) (F : Frame n b v) {q : Box} (hq : q.Good) {p : Pane} (H : Four n v rev q p)
include h0 h1 F hq H

/-- The four paths are best paths, and the paths from the first corner are not above those from the last one. -/
theorem Four.opt : (IsOpt (v.A n rev) v.k (v.C n rev) (bdF p.now0.bd) q.x0 q.z0 ∧ IsOpt (v.A n rev) v.k (v.C n rev) (bdF p.now1.bd) q.x1 q.z1) ∧
    (IsOpt (v.A₀ n rev) v.k (v.C₀ n rev) (bdF p.old0.bd) q.x0 q.z0 ∧
      IsOpt (v.A₀ n rev) v.k (v.C₀ n rev) (bdF p.old1.bd) q.x1 q.z1) ∧
    ∀ t ≤ v.k, bdF p.now0.bd t ≤ bdF p.now1.bd t ∧ bdF p.old0.bd t ≤ bdF p.old1.bd t := by
  obtain ⟨hk, hT, hJ, ⟨e, e₀⟩, _⟩ := h0 C n b v F rev
  obtain ⟨g1, g2, g3, g4⟩ := hq
  have hb : Box.Before ⟨q.x0, q.x0, q.z0, q.z0⟩ ⟨q.x1, q.x1, q.z1, q.z1⟩ := ⟨g1, g2⟩
  refine ⟨⟨e ▸ ?_, e ▸ ?_⟩, ⟨e₀ ▸ ?_, e₀ ▸ ?_⟩, fun t ht => ⟨?_, ?_⟩⟩
  · exact canon_pair h1 hk (fun t i1 i2 => (hJ t i1 i2).1) _ g3 H.now0.2.1
  · exact canon_pair h1 hk (fun t i1 i2 => (hJ t i1 i2).1) _ g4 H.now1.2.1
  · exact canon_pair h1 hk (fun t i1 i2 => (hJ t i1 i2).2) _ g3 H.old0.2.1
  · exact canon_pair h1 hk (fun t i1 i2 => (hJ t i1 i2).2) _ g4 H.old1.2.1
  · exact canonMonoStmt v.k (v.A n rev) (v.P n rev) _ _ ⟨q.x0, q.x0, q.z0, q.z0⟩ ⟨q.x1, q.x1, q.z1, q.z1⟩ _ _ q.x0 q.x1 hk (fun t _ => (hT t).1)
      (fun t i1 i2 => ⟨(hT t).2.2.1, (hJ t i1 i2).1⟩) ⟨le_rfl, le_rfl, g3, g3⟩ ⟨le_rfl, le_rfl, g4, g4⟩ (Or.inr hb)
      le_rfl le_rfl le_rfl le_rfl g1 H.now0.2.1 H.now1.2.1 t ht
  · exact canonMonoStmt v.k (v.A₀ n rev) (v.P₀ n rev) _ _ ⟨q.x0, q.x0, q.z0, q.z0⟩ ⟨q.x1, q.x1, q.z1, q.z1⟩ _ _ q.x0 q.x1 hk (fun t _ => (hT t).2.1)
      (fun t i1 i2 => ⟨(hT t).2.2.2, (hJ t i1 i2).2⟩) ⟨le_rfl, le_rfl, g3, g3⟩ ⟨le_rfl, le_rfl, g4, g4⟩ (Or.inr hb)
      le_rfl le_rfl le_rfl le_rfl g1 H.old0.2.1 H.old1.2.1 t ht

/-- The corridors miss each other at some boundary. -/
def Miss (v : View) (p : Pane) : Prop :=
  ∃ t ≤ v.k, min (bdF p.now1.bd t) (bdF p.old1.bd t) < max (bdF p.now0.bd t) (bdF p.old0.bd t)

theorem Four.apart (hm : Miss v p) : q.x1 ≤ q.z0 := by
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5⟩ := H.opt h0 h1 F hq
  exact apartStmt v.k q _ _ _ _ a1.1 a2.1 a3.1 a4.1 a5 hm

/-- **One box.** Certificates for both pairs of paths, equal differences at both corners, and, if the corridors miss each other, the same
difference at the two other corners. -/
theorem Four.const (f1 : Flat n v rev (p.now0.bd, p.now1.bd)) (f2 : Flat n v rev (p.old0.bd, p.old1.bd)) {c : ℤ}
    (c1 : p.now0.score - p.old0.score = c) (c2 : p.now1.score - p.old1.score = c)
    (c3 : Miss v p → dif n v rev q.x0 q.z1 = c ∧ dif n v rev q.x1 q.z0 = c) : Const (dif n v rev) q c := by
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5⟩ := H.opt h0 h1 F hq
  obtain ⟨hk, hT, hJ, ⟨e, e₀⟩, _⟩ := h0 C n b v F rev
  rw [now_score hq.2.2.1 H.now0, old_score hq.2.2.1 H.old0] at c1
  rw [now_score hq.2.2.2 H.now1, old_score hq.2.2.2 H.old1] at c2
  have hJ' := hJ v.k hk le_rfl
  rw [e, e₀] at hJ'
  refine certStmt v.k (v.A n rev) (v.A₀ n rev) (v.C n rev) (v.C₀ n rev) q _ _ _ _ c (fun t _ => ⟨(hT t).1, (hT t).2.1⟩) hJ'.1 hJ'.2 hq
    a1 a2 a3 a4 a5 (fun t ht => ⟨f1 t ht, f2 t ht⟩) c1 c2 ?_
  by_cases hm : Miss v p
  · exact Or.inr (c3 hm)
  · refine Or.inl fun t ht => ?_
    by_contra hlt
    exact hm ⟨t, ht, not_le.1 hlt⟩

end

/-! ### Do the corridors miss each other? -/

theorem bdF_cons_succ (a : ℕ) (l : List ℕ) (t : ℕ) : bdF (a :: l) (t + 1) = bdF l t := by simp [bdF]

theorem missS_val : ∀ (m : ℕ) (p p' q q' : List ℕ), p.length = m → p'.length = m → q.length = m → q'.length = m →
    ((missS p p' q q').val = true ↔ ∃ t < m, min (bdF p' t) (bdF q' t) < max (bdF p t) (bdF q t))
  | 0, p, _, _, _, h, _, _, _ => by
    obtain rfl := List.eq_nil_of_length_eq_zero h
    simp [missS]
  | m + 1, p, p', q, q', h1, h2, h3, h4 => by
    obtain ⟨a, l, rfl⟩ := List.exists_cons_of_length_eq_add_one h1
    obtain ⟨a', l', rfl⟩ := List.exists_cons_of_length_eq_add_one h2
    obtain ⟨c, r, rfl⟩ := List.exists_cons_of_length_eq_add_one h3
    obtain ⟨c', r', rfl⟩ := List.exists_cons_of_length_eq_add_one h4
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h1 h2 h3 h4
    have ih := missS_val m l l' r r' h1 h2 h3 h4
    simp only [missS, val_bind, val_ite, val_pure]
    split_ifs with h
    · exact iff_of_true rfl ⟨0, Nat.succ_pos _, h⟩
    · rw [ih]
      constructor
      · rintro ⟨t, ht, h'⟩
        exact ⟨t + 1, by omega, by simpa only [bdF_cons_succ] using h'⟩
      · rintro ⟨t, ht, h'⟩
        obtain _ | t := t
        · exact absurd h' h
        · exact ⟨t, by omega, by simpa only [bdF_cons_succ] using h'⟩

/-- Stage 3 is needed for this pane. -/
def missB (p : Pane) : Bool := (missS p.now0.bd p.now1.bd p.old0.bd p.old1.bd).val

theorem Four.missB {q : Box} {p : Pane} (H : Four n v rev q p) : missB p = true ↔ Miss v p := by
  unfold V8.missB
  rw [missS_val (v.k + 1) _ _ _ _ H.now0.1 H.now1.1 H.old0.1 H.old1.1]
  exact ⟨fun ⟨t, h, h'⟩ => ⟨t, Nat.lt_succ_iff.1 h, h'⟩, fun ⟨t, h, h'⟩ => ⟨t, Nat.lt_succ_iff.2 h, h'⟩⟩

end RangeLIS.Corridor.Alg.V8
