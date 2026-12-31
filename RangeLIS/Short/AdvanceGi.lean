import RangeLIS.Short.AdvanceLast
import RangeLIS.Short.LegView

/-!
# Short proof: lem:group-intervals for one name

**Paper:** `lem:advance`: "by lem:group-intervals with one name and all ends".  `IntervalsOk gi`: the program `gi` does what lem:group-intervals says.  `gi_ok`: then it answers the one question of each step, for `≲ k` and the length of the given runs.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Curve hiding Term Place wide
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L)
open RangeLIS.BelowHalf.Store (Splits)

/-- **lem:group-intervals** for the program `gi` (`lem_group_intervalsT`, for the versions of this desk). -/
def IntervalsOk (gi : Intervals) : Prop := ∀ b a : ℕ, ∃ a', ∀ (n κ cφ cρ : ℕ) (C : Calc) (W : Truth) (K : Desk AVer) (X : Parts) (u D : ℕ) (src : ℕ → List PaperText.Below.Pt), At b n (L n ^ a) κ cφ cρ C W K X u D src →
    ∀ f, 1 ≤ f → f ≤ C.t → 1 ≤ (C.I.own W u D).length → ∀ qs : List Quest, (∀ q ∈ qs, q.Ok C W (X.group f) D f u) → qs.Pairwise Quest.Before → qs.length ≤ n ^ 2 →
      let r := gi (stationOf n C W K X u D f) qs
      List.Forall₂ (fun q P => Runs (fun z => C.F D f q.i z - C.F u f q.i z) q.z₁ q.z₂ P) qs r.val ∧ (r.val.map List.length).sum ≤ qs.length + 6 * (C.I.own W u D).length ∧
        r.cost ≤ L n ^ a' * groupN κ cφ cρ (qs.length + (qs.map fun q => q.runs.length).sum) (C.I.own W u D).length (C.evts W u D f)

/-- The question about one name and all ends. -/
theorem quest_all {C : Calc} {W : Truth} {G : GView} {u D f : ℕ} {i : ℤ} {A : List Piece} (h1 : C.fst (f - 1) ≤ i) (h2 : i ≤ C.i₁) (de : C.I.d ≤ C.I.e) (hA : Splits (C.gap u D (f - 1) i) C.I.e C.I.d A) : (⟨i, C.I.d, C.I.e, none, none, A⟩ : Quest).Ok C W G D f u where
  range := ⟨⟨h1, h2⟩, le_rfl, de, le_rfl⟩
  lo := fun r h => by simp at h
  up := fun r h => by simp at h
  runs := hA
  most := fun j τ ls _ _ _ => by
    refine le_trans (le_of_eq (congrArg (4 * ·) (List.countP_eq_zero.2 fun x _ => ?_))) (Nat.zero_le _)
    simp [loUse, upUse]

/-- **One question.**  `E`: the exponent of the desk. -/
theorem gi_ok {gi : Intervals} (hgi : IntervalsOk gi) (b a E : ℕ) (hE : a ≤ E) : ∃ lam, ∀ (s : ASt) (C : Calc) (W : Truth) (u D : ℕ) (X : Parts) (src : ℕ → List PaperText.Below.Pt), W.Ok b → 2 ^ 64 ≤ W.n → C.Ok W D → C.I.D₀ ≤ u ∧ u ≤ D → C.t ≤ W.n → C.i₁ - C.fst C.t ≤ W.n →
    1 ≤ (C.I.own W u D).length → s.Size C → (s.desk X.group).Good C W u (L W.n ^ E) X.group → X.Good C W u D (L W.n ^ a) (L W.n ^ a) (L W.n ^ a) (L W.n ^ a) True src → GiOk gi (L W.n ^ lam) W.n s C W u D X := by
  obtain ⟨a', h⟩ := hgi b E
  refine ⟨a' + 2 * a + 1, fun s C W u D X src hW hn ok hd ht hi hk sz ds pt f i A f1 f2 i1 i2 hA => ?_⟩
  have L6 := Text.six_le W.n
  have o1 : 1 ≤ L W.n ^ a := Nat.one_le_pow _ _ (by omega)
  have up : L W.n ^ a ≤ L W.n ^ E := Text.pow_mono _ hE
  have pt' : X.Good C W u D (L W.n ^ E) (L W.n ^ a) (L W.n ^ a) (L W.n ^ a) False src :=
    ⟨fun f a b => ((pt.group f a b).larger up le_rfl le_rfl le_rfl).open_, fun f a => ((pt.enter f a).larger up le_rfl le_rfl le_rfl).open_⟩
  have A0 : At b W.n (L W.n ^ E) (L W.n ^ a) (L W.n ^ a) (L W.n ^ a) C W (s.desk X.group) X u D src := ⟨⟨hW, rfl, hn⟩, ok, hd, ⟨ht, hi, o1⟩, ds, pt'⟩
  have de : C.I.d ≤ C.I.e := ok.place.1.labels.2.1
  have es : s.station W.n (C.I.own W u D).length X f = stationOf W.n C W (s.desk X.group) X u D f := by unfold ASt.station stationOf; rw [sz.same.1, sz.same.2]
  obtain ⟨r1, r2, r3⟩ := h W.n _ _ _ C W _ X u D src A0 f f1 f2 hk [⟨i, C.I.d, C.I.e, none, none, A⟩] (fun q hq => by rw [List.mem_singleton.1 hq]; exact quest_all i1 i2 de hA) (List.pairwise_singleton _ _)
    (by simp only [List.length_singleton]; exact Nat.one_le_pow _ _ (by omega))
  have ev := Grp.evts_le A0 ⟨f1, f2⟩
  intro R
  have eR : R = gi (stationOf W.n C W (s.desk X.group) X u D f) [⟨i, C.I.d, C.I.e, none, none, A⟩] := by rw [← es]
  rw [← eR] at r1 r2 r3
  clear_value R
  obtain ⟨Q, l', q1, q2, q3⟩ := List.forall₂_cons_left_iff.1 r1
  cases q2
  rw [q3] at r2 ⊢
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_singleton, add_zero] at r2 r3
  refine ⟨Q, rfl, q1.1, by omega, r3.trans ?_⟩
  set k := (C.I.own W u D).length
  set w := L W.n ^ a with ew
  set v := C.evts W u D f
  have eL : L W.n ^ (a' + 2 * a + 1) = L W.n ^ a' * (w * w * L W.n) := by rw [ew]; ring
  rw [eL, mul_assoc]
  refine Nat.mul_le_mul_left _ ?_
  unfold groupN
  have m1 : w * v ≤ w * k := Nat.mul_le_mul_left _ ev
  have m2 : w * (1 + (1 + A.length) + k + w * v) ≤ w * (3 * (k + A.length) + w * k) := Nat.mul_le_mul_left _ (by omega)
  have ww : w ≤ w * w := Nat.le_mul_of_pos_left _ o1
  have m3 : w * k ≤ w * w * (k + A.length) := Nat.mul_le_mul ww (by omega)
  have m4 : w * (3 * (k + A.length)) ≤ w * w * (3 * (k + A.length)) := Nat.mul_le_mul_right _ ww
  have m5 : w * (w * k) ≤ w * w * (k + A.length) := by rw [← mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)
  have m6 : w * (1 + (1 + A.length) + k + w * v) + w * v ≤ w * (3 * (k + A.length)) + w * (w * k) + w * k := by
    rw [← mul_add w (3 * (k + A.length))]; exact Nat.add_le_add m2 m1
  calc _ ≤ w * (3 * (k + A.length)) + w * (w * k) + w * k := m6
    _ ≤ w * w * (k + A.length) * 5 := by
      have : w * w * (3 * (k + A.length)) = w * w * (k + A.length) * 3 := by ring
      omega
    _ ≤ w * w * (k + A.length) * L W.n := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

end RangeLIS.Short
