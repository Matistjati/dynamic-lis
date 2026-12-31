import RangeLIS.Curve.QHFlank
import RangeLIS.Curve.OScript
import RangeLIS.Curve.BLogSpec

/-!
# The event log of a leg

**Paper:** `lem:row-screen`, `cor:row-long`.

`Good.slots`: `F.evs.between u t` lists the slots of the events of the span in `(u, t]`, for `≲ 1` each: what P6 calls the event log.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind

open RangeLIS.PaperText.Below (Ev)
open Steps

variable {W : Truth} {I : Place} {a b c D u t : ℕ}

theorem Place.dated_split (h : a ≤ b) : ∀ {c}, b ≤ c → I.dated W a c = I.dated W a b ++ I.dated W b c := by
  intro c hc
  induction c, hc using Nat.le_induction with
  | base => rw [Place.dated_birth, List.append_nil]
  | succ c hc ih => rw [Place.dated_succ I (h.trans hc), Place.dated_succ I hc, ih, List.append_assoc]

theorem Place.dated_own (h : a ≤ b) (h0 : I.D₀ ≤ a) : (I.dated W a b).map Prod.snd = I.own W a b := by
  induction b, h using Nat.le_induction with
  | base =>
    have e := Place.loc_add (W := W) (I := I) h0 le_rfl
    rw [Place.dated_birth]; exact (List.eq_nil_of_length_eq_zero (by omega)).symm
  | succ b hb ih => rw [Place.dated_succ I hb, List.map_append, ih, Place.own_split hb (Nat.le_succ b)]; simp

theorem Place.dated_mem {x : ℕ × Ev} (h : x ∈ I.dated W a b) : a < x.1 ∧ x.1 ≤ b := by
  obtain ⟨D, h1, h2⟩ := List.mem_flatMap.1 h
  obtain ⟨v, -, rfl⟩ := List.mem_map.1 h2
  have := List.mem_range'_1.1 h1
  exact ⟨by show a < D; omega, by show D ≤ b; omega⟩

end RangeLIS.Curve.Ind

namespace RangeLIS.Curve.Little.Log

open Steps

variable {α : Type} {L : Log α}

/-- **The versions after the date `u` and up to `s`**, if the versions `1 …` have the dates and values `X`. -/
theorem between_spec {n : ℕ} {date : ℕ → ℕ} {ver : ℕ → α} (H : L.Is n date ver) {A B C : List (ℕ × α)} (hX : (List.range' 1 L.size).map (fun j => (date j, ver j)) = A ++ (B ++ C)) {u s : ℕ} (hu : date 0 ≤ u) (us : u ≤ s)
    (hA : ∀ x ∈ A, x.1 ≤ u) (hB : ∀ x ∈ B, u < x.1 ∧ x.1 ≤ s) (hC : ∀ x ∈ C, s < x.1) :
    (L.between u s).val = B.map Prod.snd ∧ (L.between u s).cost ≤ (4 * price.1.unit n 0 + 1) * (B.length + 1) := by
  obtain ⟨-, P⟩ := price.2 α n
  obtain ⟨-, get, find⟩ := P L date ver H
  have len : L.size = A.length + (B.length + C.length) := by
    have := congrArg List.length hX
    simpa using this
  have at_ : ∀ (j : ℕ) (hj : j < L.size), (A ++ (B ++ C))[j]? = some (date (j + 1), ver (j + 1)) := fun j hj => by
    rw [← hX, List.getElem?_map, List.getElem?_range' (by omega)]
    simp [Nat.add_comm]
  have key : ∀ (t m : ℕ), date 0 ≤ t → m ≤ L.size → (∀ i, i < m → date (i + 1) ≤ t) → (m < L.size → t < date (m + 1)) → (L.find t).val = m := fun t m h0 hm h1 h2 => by
    rw [(find t h0).1.2.2]
    refine Nat.findGreatest_eq_iff.2 ⟨hm, fun h => ?_, fun j j1 j2 j3 => ?_⟩
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
      exact h1 i (Nat.lt_succ_self i)
    · have := h2 (by omega)
      exact absurd (this.trans_le (H.mono.monotone (by omega : m + 1 ≤ j))) (not_lt.2 j3)
  have pick : ∀ {j : ℕ} {x : ℕ × α}, (A ++ (B ++ C))[j]? = some x → j < L.size → date (j + 1) = x.1 := fun e hj => by
    rw [at_ _ hj] at e; cases e; rfl
  have fu : (L.find u).val = A.length := key u _ hu (by omega) (fun i hi => by
    have e : (A ++ (B ++ C))[i]? = some A[i] := by rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
    rw [pick e (by omega)]; exact hA _ (List.getElem_mem hi)) fun h => by
    have hm : A.length < (A ++ (B ++ C)).length := by simp only [List.length_append]; omega
    have e : (A ++ (B ++ C))[A.length]? = some (A ++ (B ++ C))[A.length] := List.getElem?_eq_getElem hm
    rw [pick e h]
    have mem : (A ++ (B ++ C))[A.length] ∈ B ++ C := by rw [List.getElem_append_right le_rfl]; exact List.getElem_mem _
    rcases List.mem_append.1 mem with q | q
    · exact (hB _ q).1
    · exact us.trans_lt (hC _ q)
  have fs : (L.find s).val = A.length + B.length := key s _ (hu.trans us) (by omega) (fun i hi => by
    have hm : i < (A ++ B).length := by rw [List.length_append]; exact hi
    have e : (A ++ (B ++ C))[i]? = some (A ++ B)[i] := by rw [← List.append_assoc, List.getElem?_append_left hm, List.getElem?_eq_getElem hm]
    rw [pick e (by omega)]
    rcases List.mem_append.1 (List.getElem_mem hm) with q | q
    · exact (hA _ q).trans us
    · exact (hB _ q).2) fun h => by
    have hm : A.length + B.length < (A ++ (B ++ C)).length := by simp only [List.length_append]; omega
    have e : (A ++ (B ++ C))[A.length + B.length]? = some (A ++ (B ++ C))[A.length + B.length] := List.getElem?_eq_getElem hm
    rw [pick e h]
    have mem : (A ++ (B ++ C))[A.length + B.length] ∈ C := by simp only [← List.append_assoc]; rw [List.getElem_append_right (by rw [List.length_append])]; exact List.getElem_mem _
    exact hC _ mem
  obtain ⟨g1, g2⟩ := seg_spec get B.length (A.length + 1) (by omega)
  constructor
  · simp only [between, val_bind, fu, fs, Nat.add_sub_cancel_left]
    rw [g1]
    refine List.ext_getElem? fun i => ?_
    by_cases hi : i < B.length
    · have e : (A ++ (B ++ C))[A.length + i]? = some B[i] := by rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
      rw [at_ _ (by omega)] at e
      rw [List.getElem?_map, List.getElem?_map, List.getElem?_range' hi, List.getElem?_eq_getElem hi, ← Option.some.inj e]
      simp only [Option.map_some, Option.some.injEq]
      exact congrArg ver (by omega)
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  · simp only [between, cost_bind, fu, fs, Nat.add_sub_cancel_left]
    have c1 := (find u hu).2
    have c2 := (find s (hu.trans us)).2
    have : price.1.unit n 0 ≤ price.1.unit n 0 * (B.length + 1) := Nat.le_mul_of_pos_right _ (by omega)
    nlinarith

end RangeLIS.Curve.Little.Log

namespace RangeLIS.Curve.Ind.Tall

variable {A : Maker} {Z : Spec A} {W : Truth} {p : Par} {k : ℕ × ℕ} {κ₀ B fan D : ℕ} {F : Flank A} {tms : ℕ → ℕ}

/-- **The event log.** -/
theorem Flank.Good.slots (h : F.Good Z W p k κ₀ B fan tms D) {u t : ℕ} (h1 : F.J.D₀ ≤ u) (h2 : u ≤ t) (h3 : t ≤ D) :
    (F.evs.between u t).val = (F.J.own W u t).map (fun v => v.c.1) ∧ (F.evs.between u t).cost ≤ (4 * Little.Log.price.1.unit W.n 0 + 1) * ((F.J.own W u t).length + 1) := by
  obtain ⟨day, slot, H, h0, e⟩ := h.evs
  rw [Place.dated_split h1 (h2.trans h3), Place.dated_split h2 h3, List.map_append, List.map_append] at e
  have m : ∀ {a b : ℕ} {x : ℕ × ℤ}, x ∈ (F.J.dated W a b).map (fun v => (v.1, v.2.c.1)) → a < x.1 ∧ x.1 ≤ b := fun hx => by
    obtain ⟨y, y1, rfl⟩ := List.mem_map.1 hx
    exact Place.dated_mem y1
  obtain ⟨r1, r2⟩ := Little.Log.between_spec H e (by rw [h0]; exact h1) h2 (fun x hx => (m hx).2) (fun x hx => m hx) fun x hx => (m hx).1
  have o := Place.dated_own (W := W) (I := F.J) h2 h1
  constructor
  · rw [r1, ← o, List.map_map, List.map_map]; rfl
  · rw [List.length_map] at r2
    rwa [← o, List.length_map]

end RangeLIS.Curve.Ind.Tall
