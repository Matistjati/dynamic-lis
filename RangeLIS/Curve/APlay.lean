import RangeLIS.Curve.AOut

/-!
# The run of the logs (T4)

**Paper:** `lem:regions`.

The composition gives the terms of the new generations (`mk s`, one list for each clock reading), the logs give the regions.  `play`: after `m` events the state satisfies the invariant, and it holds exactly the generations given until then, each under its number.  `play_old`: "what a state said stays true in the next ones".
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Logs

open RangeLIS.PaperText.Below (Ev)
open WaveLIS (Point)

variable {n N S Qs K m : ℕ} {fx : Fix} {Q : ℕ → List Point} {v : ℕ → ℕ × Ev} {vs : List (ℕ × Ev)} {mk : ℕ → List Gen}

/-- All generations until the clock reading `m`. -/
def upTo (mk : ℕ → List Gen) (m : ℕ) : List Gen := (List.range (m + 1)).flatMap mk

theorem range_cut {s m : ℕ} (h : s ≤ m) : ∃ C, List.range (m + 1) = List.range s ++ s :: C := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  refine ⟨(List.range r).map fun i => s + (i + 1), ?_⟩
  rw [show s + r + 1 = s + (r + 1) by omega, List.range_add, List.range_succ_eq_map, List.map_cons, List.map_map]; rfl

theorem upTo_succ (m : ℕ) : upTo mk (m + 1) = upTo mk m ++ mk (m + 1) := by
  unfold upTo; rw [List.range_succ (n := m + 1), List.flatMap_append]; simp

theorem upTo_pre {s m : ℕ} (h : s ≤ m) : ∃ C, upTo mk m = upTo mk s ++ C := by
  induction m, h using Nat.le_induction with
  | base => exact ⟨[], (List.append_nil _).symm⟩
  | succ m _ ih => obtain ⟨C, e⟩ := ih; exact ⟨C ++ mk (m + 1), by rw [upTo_succ, e, List.append_assoc]⟩

/-- A numbered list: the first part is numbered. -/
theorem num_pre {α : Type} {φ : α → ℕ} {A C : List α} (h : (A ++ C).map φ = List.range (A ++ C).length) : A.map φ = List.range A.length := by
  have := congrArg (List.take A.length) h
  rw [List.map_append, List.take_left' (by rw [List.length_map]), List.take_range, List.length_append, min_eq_left (Nat.le_add_right _ _)] at this
  exact this

theorem num_get {α : Type} {φ : α → ℕ} {L : List α} (h : L.map φ = List.range L.length) {i : ℕ} (hi : i < L.length) : φ L[i] = i := by
  have : (L.map φ)[i]'(by rw [List.length_map]; exact hi) = (List.range L.length)[i]'(by rw [List.length_range]; exact hi) := by simp only [h]
  rw [List.getElem_map, List.getElem_range] at this; exact this

variable {P : ℕ → List Plan}

theorem named_mono {s : ℕ} (h : Comp.Named S K mk P m) (hs : s ≤ m) : Comp.Named S K mk P s where
  fits t ht := h.fits t (ht.trans hs)
  names := by
    obtain ⟨C, e⟩ := upTo_pre (mk := mk) hs
    have := h.names
    change (upTo mk m).map Gen.name = List.range (upTo mk m).length at this
    rw [e] at this; exact num_pre this
  terms := by
    obtain ⟨C, e⟩ := upTo_pre (mk := mk) hs
    have := h.terms
    change ((upTo mk m).flatMap Gen.terms).map Term.name = List.range ((upTo mk m).flatMap Gen.terms).length at this
    rw [e, List.flatMap_append] at this; exact num_pre this

/-- **The new generations** are those of the regions, with the next numbers. -/
theorem born_of {s : ℕ} (h : Comp.Named S K mk P m) (hs : s ≤ m) : Born K s ((List.range s).flatMap mk).length (P s) (mk s) where
  len := (h.fits s hs).length_eq
  each i h1 h2 := by
    have f := (h.fits s hs).get h1 h2
    refine ⟨f.1, f.2.1, ?_⟩
    obtain ⟨C, e⟩ := range_cut hs
    have nm := h.names
    change ((List.range (m + 1)).flatMap mk).map Gen.name = List.range ((List.range (m + 1)).flatMap mk).length at nm
    rw [e, List.flatMap_append, List.flatMap_cons] at nm
    have l : ((List.range s).flatMap mk).length + i < ((List.range s).flatMap mk ++ (mk s ++ C.flatMap mk)).length := by rw [List.length_append, List.length_append]; omega
    have g := num_get nm l
    rw [List.getElem_append_right (Nat.le_add_right _ _)] at g
    simp only [Nat.add_sub_cancel_left] at g
    rw [List.getElem_append_left h2] at g; exact g

/-! ### The run -/

theorem at_succ {s : ℕ} (hv : vs[s]? = some (v s)) : logTool.at fx (Q 0) vs mk (s + 1) = (putT (mk (s + 1)) (eventT fx (v s).1 (v s).2 (logTool.at fx (Q 0) vs mk s)).val.1).val := by
  rw [LogTool.at, hv]; rfl

theorem out_at {s : ℕ} (hv : vs[s]? = some (v s)) : logTool.out fx (Q 0) vs mk s = (eventT fx (v s).1 (v s).2 (logTool.at fx (Q 0) vs mk s)).val.2 := by
  unfold LogTool.out; rw [hv]; rfl

theorem plans_at (L : Live n N fx Q v) (hS : fx.N.S = S) {s : ℕ} (hs : s < N) (hv : vs[s]? = some (v s)) (I : Inv n S Qs K fx Q v s (logTool.at fx (Q 0) vs mk s)) :
    logTool.plans fx (Q 0) vs mk (s + 1) = (eventT fx (v s).1 (v s).2 (logTool.at fx (Q 0) vs mk s)).val.1.wait := by
  rw [LogTool.plans, out_at hv]; exact (out_spec L hs I hS).2.2.1

/-- **The state after `m` events.** -/
theorem play (L : Live n N fx Q v) (hS : 1 ≤ S ∧ fx.N.S = S) (hQ : 1 ≤ Qs) (hq : Qs = S / (256 * fx.b ^ 6)) (hv : ∀ s < N, vs[s]? = some (v s)) : ∀ m ≤ N, Comp.Named S K mk (logTool.plans fx (Q 0) vs mk) m →
    let X : LogSt := logTool.at fx (Q 0) vs mk m
    Inv n S Qs K fx Q v m X ∧ X.gens.size = (upTo mk m).length ∧ ∀ i (h : i < (upTo mk m).length), genOf X.gens i = (upTo mk m)[i]
  | 0, _, nm => by
    have b := born_of nm le_rfl
    have e : upTo mk 0 = mk 0 := by unfold upTo; simp
    obtain ⟨a, c, d⟩ := inv_start (K := K) L hS hQ hq (E := mk 0) b
    simp only [e]
    exact ⟨a, c, d⟩
  | s + 1, hm, nm => by
    obtain ⟨a, c, d⟩ := play L hS hQ hq hv s (by omega) (named_mono nm (Nat.le_succ s))
    have b := born_of nm le_rfl
    rw [plans_at L hS.2 hm (hv s hm) a, show ((List.range (s + 1)).flatMap mk).length = _ from c.symm] at b
    obtain ⟨a', _, d', c', e'⟩ := inv_step L hm a hS hQ b
    intro X
    have hX : X = _ := at_succ (hv s hm)
    rw [hX]
    refine ⟨a', by rw [c', upTo_succ, List.length_append, ← c], fun i h => ?_⟩
    simp only [upTo_succ]
    by_cases q : i < (upTo mk s).length
    · rw [List.getElem_append_left q, d' i (by rw [c]; exact q)]; exact d i q
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 q)
      have hj : j < (mk (s + 1)).length := by rw [upTo_succ, List.length_append] at h; omega
      rw [List.getElem_append_right (Nat.le_add_right _ _)]
      simp only [Nat.add_sub_cancel_left]
      have k := e' j hj
      rw [c] at k; exact k

/-- **What a state said stays true.** -/
theorem play_old (L : Live n N fx Q v) (hS : 1 ≤ S ∧ fx.N.S = S) (hQ : 1 ≤ Qs) (hq : Qs = S / (256 * fx.b ^ 6)) (hv : ∀ s < N, vs[s]? = some (v s)) {m' : ℕ} (h : m' ≤ m) (hm : m ≤ N) (nm : Comp.Named S K mk (logTool.plans fx (Q 0) vs mk) m) :
    ∀ s ≤ m', LogSt.V (logTool.at fx (Q 0) vs mk m') s = LogSt.V (logTool.at fx (Q 0) vs mk m) s := by
  induction m, h using Nat.le_induction with
  | base => exact fun _ _ => rfl
  | succ m h ih =>
    intro s hs
    have nm' := named_mono nm (Nat.le_succ m)
    obtain ⟨a, c, _⟩ := play L hS hQ hq hv m (by omega) nm'
    have b := born_of nm le_rfl
    rw [plans_at L hS.2 hm (hv m hm) a, show ((List.range (m + 1)).flatMap mk).length = _ from c.symm] at b
    obtain ⟨_, t, d', _, _⟩ := inv_step L hm a hS hQ b
    rw [ih (by omega) nm' s hs, at_succ (hv m hm)]
    unfold LogSt.V
    rw [t s (hs.trans h)]
    exact List.map_congr_left fun i hi => (d' i ((a.fits s (hs.trans h)).2.2 i hi)).symm

/-- **The generations born at `m`.** -/
theorem play_new (L : Live n N fx Q v) (hS : 1 ≤ S ∧ fx.N.S = S) (hQ : 1 ≤ Qs) (hq : Qs = S / (256 * fx.b ^ 6)) (hv : ∀ s < N, vs[s]? = some (v s)) (hm : m ≤ N) (nm : Comp.Named S K mk (logTool.plans fx (Q 0) vs mk) m) (g : Gen) :
    g ∈ LogSt.V (logTool.at fx (Q 0) vs mk m) m ∧ g.birth = m ↔ g ∈ mk m := by
  obtain ⟨I, z, d⟩ := play L hS hQ hq hv m hm nm
  have bi : ∀ s ≤ m, ∀ g ∈ mk s, g.birth = s := fun s hs g hg => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
    exact ((born_of nm hs).each i (by rw [(born_of nm hs).len]; exact hi) hi).1.2
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h1
    have l := (I.fits m le_rfl).2.2 i hi
    rw [z] at l
    rw [d i l] at h2 ⊢
    obtain ⟨s, hs, hg⟩ := List.mem_flatMap.1 (List.getElem_mem l : (upTo mk m)[i] ∈ upTo mk m)
    have hs' : s ≤ m := by have := List.mem_range.1 hs; omega
    have := bi s hs' _ hg
    have q : mk m = mk s := congrArg mk (h2.symm.trans this)
    rw [q]; exact hg
  · intro hg
    have b := bi m le_rfl g hg
    refine ⟨?_, b⟩
    have hu : g ∈ upTo mk m := List.mem_flatMap.2 ⟨m, List.mem_range.2 (Nat.lt_succ_self m), hg⟩
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem hu
    have hi' : i < (logTool.at fx (Q 0) vs mk m : LogSt).gens.size := by rw [z]; exact hi
    have r1 := Array.getElem?_eq_getElem hi'
    have r2 := genOf_some r1
    rw [d i hi, e] at r2
    rw [r2]
    refine (I.mem_V le_rfl r1).2 ?_
    rcases (I.logs i _ r1).2 with ⟨_, _, c⟩ | ⟨w, a, _⟩
    · exact (c m le_rfl).2 (by rw [← r2, b])
    · have := a.dates; rw [← r2] at this; omega

end RangeLIS.Curve.Ind.Logs
