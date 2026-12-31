import RangeLIS.PaperText.SweepSizes
import RangeLIS.PaperText.XGapSet

/-!
# Lists in the array of the sweeps: programs and right answers

**Paper:** `lem:sweeps`.  A list of at most `n` places, each with an integer or empty; the operations and their meaning are those of cor:indel (`XGap.Edit`, `Edit.after`), and so are the codes: a record is the code of a content, a position of the array is `cell` of what the tree has there, so an empty place and a position without a record are both empty.  The record number 0 is the one "in front of all others"; the place `i` is the record `i + 1`.

`SHolds n xs G`: the state `G` holds the list `xs`.  `editW_spec`, `rangeW_spec`, `startW_spec`: the contract.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Sweep
open Steps Gap
open RangeLIS.PaperText.XGap (Edit code decode cell readM vals_cell decode_codes decode_code)

structure SwSt where
  p : Par
  n : ℕ
  len : ℕ
  t : T p.h

/-- **One operation**: the new state, and the assignments, in order. -/
def editW (G : SwSt) : Edit → Steps (SwSt × Moves)
  | .ins i c => do
    tick
    if G.len < G.n ∧ i ≤ G.len then
      let r ← ins G.p (code c) G.p.h false G.t i 0
      return (⟨G.p, G.n, G.len + 1, r.1⟩, r.2)
    else return (G, [])
  | .del i => do
    tick
    if i < G.len then
      let r ← sub G.p none G.p.h G.t (i + 1) 0
      return (⟨G.p, G.n, G.len - 1, r.1⟩, r.2.2)
    else return (G, [])
  | .set i c => do
    tick
    if i < G.len then
      let r ← sub G.p (some (code c)) G.p.h G.t (i + 1) 0
      return (⟨G.p, G.n, G.len, r.1⟩, r.2.2)
    else return (G, [])

/-- The positions from that of the place `l` to that of the place `r`. -/
def rangeW (G : SwSt) (l r : ℕ) : Steps (Option (ℕ × ℕ)) := do
  tick
  if l ≤ r ∧ l < G.len then
    let u ← pos G.p G.p.h G.t (l + 1) 0
    let v ← pos G.p G.p.h G.t (min r (G.len - 1) + 1) 0
    return some (u, v)
  else return none

def startW (n : ℕ) (xs : List (Option ℤ)) : Steps SwSt := do
  tick
  let p ← parS n
  let zs ← mapL code xs
  let m ← lenL xs
  let t ← build p (code none :: zs)
  return ⟨p, n, m, t⟩

/-- All positions, for the preprocessing of the structure for arrays. -/
def arrW (G : SwSt) : Steps (List (Option ℤ)) := do
  tick
  let a ← cellsS G.p G.p.h G.t []
  mapL cell a

/-- The number of positions of the array. -/
def sizeW (n : ℕ) : ℕ := (parS n).val.sz (parS n).val.h

structure SHolds (n : ℕ) (xs : List (Option ℤ)) (G : SwSt) : Prop where
  par : G.p = (parS n).val
  cap : G.n = n
  len : G.len = xs.length
  le : xs.length ≤ n
  inv : Inv G.p (capC G.p) (capT G.p) G.p.h none G.t
  recs : recs G.p.h G.t = code none :: xs.map code

def cellsOf (G : SwSt) : List (Option ℤ) := (cells G.p G.p.h G.t).map cell

variable {n : ℕ} {xs : List (Option ℤ)} {G : SwSt}

namespace SHolds

theorem nice (h : SHolds n xs G) : ∃ l, Nice n l G.p := by obtain ⟨l, hl, -⟩ := parS_spec n; exact ⟨l, h.par ▸ hl⟩

theorem cnt (h : SHolds n xs G) : cnt G.p.h G.t = xs.length + 1 := by rw [← h.inv.length_recs, h.recs]; simp

theorem sizes (h : SHolds n xs G) : Sizes G.p (capC G.p) (capT G.p) ∧ n + 1 ≤ capC G.p G.p.h ∧ n + 1 ≤ G.p.F G.p.h ∧ G.p.K = G.p.k + 2 ∧ 1 ≤ G.p.k := by
  obtain ⟨l, N⟩ := h.nice
  exact ⟨N.sizes, N.top.2 ▸ N.top.1, N.top.1, rfl, by have := N.k; omega⟩

theorem fits (h : SHolds n xs G) : Fits G.p G.p.h G.t := by
  obtain ⟨z, a, -⟩ := h.sizes
  exact h.inv.fits z le_rfl (by have := h.cnt; have := h.le; omega)

theorem length_cells (h : SHolds n xs G) : (cellsOf G).length = sizeW n := by
  rw [cellsOf, List.length_map, h.fits.length, h.par]; rfl

theorem vals_cells (h : SHolds n xs G) : vals (cellsOf G) = vals xs := by
  rw [cellsOf, vals_cell, Sweep.vals_cells, h.recs, ← decode_codes]
  exact List.filterMap_cons_none (decode_code none)

end SHolds

theorem Does.start {A A' : List (Option ℤ)} {ws : Moves} (h : Does 0 A A' ws) : opsApply (A.map cell) (ws.map readM) = A'.map cell := by
  have h1 := h.2.1 [] [] rfl
  simp only [List.nil_append, List.append_nil] at h1
  have : ∀ (ws : Moves) (S : List (Option ℤ)), opsApply (S.map cell) (ws.map readM) = (opsApply S ws).map cell := by
    intro ws
    induction ws with
    | nil => intro S; rfl
    | cons m ws ih =>
      intro S
      have := ih (S.set m.1 m.2)
      rw [List.map_set] at this
      exact this
  rw [this, h1]

theorem insertIdx_split {α : Type} (a : α) : ∀ (l : List α) (i : ℕ), i ≤ l.length → l.insertIdx i a = l.take i ++ a :: l.drop i
  | _, 0, _ => by simp
  | [], i + 1, h => by simp at h
  | y :: l, i + 1, h => by simpa using insertIdx_split a l i (by simpa using h)

/-- **One operation.** -/
theorem editW_spec (h : SHolds n xs G) (e : Edit) : let R := (editW G e).val
    SHolds n (e.after n xs) R.1 ∧ opsApply (cellsOf G) (R.2.map readM) = cellsOf R.1 ∧ ∀ m ∈ R.2, m.1 < sizeW n := by
  obtain ⟨z, a1, a2, a3, a4⟩ := h.sizes
  have hc := h.cnt
  have hle := h.le
  have hlen := h.len
  have hn := h.cap
  have lc : (cells G.p G.p.h G.t).length = sizeW n := by rw [← h.length_cells, cellsOf, List.length_map]
  have at' : ∀ {A' : List (Option ℤ)} {ws : Moves}, Does 0 (cells G.p G.p.h G.t) A' ws → ∀ m ∈ ws, m.1 < sizeW n := fun d m hm => by have := (d.2.2 m hm).2; omega
  cases e with
  | ins i c =>
    by_cases q : G.len < G.n ∧ i ≤ G.len
    · obtain ⟨i1, i2, i3, i4⟩ := ins_spec z a3 a4 (code c) le_rfl (o := none) (q := i) h.inv (fun _ _ h => by cases h) (by omega) (by omega) 0
      have e : (editW G (.ins i c)).val = (⟨G.p, G.n, G.len + 1, (ins G.p (code c) G.p.h false G.t i 0).val.1⟩, (ins G.p (code c) G.p.h false G.t i 0).val.2) := by
        simp only [editW, val_bind, if_pos q]; rfl
      have af : (Edit.ins i c).after n xs = xs.insertIdx i c := if_pos (by omega)
      have il : i ≤ xs.length := by omega
      have ex : (xs.insertIdx i c).map code = (xs.map code).take i ++ code c :: (xs.map code).drop i := by
        rw [insertIdx_split c xs i il]; simp [List.map_take, List.map_drop]
      simp only [e, af]
      refine ⟨⟨h.par, h.cap, ?_, ?_, i1, ?_⟩, i4.start, at' i4⟩
      · rw [List.length_insertIdx_of_le_length il]; exact congrArg (· + 1) h.len
      · rw [List.length_insertIdx_of_le_length il]; omega
      · refine i3.trans ?_
        rw [h.recs, ex]; simp [insA]
    · have e : (editW G (.ins i c)).val = (G, []) := by simp only [editW, val_bind, if_neg q]; rfl
      have af : (Edit.ins i c).after n xs = xs := by
        simp only [Edit.after]
        split_ifs with hh
        · exact List.insertIdx_of_length_lt (by omega)
        · rfl
      simp only [e, af]; exact ⟨h, rfl, fun _ h => by cases h⟩
  | del i =>
    by_cases q : i < G.len
    · obtain ⟨i1, i2, i3, -, i5⟩ := sub_spec z none le_rfl h.inv (q := i + 1) (by omega) (by omega) 0
      have e : (editW G (.del i)).val = (⟨G.p, G.n, G.len - 1, (sub G.p none G.p.h G.t (i + 1) 0).val.1⟩, (sub G.p none G.p.h G.t (i + 1) 0).val.2.2) := by
        simp only [editW, val_bind, if_pos q]; rfl
      have il : i < xs.length := by omega
      simp only [e]
      refine ⟨⟨h.par, h.cap, ?_, ?_, i1, ?_⟩, i5.start, at' i5⟩
      · show G.len - 1 = (xs.eraseIdx i).length
        rw [List.length_eraseIdx_of_lt il]; omega
      · show (xs.eraseIdx i).length ≤ n
        rw [List.length_eraseIdx_of_lt il]; omega
      · refine i3.trans ?_
        show _ = _ :: (xs.eraseIdx i).map code
        rw [h.recs, List.eraseIdx_eq_take_drop_succ]; simp [repl, List.map_take, List.map_drop]
    · have e : (editW G (.del i)).val = (G, []) := by simp only [editW, val_bind, if_neg q]; rfl
      have af : (Edit.del i).after n xs = xs := List.eraseIdx_of_length_le (by omega)
      simp only [e, af]; exact ⟨h, rfl, fun _ h => by cases h⟩
  | set i c =>
    by_cases q : i < G.len
    · obtain ⟨i1, i2, i3, -, i5⟩ := sub_spec z (some (code c)) le_rfl h.inv (q := i + 1) (by omega) (by omega) 0
      have e : (editW G (.set i c)).val = (⟨G.p, G.n, G.len, (sub G.p (some (code c)) G.p.h G.t (i + 1) 0).val.1⟩, (sub G.p (some (code c)) G.p.h G.t (i + 1) 0).val.2.2) := by
        simp only [editW, val_bind, if_pos q]; rfl
      have il : i < xs.length := by omega
      simp only [e]
      refine ⟨⟨h.par, h.cap, ?_, ?_, i1, ?_⟩, i5.start, at' i5⟩
      · exact h.len.trans (List.length_set ..).symm
      · exact (List.length_set ..).trans_le hle
      · refine i3.trans ?_
        show _ = _ :: (xs.set i c).map code
        rw [h.recs, List.set_eq_take_append_cons_drop, if_pos il]; simp [repl, List.map_take, List.map_drop]
    · have e : (editW G (.set i c)).val = (G, []) := by simp only [editW, val_bind, if_neg q]; rfl
      have af : (Edit.set i c).after n xs = xs := List.set_eq_of_length_le (by omega)
      simp only [e, af]; exact ⟨h, rfl, fun _ h => by cases h⟩

/-- **The start.** -/
theorem startW_spec (hx : xs.length ≤ n) : SHolds n xs (startW n xs).val ∧ (arrW (startW n xs).val).val = cellsOf (startW n xs).val := by
  obtain ⟨l, N, -⟩ := parS_spec n
  obtain ⟨b1, b2, b3⟩ := build_spec N.sizes rfl (by have := N.k; omega) (code none :: xs.map code) (by have := N.top.1; simp; omega)
  exact ⟨⟨rfl, rfl, rfl, hx, b1, b3⟩, by simp only [arrW, val_bind, val_mapL, cellsS_val, List.append_nil]; rfl⟩

end RangeLIS.PaperText.Sweep
