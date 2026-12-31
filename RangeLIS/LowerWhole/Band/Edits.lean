module

public import RangeLIS.LowerWhole.Band.Size

/-!
# Whole-array lower bound, combinatorial core 17: how much changes

`edit_vector`, `edit_marker`, `edit_row`: a new vector, line or row changes at most `A·Z`, `1` and
`2Z·|p_j − p_j'|` entries of the array. `arr_split`: the array as left list, centre, right list
and sentinel.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole
open Site

def streamEnd (Z m cap p : ℤ) (f : ℤ → ℤ → ℤ) :=
  (ints 1 Z).flatMap (fun z =>
    (ints 1 m).map (fun i => if i ≤ p then f z i else cap))

theorem edit_end {Z : ℤ} (hz : 1 ≤ Z) (m cap p q : ℤ) (f : ℤ → ℤ → ℤ) :
    Patch (streamEnd Z m cap p f) (streamEnd Z m cap q f) (Z*(max p q-min p q)) := by
  have he := len_pos (show 0 ≤ Z by omega)
  conv => arg 3; rw [← he]
  apply Patch.flat
  intro z _
  let c := fun i : ℤ => decide (min p q < i ∧ i ≤ max p q)
  have size : (((ints 1 m).filter c).length : ℤ) ≤ max p q-min p q := by
    have h : (ints 1 m).filter c ⊆ ints (min p q+1) (max p q) := by
      intro i hi
      have := of_decide_eq_true (List.mem_filter.mp hi).2
      exact mem_ints.mpr (by omega)
    have := ((ord_ints 1 m).nodup.filter c).length_le_of_subset h
    have := len_ints (show min p q+1 ≤ max p q+1 by omega)
    omega
  apply Patch.weaken _ size
  apply Patch.charged
  intro i hi
  simp only [c, decide_eq_true_eq] at hi
  split_ifs <;> first | rfl | omega

namespace Data
variable (d : Data)

def leftKeys (z i : ℤ) := d.key (L z i)
def rightKeys (z i : ℤ) := d.key (R z i)
def leftArr := streamEnd d.Z d.capacity d.cap (d.price 0) d.leftKeys
def rightArr := streamEnd d.Z d.capacity d.cap (d.price 0) d.rightKeys
def bodyArr (a : ℤ) := (d.body a).map (fun u => d.key (K u))
def gateBins (a : ℤ) := (ints 1 d.Z).reverse.filter fun z =>
    decide (proper a z ∧ 2+a ≤ z ∧ z ≤ 2*d.w+a*(2*d.C-1))
def stageArr (a : ℤ) := (d.gateBins a).map
    (fun z => d.num z (d.high a z)) ++ d.bodyArr a
def restArr := (ints 1 d.A).flatMap d.stageArr
def center := d.num (2*d.ell) 0 :: (d.bodyArr 0 ++ d.restArr)

theorem arr_split : d.array = d.leftArr ++ d.center ++ d.rightArr ++ [d.cap] := by
  simp only [array, raw, ends, core, tail, rest, stage, gates, List.map_append,
    List.map_cons, List.map_flatMap, List.map_map, Function.comp_def, emit, used,
    ite_true, decide_eq_true_eq, key, gateOn, high, bit, line, zero_mul, mul_zero, add_zero]
  rfl

theorem len_gateBins (a : ℤ) : ((d.gateBins a).length : ℤ) ≤ d.Z := by
  apply le_trans _ d.len_bins.le
  exact Int.ofNat_le.mpr (List.length_filter_le _ _)

end Data

namespace Block
variable (b : Block) (v v' : Vector) {j j' ℓ ℓ' : ℤ}

def bins := 2*b.w+(b.A+1)*(2*b.C+1)

theorem edit_vector (hj : b.row j) (hl : b.group ℓ) :
    Patch (b.data v hj hl).array (b.data v' hj hl).array (b.A*b.bins) := by
  let d := b.data v hj hl
  let d' := b.data v' hj hl
  have he : ((ints 1 d.A).length : ℤ) = d.A := len_pos (by have := d.Ap; omega)
  have hh : Patch d.restArr d'.restArr (d.A*d.Z) := by
    conv => arg 3; rw [← he]
    apply Patch.flat
    intro a _
    have g := (Patch.mapped (fun z => d.num z (d.high a z))
      (fun z => d'.num z (d'.high a z)) (d.gateBins a)).weaken (d.len_gateBins a)
    have h := g.append (Patch.same (d.bodyArr a))
    rw [add_zero] at h
    exact h
  have h := (((Patch.same d.leftArr).append
    (Patch.keep (d.num (2*d.ell) 0) ((Patch.same (d.bodyArr 0)).append hh))).append
    (Patch.same d.rightArr)).append (Patch.same [d.cap])
  simp only [zero_add, add_zero] at h
  rw [Data.arr_split, Data.arr_split]
  exact h

theorem edit_marker (hj : b.row j) (hl : b.group ℓ) (hl' : b.group ℓ') :
    Patch (b.data v hj hl).array (b.data v hj hl').array 1 := by
  let d := b.data v hj hl
  have h := (((Patch.same d.leftArr).append
    (Patch.edit (d.num (2*ℓ) 0) (d.num (2*ℓ') 0)
      (Patch.same (d.bodyArr 0 ++ d.restArr)))).append
    (Patch.same d.rightArr)).append (Patch.same [d.cap])
  simp only [zero_add, add_zero] at h
  rw [Data.arr_split, Data.arr_split]
  exact h

theorem edit_row (hj : b.row j) (hj' : b.row j') (hl : b.group ℓ) :
    Patch (b.data v hj hl).array (b.data v hj' hl).array
      (2*b.bins*(max (8*j+4) (8*j'+4)-min (8*j+4) (8*j'+4))) := by
  let d := b.data v hj hl
  let d' := b.data v hj' hl
  have h1 := edit_end d.zp d.capacity d.cap (d.price 0) (d'.price 0) d.leftKeys
  have h2 := edit_end d.zp d.capacity d.cap (d.price 0) (d'.price 0) d.rightKeys
  have h := ((h1.append (Patch.same d.center)).append h2).append (Patch.same [d.cap])
  rw [Data.arr_split, Data.arr_split]
  refine h.weaken ?_
  change b.bins*_+0+b.bins*_+0 ≤ _
  simp only [d, d', Data.price, data, add_zero]
  exact le_of_eq (by ring)

end Block
end RangeLIS.Lower.Whole
