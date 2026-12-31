module

public import RangeLIS.LowerWhole.Band.Generate

/-!
# Whole-array lower bound, combinatorial core 12: the array

`array`: the whole array as a list of integers: left list, cores, right list, sentinel `cap`. Both
end lists always have `capacity = 8C + 4` slots for each bin; unused ones hold the sentinel.
`laid_exposed`: the entries below the sentinel are exactly the live sites, in position order.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole.Data
open Site RangeLIS
variable (d : Data) {x : Site} {z i : ℤ}

def capacity := 8*d.C+4
def ends (f : ℤ → ℤ → Site) :=
  (ints 1 d.Z).flatMap (fun w => (ints 1 d.capacity).map (f w))

def raw := d.ends L ++ d.core.map K ++ d.ends R
def used : Site → Bool
  | K _ => true
  | L _ i | R _ i => decide (i ≤ d.price 0)

def exposed := d.raw.filter d.used
def cap := d.num (d.Z+1) 0
def emit (s : Site) := if d.used s then d.key s else d.cap
def array := d.raw.map d.emit ++ [d.cap]

theorem capacity_ge : d.price 0 ≤ d.capacity := by
  have := d.jb
  unfold capacity price; omega

theorem mem_end_list {f : ℤ → ℤ → Site} :
    x ∈ d.ends f ↔ ∃ z i, 1 ≤ z ∧ z ≤ d.Z ∧ 1 ≤ i ∧ i ≤ d.capacity ∧ f z i = x := by
  simp only [ends, List.mem_flatMap, List.mem_map, mem_ints]
  constructor
  · rintro ⟨z,⟨a,b⟩,i,⟨c,e⟩,h⟩
    exact ⟨z,i,a,b,c,e,h⟩
  · rintro ⟨z,i,a,b,c,e,h⟩
    exact ⟨z,⟨a,b⟩,i,⟨c,e⟩,h⟩

theorem ord_ends (f : ℤ → ℤ → Site)
    (ord : ∀ z i w k, z < w ∨ z = w ∧ i < k → Earlier (f z i) (f w k)) :
    (d.ends f).Pairwise Earlier := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro z _
    exact List.pairwise_map.mpr ((ord_ints _ _).imp fun {i k} lt =>
      ord z i z k (.inr ⟨rfl,lt⟩))
  · refine (ord_ints _ _).imp ?_
    intro z w lt u hu v hv
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hv
    exact ord z i w k (.inl lt)

theorem mem_exposed : x ∈ d.exposed ↔ d.Live x := by
  have := d.capacity_ge
  cases x <;> simp [exposed, raw, mem_end_list, Live, End, used, mem_core] <;> omega

theorem ord_raw : d.raw.Pairwise Earlier := by
  refine List.pairwise_append.mpr ⟨List.pairwise_append.mpr
    ⟨d.ord_ends L (by intros; assumption), List.pairwise_map.mpr d.ord_core, ?_⟩,
    d.ord_ends R (by intros; assumption), ?_⟩
  · intro u hu v hv
    obtain ⟨_,_,_,_,_,_,rfl⟩ := d.mem_end_list.mp hu
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv
    trivial
  · intro u hu v hv
    obtain ⟨_,_,_,_,_,_,rfl⟩ := d.mem_end_list.mp hv
    rcases List.mem_append.mp hu with hl | hk
    · obtain ⟨_,_,_,_,_,_,rfl⟩ := d.mem_end_list.mp hl
      trivial
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp hk
      trivial

theorem laid_exposed : d.Laid d.exposed := ⟨fun _ => d.mem_exposed, d.ord_raw.filter _⟩

theorem key_lt_cap {x : Site} (e : d.Live x) : d.key x < d.cap := by
  have := d.pp
  have := d.p_le
  cases x with
  | L z i =>
    change d.End z i at e
    unfold End at e
    exact d.sep (by omega : z < d.Z+1) (by omega) (by omega)
  | R z i =>
    change d.End z i at e
    unfold End at e
    exact d.sep (by omega : z < d.Z+1) (by omega) (by omega)
  | K u =>
    change d.Valid u at e
    have := d.offset e
    have := e.2.2.2.1
    exact d.sep (by omega : u.z < d.Z+1) (by omega) (by omega)

theorem emitted (h : x ∈ d.raw) (b : d.used x) : d.emit x = d.key x ∧ d.emit x < d.cap := by
  have := d.key_lt_cap (d.mem_exposed.mp (List.mem_filter.mpr ⟨h,b⟩))
  simpa [emit,b]

theorem filtered : (d.raw.map d.emit).filter (fun x => decide (x < d.cap)) =
    d.exposed.map d.key := by
  rw [List.filter_map]
  have h : d.raw.filter ((fun x => decide (x < d.cap)) ∘ d.emit) = d.exposed := by
    refine List.filter_congr (fun x hx => ?_)
    by_cases b : d.used x
    · simp [b, (d.emitted hx b).2]
    · simp [emit,b]
  rw [h]
  refine List.map_congr_left (fun x hx => ?_)
  exact (d.emitted (List.mem_filter.mp hx).1 (List.mem_filter.mp hx).2).1

theorem cap_max : ∀ x ∈ d.raw.map d.emit, x ≤ d.cap := by
  intro x hx
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hx
  by_cases b : d.used s
  · exact (d.emitted hs b).2.le
  · simp [emit,b]

end RangeLIS.Lower.Whole.Data
