module

public import DynLIS.Cube.DirectBits

/-!
# Executable greedy windows on the frozen keys

The search for a new endpoint only inspects the finite old key set.
It works even for integer values with arbitrarily large gaps.
-/

@[expose] public section

set_option autoImplicit false

namespace DirectLIS.Fixed

open WaveLIS

variable {Y : Grid} {l r a b y : ℤ} {cap n : ℕ}

def labels (Y : Grid) : Finset ℤ := (Y.map Prod.snd).toFinset

theorem label {u : Point} (m : u ∈ Y) : u.2 ∈ labels Y :=
  List.mem_toFinset.mpr (List.mem_map_of_mem m)

theorem at_label (hY : Sorted Y) (pos : 0 < slice Y l r a y) :
    ∃ z ∈ labels Y, a < z ∧ z ≤ y ∧ slice Y l r a y ≤ slice Y l r a z := by
  obtain ⟨C, fit, e⟩ := optimal hY (l,a) (r,y)
  have ne : (labels C).Nonempty := by
    cases C with
    | nil => exact False.elim (pos.ne' e)
    | cons u C => exact ⟨u.2,label (List.mem_cons_self ..)⟩
  let z := right (labels C)
  have m : z ∈ labels C := mem_right ne
  obtain ⟨u,mu,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp m)
  obtain ⟨inside,low,hi⟩ := fit.2 u mu
  refine ⟨z,eq ▸ label inside,eq ▸ low.2,eq ▸ hi.2,e.trans_le ?_⟩
  apply height_lower hY
  refine ⟨fit.1,?_⟩
  intro t m
  obtain ⟨z',low',hi'⟩ := fit.2 t m
  exact ⟨z',low',hi'.1,le_right (label m)⟩

def ready (Y : Grid) (l r : ℤ) (cap : ℕ) (a : ℤ) : Finset ℤ :=
  (labels Y).filter (fun z => cap ≤ slice Y l r a z)

def remaining (Y : Grid) (a : ℤ) : Finset ℤ :=
  (labels Y).filter (fun z => a < z)

theorem cut (hY : Sorted Y) (hc : 0 < cap) (high : cap < slice Y l r a b) :
    let d := left (ready Y l r cap a)
    a < d ∧ slice Y l r a d = cap ∧ (∀ y, a ≤ y → y < d → slice Y l r a y < cap) ∧
      (remaining Y d).card < (remaining Y a).card ∧ d ≤ b := by
  intro d
  have candidate (y : ℤ) (h : cap ≤ slice Y l r a y) :
      ∃ z ∈ ready Y l r cap a, z ≤ y := by
    obtain ⟨z,m,_,le,sky⟩ := at_label hY (hc.trans_le h)
    exact ⟨z, Finset.mem_filter.mpr ⟨m,h.trans sky⟩,le⟩
  obtain ⟨z,m,le⟩ := candidate b high.le
  have md : d ∈ ready Y l r cap a := mem_left ⟨z,m⟩
  obtain ⟨key,bd⟩ := Finset.mem_filter.mp md
  obtain ⟨_,_,strict,top,_⟩ := at_label hY (hc.trans_le bd)
  have ad := strict.trans_le top
  have prev (y : ℤ) (_ : a ≤ y) (yd : y < d) : slice Y l r a y < cap := by
    by_contra! h
    obtain ⟨u,mu,u_le⟩ := candidate y h
    exact yd.not_ge ((left_le mu).trans u_le)
  have exactCap : slice Y l r a d = cap :=
    le_antisymm ((slice_step hY l r a d).trans (prev (d-1) (by omega) (by omega))) bd
  refine ⟨ad,exactCap,prev,Finset.card_lt_card ?_,(left_le m).trans le⟩
  constructor
  · intro u mu
    obtain ⟨mk,du⟩ := Finset.mem_filter.mp mu
    exact Finset.mem_filter.mpr ⟨mk,ad.trans du⟩
  · intro back
    have d' : d ∈ remaining Y a := Finset.mem_filter.mpr ⟨key,ad⟩
    exact lt_irrefl d (Finset.mem_filter.mp (back d')).2

def greedy (Y : Grid) (l r : ℤ) (cap : ℕ) (b : ℤ) : ℕ → ℤ → ℤ × List ℤ
  | 0, _ => (b,[])
  | n+1, a =>
    if slice Y l r a b ≤ cap then (b,[])
    else
      let d := left (ready Y l r cap a)
      let rest := greedy Y l r cap b n d
      (d,rest.1 :: rest.2)

theorem greedy_chunks (hY : Sorted Y) (hc : 0 < cap) (ab : a ≤ b)
    (fuel : (remaining Y a).card ≤ n) :
    let g := greedy Y l r cap b n a
    Chunks (slice Y l r) cap a b g.1 g.2 := by
  induction n generalizing a with
  | zero =>
    apply Chunks.last ab
    by_contra! high
    have small := (cut hY hc high).2.2.2.1
    omega
  | succ n ih =>
    rw [greedy]
    split_ifs with h
    · exact .last ab h
    obtain ⟨ad,eq,prev,lt,db⟩ := cut hY hc (lt_of_not_ge h)
    exact .next ad eq prev (ih db (Nat.le_of_lt_succ (lt.trans_le fuel)))

def bottom (Y : Grid) : ℤ := left (labels Y) - 1
def top (Y : Grid) : ℤ := right (labels Y) + 1

theorem label_span {u : Point} (m : u ∈ Y) : bottom Y < u.2 ∧ u.2 < top Y := by
  have lo := left_le (label m)
  have hi := le_right (label m)
  unfold bottom top
  omega

theorem span (Y : Grid) : bottom Y ≤ top Y := by
  by_cases ne : (labels Y).Nonempty
  · obtain ⟨u,m⟩ := ne
    have lo := left_le m
    have hi := le_right m
    unfold bottom top
    omega
  simp [bottom,top,left,right,ne]

def pairs (Y : Grid) (l r : ℤ) (cap : ℕ) : Finset (ℤ × ℤ) :=
  let g := greedy Y l r cap (top Y) (labels Y).card (bottom Y)
  adjacent (bottom Y) g.1 g.2

theorem pairs_ok (hY : Sorted Y) (hc : 0 < cap) (l r : ℤ) :
    (∀ u ∈ pairs Y l r cap, slice Y l r u.1 u.2 ≤ 2*cap) ∧
    ∀ i j, bottom Y ≤ i → j ≤ top Y → slice Y l r i j < cap →
      ∃ u ∈ pairs Y l r cap, u.1 ≤ i ∧ j ≤ u.2 := by
  have ch := greedy_chunks (l := l) (r := r) hY hc (span Y)
    (Finset.card_filter_le (labels Y) (fun u => bottom Y < u))
  exact ⟨ch.heightBound hY, fun _ _ i j small => ch.covers hY i j small⟩

end DirectLIS.Fixed
