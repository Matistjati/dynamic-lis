module

public import DynLIS.Cube.DirectMass

/-!
# One simultaneous event for every integer threshold

Projection to current and old keys, plus the successors of the old
keys and possible right endpoints, preserves all endpoint comparisons
used by the sampled witnesses. Three scores and the chosen old layer
are preserved, including when a chosen head is now vacant.
-/

@[expose] public section

set_option autoImplicit false

namespace DirectLIS.Fixed

open WaveLIS Shared

variable {X Y : Grid} {T M c R : ℕ} {a b d l r i j k lo hi : ℤ}
    {ω : Tape (Scale M) R}

def endings (Y : Grid) := insert (top Y) (insert 0 (labels Y))

private theorem greedy_ends (Y : Grid) (l r : ℤ) (cap n : ℕ) (a : ℤ) :
    let g := greedy Y l r cap (top Y) n a
    ∀ x ∈ g.1 :: g.2, x ∈ endings Y := by
  induction n generalizing a with
  | zero => simp [greedy,endings]
  | succ n ih =>
    rw [greedy]
    split_ifs
    · simp [endings]
    let d := left (ready Y l r cap a)
    dsimp only
    intro x m
    rcases List.mem_cons.mp m with rfl | m
    · change d ∈ endings Y
      by_cases ne : (ready Y l r cap a).Nonempty
      · exact Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_filter.mp (mem_left ne)).1)
      · simp [d,left,ne,endings]
    · exact ih d x m

private theorem adjacent_end {es : List ℤ} {u : ℤ × ℤ} (m : u ∈ adjacent a d es) :
    u.2 ∈ d :: es := by
  induction es generalizing a d with
  | nil =>
    obtain rfl := Finset.mem_singleton.mp m
    exact List.mem_cons_self ..
  | cons e es ih =>
    rw [adjacent,Finset.mem_insert] at m
    apply List.mem_cons_of_mem
    rcases m with rfl | m
    · exact List.mem_cons_self ..
    · split_ifs at m
      · contradiction
      exact ih m

theorem pair_end {cap : ℕ} {u : ℤ × ℤ} (m : u ∈ pairs Y l r cap) :
    u.2 ∈ endings Y :=
  greedy_ends Y l r cap (labels Y).card (bottom Y) _ (adjacent_end m)

def roots (X Y : Grid) :=
  insert (bottom Y) (labels X ∪ labels Y ∪ (endings Y).image (fun x => x+1))

def keyset (X Y : Grid) :=
  insert (left (roots X Y) - 1) (roots X Y)

theorem universe_ne (X Y : Grid) : (keyset X Y).Nonempty :=
  ⟨_,Finset.mem_insert_self _ _⟩

theorem universe_size (X Y : Grid) : (keyset X Y).card ≤ X.length + 2*Y.length + 4 := by
  have x : (labels X).card ≤ X.length := by
    simpa [labels] using List.toFinset_card_le (X.map Prod.snd)
  have y : (labels Y).card ≤ Y.length := by
    simpa [labels] using List.toFinset_card_le (Y.map Prod.snd)
  have e : (endings Y).card ≤ Y.length + 2 := by
    have a := Finset.card_insert_le (top Y) (insert 0 (labels Y))
    have b := Finset.card_insert_le 0 (labels Y)
    unfold endings
    omega
  have r : (roots X Y).card ≤ X.length + 2*Y.length + 3 := by
    apply (Finset.card_insert_le _ _).trans
    have a := Finset.card_union_le (labels X) (labels Y)
    have b := Finset.card_union_le (labels X ∪ labels Y) ((endings Y).image (fun x => x+1))
    have c := Finset.card_image_le (s := endings Y) (f := fun x => x+1)
    omega
  apply (Finset.card_insert_le _ _).trans
  omega

theorem root_test (m : k ∈ roots X Y) (i : ℤ) :
    k ≤ project (keyset X Y) i ↔ k ≤ i :=
  project_test (Finset.mem_insert_of_mem m) (Finset.mem_insert_self _ _)
    (by have := left_le m; omega) i

theorem upper_test (m : k ∈ endings Y) (X : Grid) (i : ℤ) :
    project (keyset X Y) i ≤ k ↔ i ≤ k := by
  have h : k+1 ∈ roots X Y :=
    Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨k,m,rfl⟩))
  have p := root_test h i
  omega

theorem project_order {S : Finset ℤ} (ne : S.Nonempty) (ij : i ≤ j) :
    project S i ≤ project S j := by
  by_cases a : (Vertical.feasible S i).Nonempty
  · have m := Finset.mem_filter.mp (mem_right a)
    have h : right (Vertical.feasible S i) ∈ Vertical.feasible S j :=
      Finset.mem_filter.mpr ⟨m.1,m.2.trans ij⟩
    have b : (Vertical.feasible S j).Nonempty := ⟨_,h⟩
    rw [project, ite_eq_left a, project, ite_eq_left b]
    exact le_right h
  · rw [project,ite_eq_right a]
    exact left_le (project_mem ne j)

theorem score_left (X Y : Grid) (l i : ℤ) (z : Point) :
    score X (l,project (keyset X Y) i) z = score X (l,i) z := by
  have eq : X.filter (WaveLIS.interior (l,project (keyset X Y) i) z) =
      X.filter (WaveLIS.interior (l,i) z) := by
    apply List.filter_congr
    intro u m
    have key : u.2 ∈ roots X Y :=
      Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _ (label m)))
    have low : project (keyset X Y) i < u.2 ↔ i < u.2 := by
      have h := root_test key i
      omega
    simp [WaveLIS.interior,low]
  unfold score
  rw [eq]

theorem score_right (X Y : Grid) (r j : ℤ) (z : Point) :
    score X z (r,project (keyset X Y) j) = score X z (r,j) := by
  have eq : X.filter (WaveLIS.interior z (r,project (keyset X Y) j)) =
      X.filter (WaveLIS.interior z (r,j)) := by
    apply List.filter_congr
    intro u m
    have key : u.2 ∈ roots X Y :=
      Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _ (label m)))
    simp [WaveLIS.interior,root_test key]
  unfold score
  rw [eq]

theorem lower_window {lo' : ℤ} (li : lo ≤ i)
    (a_fit : widenL Y lo' a ≤ project (keyset X Y) i) : widenL Y lo a ≤ i := by
  unfold widenL at *
  split_ifs at a_fit ⊢ with low
  · omega
  unfold project at a_fit
  split_ifs at a_fit with ne
  · exact a_fit.trans (Finset.mem_filter.mp (mem_right ne)).2
  have b : bottom Y ∈ keyset X Y :=
    Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  exact False.elim (low (a_fit.trans (left_le b)))

theorem upper_window {hi' : ℤ} (jh : j ≤ hi) (m : b ∈ endings Y)
    (b_fit : project (keyset X Y) j ≤ widenR Y hi' b) : j ≤ widenR Y hi b := by
  unfold widenR at *
  split_ifs at b_fit ⊢
  · omega
  exact (upper_test m X j).mp b_fit

theorem lift_attainment {lo' hi' : ℤ} (li : lo ≤ i) (jh : j ≤ hi)
    (ok : (block T M Y l r lo' hi').Attains T c X ω
      (project (keyset X Y) i) (project (keyset X Y) j)) :
    (block T M Y l r lo hi).Attains T c X ω i j := by
  obtain ⟨w,mw,ai,jb,how⟩ := Block.offered_iff.mp ok
  obtain ⟨k,mk,u⟩ := Finset.mem_biUnion.mp mw
  obtain ⟨v,mv,rfl⟩ := Finset.mem_image.mp u
  have a_fit := lower_window (X := X) (Y := Y) (lo' := lo') (a := v.1) li ai
  have b_fit := upper_window (X := X) (Y := Y) (hi' := hi') jh (pair_end mv) jb
  apply Block.offered_iff.mpr
  refine ⟨window T M k Y lo hi v,Finset.mem_biUnion.mpr
    ⟨k,mk,Finset.mem_image.mpr ⟨v,mv,rfl⟩⟩,a_fit,b_fit,?_⟩
  rcases how with h | ⟨s,z,mz,iz,zj,eq⟩
  · exact Or.inl ⟨h.1,rfl⟩
  have old : z ∈ Y := by
    rw [anchors] at mz
    unfold kept at mz
    split_ifs at mz
    · exact (mem_dots.mp (Finset.mem_filter.mp mz).1).1
    contradiction
  have prev := label old
  have fromKey : z.2 ∈ endings Y :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem prev)
  have root : z.2 ∈ roots X Y :=
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _ prev))
  refine Or.inr ⟨s,z,?_,⟨iz.1,(upper_test fromKey X i).mp iz.2⟩,
    ⟨zj.1,(root_test root j).mp zj.2⟩,?_⟩
  · rw [anchors] at mz ⊢
    exact mz
  · simp only [Block.viaPoint,Block.H,block,route,cast_height,score_left,
      score_right] at eq ⊢
    exact eq

end DirectLIS.Fixed
