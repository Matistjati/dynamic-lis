module

public import RangeLIS.LowerWhole.Band.Array

/-!
# Whole-array lower bound, combinatorial core 13: the length has two values

`two_scores`: with a marker, the LIS of `array` is `top + 1` if the chosen line has no hit and
`top` otherwise. `capped`: the sentinel adds exactly one to the LIS of the smaller entries.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole
open RangeLIS Site

theorem drop_max {xs : List ℤ} {c : ℤ} (h : xs.Pairwise (· < ·))
    (cap : ∀ x ∈ xs, x ≤ c) :
    xs.length ≤ (xs.filter fun x => decide (x < c)).length+1 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨step, tail⟩ := List.pairwise_cons.mp h
    by_cases b : x < c
    · have := ih tail (fun y hy => cap y (by simp [hy]))
      simpa [List.filter_cons,b] using this
    · have hn : xs = [] := by
        cases xs with
        | nil => rfl
        | cons y ys =>
          have := step y (by simp)
          have := cap y (by simp)
          omega
      simp [hn,b]

theorem capped {xs : List ℤ} {c : ℤ} (h : ∀ x ∈ xs, x ≤ c) :
    lis (xs ++ [c]) = lis (xs.filter fun x => decide (x < c))+1 := by
  let p := fun x => decide (x < c)
  apply le_antisymm
  · obtain ⟨s,hs,inc,sz⟩ := exists_lis (xs ++ [c])
    have all : ∀ x ∈ s, x ≤ c := by
      intro x hx
      rcases List.mem_append.mp (hs.subset hx) with l | r
      · exact h x l
      · exact (List.mem_singleton.mp r).le
    have hh := hs.filter p
    have he : [c].filter p = [] := by simp [p]
    rw [List.filter_append,he,List.append_nil] at hh
    have := le_lis hh (inc.filter _)
    have bound := drop_max inc all
    unfold p at *
    omega
  · obtain ⟨s,hs,inc,sz⟩ := exists_lis (xs.filter p)
    have h' : (s ++ [c]).Sublist (xs ++ [c]) :=
      (hs.trans List.filter_sublist).append (List.Sublist.refl _)
    have h'' : (s ++ [c]).Pairwise (· < ·) := by
      apply List.pairwise_append.mpr
      refine ⟨inc,by simp,fun x hx y hy => ?_⟩
      rw [List.mem_singleton.mp hy]
      exact of_decide_eq_true (List.mem_filter.mp (hs.subset hx)).2
    simpa only [List.length_append, List.length_singleton, sz] using le_lis h' h''

theorem change_one (u v : List ℤ) (x y : ℤ) :
    lis (u ++ x :: v) ≤ lis (u ++ y :: v)+1 := by
  obtain ⟨s,hs,inc,sz⟩ := exists_lis (u ++ x :: v)
  obtain ⟨a,b,rfl,ha,hb⟩ := List.sublist_append_iff.mp hs
  obtain ⟨l,r,lr⟩ := List.pairwise_append.mp inc
  cases hb with
  | cons _ h =>
    have := le_lis (ha.append (h.cons y)) inc
    omega
  | cons_cons _ h =>
    have ii : (a ++ _).Pairwise (· < ·) :=
      List.pairwise_append.mpr ⟨l,(List.pairwise_cons.mp r).2,
        fun i hi j hj => lr i hi j (List.mem_cons_of_mem _ hj)⟩
    have := le_lis (ha.append (h.cons y)) ii
    simp only [List.length_append,List.length_cons] at sz this
    omega

namespace Data
variable (d : Data)

theorem score_eq : lis d.array = lis (d.exposed.map d.key)+1 := by
  rw [array, capped d.cap_max, filtered]

theorem threshold (s : d.signed = false) : (lis d.array : ℤ) = d.top+1 ↔ d.clear := by
  rw [score_eq, Int.natCast_add, Int.natCast_one, add_left_inj]
  exact d.exact_threshold s d.laid_exposed

/-- Select the first group without changing the array template. -/
def firstGroup := {d with ell := 1, ea := le_rfl, eb := d.ea.trans d.eb}

def padded := ∀ a, 1 ≤ a → a ≤ d.A → d.V a (2+a*d.gap) = 0

theorem first_clear (h : d.padded) : d.firstGroup.clear := by
  intro a ha hb
  have hh : a ≠ 0 := by omega
  change d.M d.j a (2*1+a*d.gap)*(if a = 0 then 0 else d.V a (2*1+a*d.gap)) = 0
  simp [hh, h a ha hb]

theorem fallback (s : d.signed = false) (h : d.padded) : d.top ≤ (lis d.array : ℤ) := by
  let u := (d.ends L).map d.emit
  let v := (d.tail.map K).map d.emit ++ ((d.ends R).map d.emit ++ [d.cap])
  let x := d.firstGroup.emit (K (d.firstGroup.gateOn 0))
  let y := d.emit (K (d.gateOn 0))
  have hs : d.firstGroup.array = u ++ x :: v := by
    simp only [array, raw, core, List.map_append, List.map_cons,
      List.append_assoc, List.cons_append]
    rfl
  have ht : d.array = u ++ y :: v := by
    simp only [array, raw, core, List.map_append, List.map_cons,
      List.append_assoc, List.cons_append]
    rfl
  have eq : (lis d.firstGroup.array : ℤ) = d.top+1 :=
    (d.firstGroup.threshold s).mpr (d.first_clear h)
  rw [hs] at eq
  rw [ht]
  have := change_one u v x y
  omega

theorem two_scores (s : d.signed = false) (h : d.padded) :
    (d.clear ∧ (lis d.array : ℤ) = d.top+1) ∨ (¬d.clear ∧ (lis d.array : ℤ) = d.top) := by
  by_cases c : d.clear
  · exact .inl ⟨c,(d.threshold s).mpr c⟩
  · have := d.miss s d.laid_exposed c
    have := d.score_eq
    have := d.fallback s h
    exact .inr ⟨c,by omega⟩

end Data
end RangeLIS.Lower.Whole
