module

public import RangeLIS.BelowHalf.SelContracts
public import RangeLIS.BelowHalf.Order

/-!
# Part 4, the shared cold selector: when the choice between two halves changes, and how often

No tree and no program here. The sites `l … r` are all there for the arguments in question.

* `gap_anti`: `M(l, x) - M(r, x)` never increases with `x`. **`shift_of_gap`**: if it is equal at two arguments, all offers of the sites `l … r` change by the same number, so
  every comparison between them has the same result. So a choice has to be made anew only where the gap drops.
* `drop_le`: from one argument to another the gap drops by at most the sum of the oscillations of the neighbours in `l … r`. **`charge`**: for any family of disjoint intervals of
  sites, each with its own pair of arguments, all drops together are at most the sum of all oscillations. As the gap is an integer, it drops at most that often.
* **`right_up`**: for one argument the later half is at least as good as the earlier one from some name on.
* `run_last`: in a run the last site is a best one.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Sel

open Ord

variable {F M : PMat} {o : ℤ → ℕ} {l r x y : ℤ}

/-! ### Greatest values on an interval -/

/-- `v` is the greatest value of `f` on `l … h`. -/
def IsHigh (f : ℤ → ℤ) (l h v : ℤ) : Prop := (∃ z, (l ≤ z ∧ z ≤ h) ∧ f z = v) ∧ ∀ z, l ≤ z → z ≤ h → f z ≤ v

theorem IsHigh.join {f : ℤ → ℤ} {m h v w : ℤ} (a : IsHigh f l m v) (b : IsHigh f (m + 1) h w) (h1 : l ≤ m + 1) (h2 : m ≤ h) : IsHigh f l h (max v w) := by
  obtain ⟨⟨z, z1, hz⟩, a2⟩ := a
  obtain ⟨⟨u, u1, hu⟩, b2⟩ := b
  refine ⟨?_, fun t t1 t2 => ?_⟩
  · rcases le_total v w with c | c
    · exact ⟨u, ⟨by omega, u1.2⟩, by rw [max_eq_right c, hu]⟩
    · exact ⟨z, ⟨z1.1, by omega⟩, by rw [max_eq_left c, hz]⟩
  · rcases le_or_gt t m with c | c
    · exact (a2 t t1 c).trans (le_max_left _ _)
    · exact (b2 t (by omega) t2).trans (le_max_right _ _)

/-- The left half is at least as good at one argument iff it is at another one, if all values change by the same number. -/
theorem IsHigh.shift {f g : ℤ → ℤ} {h v w c : ℤ} (a : IsHigh f l h v) (b : IsHigh g l h w) (e : ∀ z, l ≤ z → z ≤ h → g z = f z + c) : w = v + c := by
  obtain ⟨⟨z, z1, hz⟩, a2⟩ := a
  obtain ⟨⟨u, u1, hu⟩, b2⟩ := b
  have := b2 z z1.1 z1.2
  have := a2 u u1.1 u1.2
  have := e z z1.1 z1.2
  have := e u u1.1 u1.2
  omega

/-! ### The gap -/

def gap (M : PMat) (l r x : ℤ) : ℤ := M.val l x - M.val r x

theorem gap_anti (hM : M.Inc) (hlr : l ≤ r) (hxy : x ≤ y) (h1 : M.ok l y) (h2 : M.ok r x) : gap M l r y ≤ gap M l r x := by
  have := (hM hlr hxy h1 h2).2
  unfold gap; omega

/-- **Equal gaps, equal comparisons.** -/
theorem shift_of_gap (hM : M.Inc) (hxy : x ≤ y) (hx : ∀ z, l ≤ z → z ≤ r → M.ok z x) (hy : ∀ z, l ≤ z → z ≤ r → M.ok z y)
    (e : gap M l r x = gap M l r y) {z : ℤ} (h1 : l ≤ z) (h2 : z ≤ r) : M.val z y = M.val z x + (M.val l y - M.val l x) := by
  have a := gap_anti hM h1 hxy (hy l le_rfl (h1.trans h2)) (hx z h1 h2)
  have b := gap_anti hM h2 hxy (hy z h1 h2) (hx r (h1.trans h2) le_rfl)
  unfold gap at *; omega

theorem Ico_succ (h : l ≤ r) : Finset.Ico l (r + 1) = insert r (Finset.Ico l r) := by
  ext z; simp only [Finset.mem_Ico, Finset.mem_insert]; omega

/-- **The drop between two arguments.** -/
theorem drop_le (ho : Osc M o) (hlr : l ≤ r) (hx : ∀ z, l ≤ z → z ≤ r → M.ok z x) (hy : ∀ z, l ≤ z → z ≤ r → M.ok z y) :
    gap M l r x - gap M l r y ≤ ∑ z ∈ Finset.Ico l r, (o z : ℤ) := by
  induction r, hlr using Int.leInduction with
  | base => simp [gap]
  | succ r hr ih =>
    have h1 := ih (fun z a b => hx z a (by omega)) fun z a b => hy z a (by omega)
    have h2 := ho r x y (hx r hr (by omega)) (hx (r + 1) (by omega) le_rfl) (hy r hr (by omega)) (hy (r + 1) (by omega) le_rfl)
    rw [Ico_succ hr, Finset.sum_insert (by simp)]
    unfold gap at *; omega

/-- The same for two neighbouring intervals, as sums of natural numbers. -/
theorem split_le (o : ℤ → ℕ) {m t : ℤ} (h1 : l ≤ m + 1) (h2 : m ≤ t) :
    ∑ z ∈ Finset.Ico l m, o z + ∑ z ∈ Finset.Ico (m + 1) t, o z ≤ ∑ z ∈ Finset.Ico l t, o z := by
  rw [← Finset.sum_union (Finset.disjoint_left.2 fun z a b => by rw [Finset.mem_Ico] at a b; omega)]
  refine Finset.sum_le_sum_of_subset fun z hz => ?_
  simp only [Finset.mem_union, Finset.mem_Ico] at hz ⊢; omega

/-! ### Choices of the names -/

/-- What the site `z` offers. -/
def bidV (F M : PMat) (i x z : ℤ) : ℤ := F.val i z + M.val z x

/-- **The later half stays at least as good for later names.** -/
theorem right_up (hF : F.Inc) {i k m u v u' v' : ℤ} (hik : i ≤ k) (hi : ∀ z, l ≤ z → z ≤ r → F.ok i z) (hk : ∀ z, l ≤ z → z ≤ r → F.ok k z) (h1 : l ≤ m) (h2 : m < r)
    (a : IsHigh (bidV F M i x) l m u) (b : IsHigh (bidV F M i x) (m + 1) r v) (a' : IsHigh (bidV F M k x) l m u') (b' : IsHigh (bidV F M k x) (m + 1) r v')
    (h : u ≤ v) : u' ≤ v' := by
  obtain ⟨⟨w, w1, hw⟩, -⟩ := b
  obtain ⟨⟨z, z1, hz⟩, -⟩ := a'
  have c := (hF hik (show z ≤ w by omega) (hi w (by omega) w1.2) (hk z z1.1 (by omega))).2
  have d := a.2 z z1.1 z1.2
  have e := b'.2 w w1.1 w1.2
  unfold bidV at *; omega

/-- **In a run the last site is a best one**, also if only a part of the run is there. -/
theorem run_last {B : Frame} {es : List ℤ} (hr : Runs B F M es) {i s : ℤ} (hs : l ≤ s) (hn : ∀ z, l ≤ z → z < s → z + 1 ∉ es)
    (hf : ∀ z, l ≤ z → z ≤ s → F.ok i z) (hm : ∀ z, l ≤ z → z ≤ s → M.ok z x) : IsHigh (bidV F M i x) l s (bidV F M i x s) := by
  refine ⟨⟨s, ⟨hs, le_rfl⟩, rfl⟩, fun z h1 h2 => ?_⟩
  induction s, h2 using Int.leInduction with
  | base => exact le_rfl
  | succ s hzs ih =>
    have hls : l ≤ s := h1.trans hzs
    have a := ih hls (fun w a b => hn w a (by omega)) (fun w a b => hf w a (by omega)) fun w a b => hm w a (by omega)
    have b := hr.row s x (hn s hls (by omega)) (hm s hls (by omega)) (hm (s + 1) (by omega) le_rfl)
    have c := hr.rise i s (hn s hls (by omega)) (hf s hls (by omega)) (hf (s + 1) (by omega) le_rfl)
    unfold bidV at *; omega

end RangeLIS.BelowHalf.Sel
