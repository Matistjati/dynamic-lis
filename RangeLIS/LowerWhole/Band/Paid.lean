module

public import RangeLIS.LowerWhole.Band.Edits

/-!
# Whole-array lower bound, combinatorial core 18: the variant without a marker

`paidArray`: the array for `signed = true`, without the marker. `paid_lower`: its LIS is at least
`top` plus the number of hits on any one line. `paid_upper`: it is at most `top` plus a payment of
one for each stage that contains a hit.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole
open RangeLIS Site

theorem omit_one (u v : List ℤ) (x : ℤ) : lis (u ++ x :: v) ≤ lis (u ++ v)+1 := by
  obtain ⟨s,hs,inc,sz⟩ := exists_lis (u ++ x :: v)
  obtain ⟨a,b,rfl,ha,hb⟩ := List.sublist_append_iff.mp hs
  obtain ⟨l,r,lr⟩ := List.pairwise_append.mp inc
  cases hb with
  | cons _ h =>
    have := le_lis (ha.append h) inc
    omega
  | cons_cons _ h =>
    have ii : (a ++ _).Pairwise (· < ·) :=
      List.pairwise_append.mpr ⟨l,(List.pairwise_cons.mp r).2,
        fun i hi j hj => lr i hi j (List.mem_cons_of_mem _ hj)⟩
    have := le_lis (ha.append h) ii
    simp only [List.length_append,List.length_cons] at sz this
    omega

namespace Data
variable (d : Data) {pay : ℤ → ℤ} {u v : Core} {x : Site}

def bare := d.ends L ++ d.tail.map K ++ d.ends R
def shownBare := d.bare.filter d.used
def paidArray := d.bare.map d.emit ++ [d.cap]
def paidCenter := d.bodyArr 0 ++ d.restArr

theorem paid_split :
    d.paidArray = d.leftArr ++ d.paidCenter ++ d.rightArr ++ [d.cap] := by
  simp only [paidArray, bare, ends, tail, rest, stage, gates, List.map_append,
    List.map_flatMap, List.map_map, Function.comp_def, emit, used,
    ite_true, decide_eq_true_eq, key]
  rfl

theorem paid_length : (d.paidArray.length : ℤ)+1 = d.array.length := by
  simp only [paidArray, array, bare, raw, core, List.length_map, List.length_append,
    List.length_cons, List.length_nil]
  omega

theorem paid_lower (h : d.signed = true) :
    d.top + d.gain (d.A+1) ≤ (lis d.paidArray : ℤ) := by
  have b := d.lower d.laid_exposed (.inr h)
  have he := d.score_eq
  have l : lis d.array ≤ lis d.paidArray+1 := by
    rw [arr_split, paid_split]
    simp only [center, paidCenter, List.append_assoc, List.cons_append]
    apply omit_one
  omega

theorem bare_sub : d.bare.Sublist d.raw := by
  exact ((List.Sublist.refl (d.ends L)).append
    ((List.Sublist.refl (d.tail.map K)).cons _)).append (List.Sublist.refl _)

theorem shown_live (h : x ∈ d.shownBare) : d.Live x :=
  d.mem_exposed.mp ((d.bare_sub.filter d.used).subset h)

theorem no_marker (h : K u ∈ d.shownBare) : 1 ≤ u.a ∨ 1 ≤ u.s := by
  have hx := (List.mem_filter.mp h).1
  have ha := d.Ap
  simp only [bare, List.mem_append, List.mem_map, mem_end_list, reduceCtorEq,
    K.injEq, exists_eq_right, and_false, exists_false, or_false, false_or] at hx
  rw [tail,List.mem_append,d.mem_body le_rfl (by omega), d.mem_rest] at hx
  rcases hx with ⟨_,_,q⟩ | ⟨q,_⟩
  · exact .inr q.1
  · exact .inl q

theorem bare_score : lis d.paidArray = lis (d.shownBare.map d.key)+1 := by
  have c : ∀ x ∈ d.bare.map d.emit, x ≤ d.cap :=
    fun x hx => d.cap_max x ((d.bare_sub.map d.emit).subset hx)
  rw [paidArray, capped c, List.filter_map]
  have h : d.bare.filter ((fun x => decide (x < d.cap)) ∘ d.emit) = d.shownBare := by
    refine List.filter_congr (fun x hx => ?_)
    by_cases b : d.used x
    · simp [b, (d.emitted (d.bare_sub.subset hx) b).2]
    · simp [emit,b]
  rw [h]
  refine congrArg (fun ys => lis ys+1) (List.map_congr_left (fun x hx => ?_))
  exact (d.emitted (d.bare_sub.subset (List.mem_filter.mp hx).1) (List.mem_filter.mp hx).2).1

structure Budget (pay : ℤ → ℤ) : Prop where
  nonneg : ∀ a, 0 ≤ pay a
  covers : ∀ a z, 1 ≤ a → a ≤ d.A → ¬d.good a z → 1 ≤ pay a

def _root_.RangeLIS.Lower.Whole.upto (u : Core) := if u.s = 0 then u.a else u.a+1
def charged (pay : ℤ → ℤ) (u : Core) := d.rank 0 u + prefixPay pay (upto u)

theorem pay_bounds (h : d.Budget pay) (hu : d.Valid u) :
    0 ≤ prefixPay pay (upto u) ∧ prefixPay pay (upto u) ≤ prefixPay pay (d.A+1) := by
  have hl := hu.1
  have hr := hu.2.1
  have z : 0 ≤ upto u := by unfold upto; split <;> omega
  have w : upto u ≤ d.A+1 := by unfold upto; split <;> omega
  exact ⟨prefix_mono h.nonneg (le_refl 0) z, prefix_mono h.nonneg z w⟩

theorem paid_inc (h : d.Budget pay) (hu : d.Valid u) (hv : d.Valid v)
    (o : Before u v) (k : Smaller u v) : d.charged pay u < d.charged pay v := by
  have hs : u.s = 0 ∨ 1 ≤ u.s :=
    hu.2.2.2.2.imp (fun g => g.1) (fun s => s.1)
  have hl := hu.1
  have ht : upto u ≤ upto v := by unfold upto; unfold Before at o; split_ifs <;> omega
  have hm := prefix_mono h.nonneg (show 0 ≤ upto u by unfold upto; split <;> omega) ht
  unfold charged
  rcases lt_or_ge u.a v.a with a | a
  · have := (d.inc_later close_zero hu hv a k).1
    omega
  · have eq : u.a = v.a := by unfold Before at o; omega
    have w := d.inc_same close_zero hu hv eq o k
    by_cases q : u.s ≠ 0 ∨ d.good u.a u.z
    · have := w.2.1 q
      omega
    push Not at q
    have pos : 1 ≤ u.a := by
      by_contra b
      exact q.2 (by simp [good,bit,show u.a = 0 by omega])
    have vk : v.s ≠ 0 := by unfold Before at o; unfold Smaller at k; omega
    have := h.covers _ _ pos hu.2.1 q.2
    have := w.1
    rw [upto, upto, ite_eq_left q.1, ite_eq_right vk, ←eq, prefix_succ _ hl]
    omega

theorem budget_lab (h : d.Budget pay) :
    d.Lab (d.envelope (d.charged pay) (-prefixPay pay (d.A+1)))
      (d.top - -prefixPay pay (d.A+1)) := by
  have := d.Ap
  have nn : 0 ≤ prefixPay pay (d.A+1) :=
    prefix_mono h.nonneg (le_refl 0) (by omega)
  apply d.labels_both _ _ (by omega)
  · intro u hu
    have hm := d.base_mono close_zero hu.1 (le_refl u.z)
    rw [base0] at hm
    have := d.loc_bounds close_zero hu
    have := d.pay_bounds h hu
    unfold charged rank; omega
  · intro u hu
    have := d.pay_bounds h hu
    have := d.rank_exit hu
    unfold charged; omega
  · exact fun _ _ => d.paid_inc h

def _root_.RangeLIS.Lower.Whole.reserve : Site → ℤ
  | L _ _ => 1
  | _ => 0

def creditLabels (pay : ℤ → ℤ) := d.envelope (d.charged pay) (-prefixPay pay (d.A+1))

theorem after_start (h : d.Budget pay) (mem : K u ∈ d.shownBare) :
    d.price 0*u.z+2 ≤ d.creditLabels pay (K u) := by
  have v : d.Valid u := d.shown_live mem
  have := d.pay_bounds h v
  have h1 := d.base_mono close_zero v.1 (le_refl u.z)
  rw [base0] at h1
  simp only [creditLabels, envelope, charged, rank]
  rcases d.no_marker mem with h | h
  · have := d.base_mono close_zero (show 0+1 ≤ u.a by omega) (le_refl u.z)
    rw [base_next, base0] at this
    have := d.jump_ge close_zero
    have := d.ja
    have := d.loc_bounds close_zero v
    omega
  · obtain g | s := v.2.2.2.2
    · have := g.1
      omega
    · have := d.loc_static close_zero s
      omega

theorem paid_upper (h : d.Budget pay) :
    (lis d.paidArray : ℤ) ≤ d.top + prefixPay pay (d.A+1) := by
  have := d.Ap
  have nn : 0 ≤ prefixPay pay (d.A+1) :=
    prefix_mono h.nonneg (le_refl 0) (by omega)
  have old : d.Lab (d.creditLabels pay) (d.top - -prefixPay pay (d.A+1)) :=
    d.budget_lab h
  let f := fun u => d.creditLabels pay u + reserve u - 1
  have lab : Labels (fun u => u ∈ d.shownBare) Earlier d.key f
      (d.top+prefixPay pay (d.A+1)-1) := by
    constructor
    · intro u hu
      have vu := d.shown_live hu
      have := old.pos u vu
      unfold f
      cases u with
      | L => simpa only [reserve, add_sub_cancel_right] using this
      | K u =>
        have := d.after_start h hu
        change d.Valid u at vu
        have h1 := d.pr_mono vu.2.2.1
        rw [Int.mul_one] at h1
        have := d.pp
        simp only [reserve]; omega
      | R z i =>
        change d.End z i at vu
        have := d.r_interval vu
        have h1 := d.pr_mono vu.1
        rw [Int.mul_one] at h1
        have := d.pp
        simp only [reserve,creditLabels,envelope]; omega
    · intro u hu
      have vu := d.shown_live hu
      have := old.bound u vu
      unfold f
      cases u with
      | L z i =>
        change d.End z i at vu
        have := d.l_interval vu
        have := d.pr_mono vu.2.1
        have := d.top_ge
        simp only [reserve,creditLabels,envelope]; omega
      | K | R => simp only [reserve]; omega
    · intro x y hx hy o k
      have vx := d.shown_live hx
      have vy := d.shown_live hy
      have st := old.step x y vx vy o k
      unfold f
      cases x with
      | L z i =>
        change d.End z i at vx
        have := d.l_interval vx
        cases y with
        | L => simp only [reserve]; omega
        | K u =>
          change d.Valid u at vy
          have := d.after_start h hy
          have := d.pr_mono ((d.lk vx vy).mp k)
          change d.numL z i+1-1 < d.creditLabels pay (K u)+0-1
          omega
        | R w j =>
          change d.End w j at vy
          have := d.pr_mono ((d.lr vx vy).mp k)
          have := d.r_interval vy
          simp only [creditLabels,envelope,reserve]
          omega
      | K | R => cases y <;> simp only [reserve] <;> omega
  have layout : Layout (fun u => u ∈ d.shownBare) Earlier d.shownBare :=
    ⟨fun _ => Iff.rfl, (d.ord_raw.sublist d.bare_sub).filter _⟩
  have := lab.upper (by have := d.top_pos; omega) layout
  rw [bare_score]
  omega

end Data
end RangeLIS.Lower.Whole
