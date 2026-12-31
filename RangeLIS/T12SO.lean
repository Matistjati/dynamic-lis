module

public import RangeLIS.T12SODefs
public import RangeLIS.StaticMain

/-!
# The quoted density theorem, proved from the static oracle SO

A part of a larger file of the development: only what the theorems and tests of this project use, `pi_eq`,
`domCnt_eq_rsum`, `domCnt_eq_dfc`, `pts_map_snd`, `seg_nil`, `seg_cut`, `filt_le`, `filt`, `vals_seg_length_le`,
`t12_identity_arr`, `mem_pi`, `one_le_fst` and 4 more.
-/

@[expose] public section

namespace RangeLIS

open SV

namespace T12

/-- `Π` is the point list of the kernel row view. -/
theorem pi_eq (a : Arr) : (t12Pi a).1 = ptsR (sKernel a).1.1 := rfl

theorem domCnt_eq_rsum (V : View) (i j : ℕ) : domCnt (ptsR V) i j = rsum V (i + 1) (j + 1) := by
  rw [rsum_eq_cntQ]
  unfold domCnt cntQ
  rw [List.countP_eq_length_filter]
  congr 1

/-- The count is the deficiency of the window at the root. -/
theorem domCnt_eq_dfc (a : Arr) (i j : ℕ) :
    domCnt (t12Pi a).1 i j = dfc a.length (pts a 0 (a.length - 1)) i j := by
  rw [pi_eq, domCnt_eq_rsum]
  exact (sKernel_inv a).rsum_eq i j

theorem pts_map_snd (a : Arr) {i j : ℕ} (h : 1 ≤ j) :
    (pts a i (j - 1)).map Prod.snd = vals (seg a i j) := by
  rw [vals_seg, pts, List.map_filterMap, show j - 1 + 1 - i = j - i by omega]
  congr 1
  funext t
  cases get a t <;> rfl

theorem seg_nil (a : Arr) {i j : ℕ} (h : j ≤ i) : seg a i j = [] := by
  unfold seg
  apply List.drop_eq_nil_of_le
  simp only [List.length_take]; omega

theorem seg_cut (a : Arr) (i : ℕ) {j : ℕ} (h : a.length ≤ j) : seg a i j = seg a i a.length := by
  unfold seg
  rw [List.take_of_length_le h, List.take_of_length_le le_rfl]

theorem filt_le (a : Arr) {i j : ℕ} (hj : j ≤ a.length) :
    ((pts a 0 (a.length - 1)).filter (inPos i j)).map Prod.snd = vals (seg a i j) := by
  rcases Nat.lt_or_ge i j with hij | hij
  · have := filter_inPos_pts a (l := i) (r := j - 1) (by omega)
    rw [show j - 1 + 1 = j by omega] at this
    rw [this, pts_map_snd a (by omega)]
  · rw [seg_nil a hij]
    have : (pts a 0 (a.length - 1)).filter (inPos i j) = [] := by
      apply List.filter_eq_nil_iff.2
      intro p _; simp only [inPos, decide_eq_true_eq]; omega
    rw [this]; rfl

/-- The present values of the window, read from the root's point list. -/
theorem filt (a : Arr) (i j : ℕ) :
    ((pts a 0 (a.length - 1)).filter (inPos i j)).map Prod.snd = vals (seg a i j) := by
  rcases Nat.lt_or_ge a.length j with hj | hj
  · have : (pts a 0 (a.length - 1)).filter (inPos i j) =
        (pts a 0 (a.length - 1)).filter (inPos i a.length) := by
      apply List.filter_congr
      intro p hp
      have := lt_length_of_get (get_of_mem_pts hp)
      simp only [inPos]
      apply decide_eq_decide.2; omega
    rw [this, filt_le a le_rfl, seg_cut a i hj.le]
  · exact filt_le a hj

theorem vals_seg_length_le (a : Arr) (i j : ℕ) : (vals (seg a i j)).length ≤ a.length := by
  refine (List.length_filterMap_le _ _).trans ?_
  simp only [seg, List.length_drop, List.length_take]; omega

end T12

open T12 in
/-- **(a), general arrays.** For every array and ALL `i`, `j`: the number of present cells among
the 0-based cells `i .. j−1` minus their LIS is the number of points of `Π` with `p ≥ i+1` and
`q ≤ j`. -/
theorem t12_identity_arr (a : Arr) (i j : ℕ) :
    (vals (seg a i j)).length - lis (vals (seg a i j)) = domCnt (t12Pi a).1 i j := by
  rw [domCnt_eq_dfc]
  unfold dfc cntP posC
  rw [← List.length_map (f := Prod.snd), filt]
  rw [min_eq_left ((lis_le_length _).trans (vals_seg_length_le a i j))]

namespace T12

theorem mem_pi {a : Arr} {x : ℕ × ℕ} (hx : x ∈ (t12Pi a).1) : (x.1, some x.2) ∈ (sKernel a).1.1 :=
  mem_ptsR.1 (by rw [← pi_eq]; exact hx)

theorem one_le_fst {a : Arr} {x : ℕ × ℕ} (hx : x ∈ (t12Pi a).1) : 1 ≤ x.1 := by
  have hm : x.1 ∈ (sKernel a).1.1.map Prod.fst := List.mem_map.2 ⟨_, mem_pi hx, rfl⟩
  rw [(sKernel_inv a).rows] at hm
  obtain ⟨p, _, hp⟩ := List.mem_map.1 hm
  omega

theorem len_le_one {l : List ℤ} (h : l.length ≤ 1) : l.length - lis l = 0 := by
  match l, h with
  | [], _ => rfl
  | [v], _ => rw [SD.lis_single]; rfl

theorem ptsR_fst_lt {R : View} (hR : (R.map Prod.fst).Pairwise (· < ·)) :
    ((ptsR R).map Prod.fst).Pairwise (· < ·) := by
  rw [List.pairwise_map] at hR
  rw [ptsR, List.pairwise_map]
  refine List.Pairwise.filterMap _ ?_ hR
  rintro ⟨u, ou⟩ ⟨w, ow⟩ huw p hp q hq
  cases ou <;> cases ow <;> simp at hp hq
  subst hp hq; simpa using huw

theorem ptsR_snd (R : View) : (ptsR R).map Prod.snd = R.filterMap Prod.snd := by
  induction R with
  | nil => rfl
  | cons e R ih =>
    obtain ⟨r, o⟩ := e
    cases o with
    | none => simpa [ptsR] using ih
    | some c =>
      simp only [ptsR, List.filterMap_cons, Option.map_some, List.map_cons] at ih ⊢
      rw [ih]

end T12

open T12 in
/-- **Support.** Every point has `1 ≤ p < q ≤ n`; the `p` strictly increase along `Π` and the
`q` are distinct. -/
theorem t12_support_arr (a : Arr) :
    (∀ x ∈ (t12Pi a).1, 1 ≤ x.1 ∧ x.1 < x.2 ∧ x.2 ≤ a.length) ∧
    ((t12Pi a).1.map Prod.fst).Pairwise (· < ·) ∧ ((t12Pi a).1.map Prod.snd).Nodup := by
  have hinv := sKernel_inv a
  have hlab : (labs (pts a 0 (a.length - 1))).Pairwise (· < ·) :=
    SD.labs_pairwise (pts_pairwise _ _ _)
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · have h1 := one_le_fst hx
    obtain ⟨p, q⟩ := x
    simp only at h1 ⊢
    refine ⟨h1, ?_, ?_⟩
    · -- a point with `q ≤ p` would be counted in the one-cell window `p−1 .. p−1`
      by_contra hc
      have hpos : 0 < domCnt (t12Pi a).1 (p - 1) p := by
        unfold domCnt
        apply List.length_pos_of_mem (a := (p, q))
        rw [List.mem_filter]
        refine ⟨hx, ?_⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
      rw [← t12_identity_arr, len_le_one] at hpos
      · exact lt_irrefl _ hpos
      · refine (List.length_filterMap_le _ _).trans ?_
        simp only [seg, List.length_drop, List.length_take]; omega
    · -- a point with `q > n` would make the windows ending at `q` and at `n` differ
      by_contra hc
      have he : domCnt (t12Pi a).1 (p - 1) q = domCnt (t12Pi a).1 (p - 1) a.length := by
        rw [← t12_identity_arr, ← t12_identity_arr, seg_cut a _ (by omega : a.length ≤ q)]
      have hs := len_filter_split (t12Pi a).1
        (fun pq => decide (p - 1 + 1 ≤ pq.1) && decide (pq.2 ≤ q))
        (fun pq => decide (p - 1 + 1 ≤ pq.1) && decide (pq.2 ≤ a.length))
        (fun pq => decide (p - 1 + 1 ≤ pq.1) && decide (a.length < pq.2) && decide (pq.2 ≤ q))
        (by
          intro e _
          by_cases h1 : p - 1 + 1 ≤ e.1 <;> by_cases h2 : e.2 ≤ a.length <;>
            by_cases h3 : e.2 ≤ q <;> simp [h1, h2, h3] <;> omega)
        (by intro e _; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)
      have hpos : 0 < ((t12Pi a).1.filter
          (fun pq => decide (p - 1 + 1 ≤ pq.1) && decide (a.length < pq.2) &&
            decide (pq.2 ≤ q))).length := by
        apply List.length_pos_of_mem (a := (p, q))
        rw [List.mem_filter]
        refine ⟨hx, ?_⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
      unfold domCnt at he
      omega
  · rw [pi_eq]
    exact ptsR_fst_lt (hinv.rows ▸ hlab)
  · rw [pi_eq, ptsR_snd]
    exact SD.partners_nodup hinv.transp (hinv.rows ▸ SD.nodup_of_lt hlab)
      (hinv.cols ▸ SD.nodup_of_lt hlab)

end RangeLIS
