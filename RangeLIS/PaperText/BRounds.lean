import RangeLIS.PaperText.BLevel

set_option linter.style.longLine false

/-!
# Section "Ends and gains": lem:rounds (Section 17 of paper 1)

A part is a request with an interval of its starts (library: `Part`, with `lo`, `hi`, and in `job` the request with its request selector). The parts of the
first round are all starts of the undecided boxes (`W6.firstOf`), and `nextParts` are the halves of the parts that are not done (`W6.nextOf`, the
program is `profGo`). `gainDiff` is `g - g⁰`.
-/

namespace RangeLIS.PaperText.B

open RangeLIS.Corridor RangeLIS.Corridor.Alg

/-- `g - g⁰` for the request `q`. -/
def gainDiff (n : ℕ) (v : Alg.View) (rev : Bool) (q : Req) (x : ℕ) : ℤ := gP n v rev q x - gS n v rev q x

/-- One round for the parts `qs`: the four paths of every part (`panes`), the verdict (`agree`: all boxes at the children are decided, and `g - g⁰` has the
same value at both ends), and the halves of all parts that are not done. -/
def nextParts (n j : ℕ) (b : Blk j) (rev : Bool) (qs : List Part) : List Part :=
  let ps := (panes (lvlAt n j) b rev (partAsks qs).val).val
  W6.nextOf (qs.zip (ps.zip (agree (lvlAt n j) b rev ps).val))
/-- The parts of round `r`. -/
def partsAt (n j : ℕ) (b : Blk j) (rev : Bool) (qs : List Part) : ℕ → List Part
  | 0 => qs
  | r + 1 => nextParts n j b rev (partsAt n j b rev qs r)

/-- The parts of the first round: the requests whose box is undecided, with all starts. `vs` are the answers of Screen. -/
def firstParts {j : ℕ} (b : Blk j) (rev : Bool) (qs : List Req) (vs : List (Option ℤ)) : List Part := W6.firstOf b rev (qs.zip vs)

/-- The state of round `r`: the parts are correct and ordered, have at most `⌈(n+1)/2^r⌉` starts, are at most `(4u'+8)d`, and contain at most `4d`
breaks of `g - g⁰` together. -/
structure RoundOK (n j : ℕ) (b : Blk j) (v : Alg.View) (rev : Bool) (r : ℕ) (qs : List Part) : Prop where
  ok : ∀ p ∈ qs, V6.PartOK n b rev p
  size : ∀ p ∈ qs, (p.hi + 1 - p.lo) * 2 ^ r < n + 1 + 2 ^ r
  ord : qs.Pairwise V6.PLe
  len : qs.length ≤ (4 * uc j + 8) * v.d
  pot : W6.pot n v rev qs ≤ 4 * v.d

theorem halves_size {s r N t : ℕ} (h : s * 2 ^ r < N + 2 ^ r) (ht : 2 * t ≤ s + 1) : t * 2 ^ (r + 1) < N + 2 ^ (r + 1) := by
  have h1 := Nat.mul_le_mul_right (2 ^ r) ht
  rw [Nat.add_mul, one_mul] at h1
  rw [pow_succ]
  have e : t * (2 ^ r * 2) = 2 * t * 2 ^ r := by ring
  omega

theorem RoundOK.next {n j : ℕ} {b : Blk j} {v : Alg.View} (h : Is n j b v) {rev : Bool} {r : ℕ} {qs : List Part} (R : RoundOK n j b v rev r qs) :
    RoundOK n j b v rev (r + 1) (nextParts n j b rev qs) := by
  obtain ⟨K, M, D, F, H, hF, -⟩ := exists_ctx h 0
  rcases eq_or_ne qs [] with rfl | hne
  · have e : nextParts n j b rev [] = [] := by simp [nextParts, W6.nextOf]
    rw [e]
    exact ⟨by simp, by simp, List.Pairwise.nil, Nat.zero_le _, by simp [W6.pot]⟩
  obtain ⟨l1, l2, l3, -⟩ := W6.round_ok (rev := rev) H hF hne R.ok R.ord R.len R.pot
  unfold nextParts
  simp only at l1 l2 l3 ⊢
  generalize (panes (lvlAt n j) b rev (partAsks qs).val).val = ps at *
  generalize (agree (lvlAt n j) b rev ps).val = os at *
  have g1 : qs.length = (ps.zip os).length := by rw [List.length_zip]; omega
  have hm : ∀ t ∈ (qs.zip (ps.zip os)).filter fun t => (partVal t).isNone, t.1 ∈ qs ∧ t.1.lo ≠ t.1.hi := fun t ht => by
    obtain ⟨c, c'⟩ := List.mem_filter.1 ht
    exact ⟨(List.of_mem_zip c).1, V6.partVal_none (Option.isNone_iff_eq_none.1 c')⟩
  have hp : (qs.zip (ps.zip os)).Pairwise fun t t' => V6.PLe t.1 t'.1 := by
    rw [← List.pairwise_map, List.map_fst_zip g1.le]; exact R.ord
  have hh : ∀ p ∈ W6.nextOf (qs.zip (ps.zip os)), V6.PartOK n b rev p ∧ (p.hi + 1 - p.lo) * 2 ^ (r + 1) < n + 1 + 2 ^ (r + 1) := fun p hp => by
    obtain ⟨t, ht, hp⟩ := List.mem_flatMap.1 hp
    obtain ⟨c, c'⟩ := hm t ht
    have k := R.ok _ c
    have big : 2 * (t.1.hi + 1 - t.1.lo) ≤ 2 ^ (2 * (t.1.hi + 1 - t.1.lo) + 1) :=
      (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _))
    have hk := V6.half_ok k big c'
    have hs := R.size _ c
    have hle := k.2.2.2.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨hk.1.1, halves_size hs (by simp only [V6.halfL]; omega)⟩
    · exact ⟨hk.2.1, halves_size hs (by simp only [V6.halfR]; omega)⟩
  exact ⟨fun p hp => (hh p hp).1, fun p hp => (hh p hp).2,
    V6.halves_pairwise (fun t ht => ⟨R.ok _ (hm t ht).1, (hm t ht).2⟩) (hp.sublist List.filter_sublist), (W6.nextOf_length qs ps os).trans l3,
    (W6.pot_nextOf (fun p hp => (R.ok p hp).2.2.2.1) g1).trans R.pot⟩

theorem firstParts_ok {n j : ℕ} {b : Blk j} {v : Alg.View} (h : Is n j b v) (rev : Bool) {qs : List Req} (ho : OrderedBoxes (qs.map Req.box))
    (hq : ∀ q ∈ qs, ReqOK n q) :
    RoundOK n j b v rev 0 (firstParts b rev qs ((ops n j).screen b rev (qs.map Req.box)).val) ∧
    (firstParts b rev qs ((ops n j).screen b rev (qs.map Req.box)).val).length ≤ u j * v.d := by
  have hb : ∀ q ∈ qs.map Req.box, q.Good ∧ q.z1 ≤ n := fun q hq' => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hq'
    exact ⟨(hq a ha).1, (hq a ha).2.1.trans (hq a ha).2.2.1⟩
  have hs := ho.pairwise fun q hq => (hb q hq).1
  obtain ⟨c1, c2⟩ := thm_contract_a h rev _ ho hb
  generalize ((ops n j).screen b rev (qs.map Req.box)).val = vs at c1 c2 ⊢
  have hl : qs.length = vs.length := by simpa using c1.length_eq
  have hh := W6.hard_pairwise hl (List.pairwise_map.1 hs)
  have len : (firstParts b rev qs vs).length ≤ u j * v.d := by
    rw [firstParts, W6.firstOf, List.length_map]; exact (W6.hard_le qs vs).trans c2
  refine ⟨⟨fun p hp => ?_, fun p hp => ?_, ?_, len.trans (Nat.mul_le_mul_right _ ?_), ?_⟩, len⟩
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp
    have k := hq t.1 (W6.mem_hard ht)
    exact ⟨k, rfl, le_rfl, k.1.1, le_rfl⟩
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp
    have k := hq t.1 (W6.mem_hard ht)
    have a3 := k.1.2.2.2; have a4 := k.2.1; have a5 := k.2.2.1
    simp only [pow_zero, mul_one]; omega
  · rw [firstParts, W6.firstOf, List.pairwise_map]
    exact hh.imp fun hle => .inr hle
  · cases j with
    | zero => decide
    | succ j => simp only [uc, u]; omega
  · have g := W6.gain_breaks (is_frame h) rev (qs := ((qs.zip vs).filter fun t => t.2.isNone).map Prod.fst) (fun q hq' => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hq'
      exact hq t.1 (W6.mem_hard ht)) (by rw [List.map_map, List.pairwise_map]; exact hh)
    rw [List.map_map] at g
    rw [W6.pot, firstParts, W6.firstOf, List.map_map]
    exact g

theorem partsAt_ok {n j : ℕ} {b : Blk j} {v : Alg.View} (h : Is n j b v) {rev : Bool} {qs : List Part} (R : RoundOK n j b v rev 0 qs) :
    ∀ r, RoundOK n j b v rev r (partsAt n j b rev qs r)
  | 0 => R
  | r + 1 => (partsAt_ok h R r).next h

end RangeLIS.PaperText.B

namespace RangeLIS.PaperText

open RangeLIS.Corridor RangeLIS.Corridor.Alg B

variable {n j : ℕ} {b : Blk j} {v : Alg.View}

/-- "If Screen returns `c` for the box `X × Z` of a request, then `C = C⁰ + c` on its feasible pairs. So `g(x) = g⁰(x) + c` …, with the same optimal ends"
(sections "Ends" and "Gains"). -/
theorem gain_of_screened (n : ℕ) (v : Alg.View) (rev : Bool) {q : Req} (hq : ReqOK n q) {c : ℤ} (hc : Const (dl n v rev) q.box c) {x : ℕ}
    (h1 : q.box.x0 ≤ x) (h2 : x ≤ q.box.x1) :
    gP n v rev q x = gS n v rev q x + c ∧
    ∀ z, Corridor.IsLeast (fun z => v.C n rev x z + wt (v.next n rev) q z) (max x q.box.z0) q.box.z1 z ↔
      Corridor.IsLeast (fun z => v.C₀ n rev x z + wt (v.next n rev) q z) (max x q.box.z0) q.box.z1 z := by
  have hb : max x q.box.z0 ≤ q.box.z1 := max_le (h2.trans hq.1.2.2.2) hq.1.2.1
  have e : ∀ z, max x q.box.z0 ≤ z → z ≤ q.box.z1 → v.C n rev x z = v.C₀ n rev x z + c := fun z a1 a2 => by
    have := hc x z h1 h2 ((le_max_right _ _).trans a1) a2 ((le_max_left _ _).trans a1)
    simp only [dl] at this; linarith
  have key : ∀ z, Corridor.IsLeast (fun z => v.C n rev x z + wt (v.next n rev) q z) (max x q.box.z0) q.box.z1 z ↔
      Corridor.IsLeast (fun z => v.C₀ n rev x z + wt (v.next n rev) q z) (max x q.box.z0) q.box.z1 z := fun z => by
    constructor
    · rintro ⟨a, a2, a3⟩
      refine ⟨a, fun t t1 t2 => ?_, fun t t1 t2 => ?_⟩
      · have := a2 t t1 t2; simp only [e t t1 t2, e z a.1 a.2] at this; linarith
      · have := a3 t t1 t2; simp only [e t t1 (t2.le.trans a.2), e z a.1 a.2] at this; linarith
    · rintro ⟨a, a2, a3⟩
      refine ⟨a, fun t t1 t2 => ?_, fun t t1 t2 => ?_⟩
      · have := a2 t t1 t2; simp only [e t t1 t2, e z a.1 a.2]; linarith
      · have := a3 t t1 t2; simp only [e t t1 (t2.le.trans a.2), e z a.1 a.2]; linarith
  refine ⟨?_, key⟩
  obtain ⟨z, hz⟩ := exists_isLeast (fun z => v.C n rev x z + wt (v.next n rev) q z) hb
  have h3 := hz.opt_eq
  have h4 := ((key z).1 hz).opt_eq
  unfold gP gS gain
  rw [h3, h4, e z hz.1.1 hz.1.2]; ring

/-- The rounds return `g - g⁰` for all parts of the first round, if there are `f+1` rounds with `n+1 ≤ 2^f`. -/
theorem rounds_right (h : Is n j b v) (rev : Bool) {qs : List Req} (ho : OrderedBoxes (qs.map Req.box)) (hq : ∀ q ∈ qs, ReqOK n q) {f : ℕ}
    (hf : n + 1 ≤ 2 ^ f) :
    let P₀ := firstParts b rev qs ((ops n j).screen b rev (qs.map Req.box)).val
    List.Forall₂ (fun (p : Part) rs => Covers rs p.lo p.hi ∧ ∀ x, p.lo ≤ x → x ≤ p.hi → runAt rs x = gainDiff n v rev p.job.toReq x) P₀
      (profGo (lvlAt n j) b rev (f + 1) P₀).val := by
  intro P₀
  obtain ⟨K, M, D, F, H, hF, -⟩ := exists_ctx h 0
  obtain ⟨R, -⟩ := firstParts_ok h rev ho hq
  refine V6.profGo_spec factsStmt canonOptStmt (agreeStmt factsStmt) H.good H.pathsG hF rev (f + 1) P₀ (fun p hp => ⟨R.ok p hp, ?_⟩) R.ord
  have := R.size p hp
  rw [pow_zero, mul_one] at this
  rw [pow_succ]; omega

/-- The number of rounds that the program of Gains allows (`profilesWith` of the library) is at most `L+1`, and it is enough. -/
theorem rounds_program (h : Is n j b v) (rev : Bool) {qs : List Req} (ho : OrderedBoxes (qs.map Req.box)) (hq : ∀ q ∈ qs, ReqOK n q) :
    (log2S (n + 1)).val + 2 ≤ L n + 1 ∧
    let P₀ := firstParts b rev qs ((ops n j).screen b rev (qs.map Req.box)).val
    List.Forall₂ (fun (p : Part) rs => Covers rs p.lo p.hi ∧ ∀ x, p.lo ≤ x → x ≤ p.hi → runAt rs x = gainDiff n v rev p.job.toReq x) P₀
      (profGo (lvlAt n j) b rev ((log2S (n + 1)).val + 2) P₀).val := by
  rw [(SqrtAlg.log2S_spec (n + 1)).1]
  exact ⟨by rw [L_eq]; unfold lg; have := Nat.log_mono_right (b := 2) (by omega : n + 1 ≤ n + 2); omega,
    rounds_right h rev ho hq (f := Nat.log 2 (n + 1) + 1) (Nat.lt_pow_succ_log_self (by norm_num) _).le⟩

/-- lem:rounds. "The result is correct. There are at most `L+1` rounds, and each has at most `8ud` parts." `P₀` are the parts of the first round. The parts:
(1) for every part of `P₀`, that is, for every undecided box with all its starts, the rounds return `g - g⁰` as a list of runs that covers the starts (for the
other boxes see `gain_of_screened`); (2) every round has at most `8ud` parts, the first one at most `ud`; (3) round `L+1` has no parts, so the rounds
are `0, …, L`; (4) a part of round `r` has at most `⌈(n+1)/2^r⌉` starts. `profGo … (L+1)` does at most `L+1` rounds. Difference: none.
(The program itself allows `⌊log₂(n+1)⌋+2 ≤ L+1` rounds; that this is enough is `rounds_program`.) -/
theorem lem_rounds (h : Is n j b v) (rev : Bool) (qs : List Req) (ho : OrderedBoxes (qs.map Req.box)) (hq : ∀ q ∈ qs, ReqOK n q) :
    let P₀ := firstParts b rev qs ((ops n j).screen b rev (qs.map Req.box)).val
    List.Forall₂ (fun (p : Part) rs => Covers rs p.lo p.hi ∧ ∀ x, p.lo ≤ x → x ≤ p.hi → runAt rs x = gainDiff n v rev p.job.toReq x) P₀
      (profGo (lvlAt n j) b rev (L n + 1) P₀).val ∧
    (P₀.length ≤ u j * v.d ∧ ∀ r, (partsAt n j b rev P₀ r).length ≤ 8 * u j * v.d) ∧
    partsAt n j b rev P₀ (L n + 1) = [] ∧
    ∀ r, ∀ p ∈ partsAt n j b rev P₀ r, p.lo ≤ p.hi ∧ p.hi + 1 - p.lo ≤ (n + 1 + 2 ^ r - 1) / 2 ^ r := by
  intro P₀
  obtain ⟨K, M, D, F, H, hF, -⟩ := exists_ctx h 0
  obtain ⟨R, hl⟩ := firstParts_ok h rev ho hq
  have hn := (lg_bounds n).2.1
  rw [← L_eq] at hn
  have R' := partsAt_ok h R
  refine ⟨?_, ⟨hl, fun r => (R' r).len.trans (uc_bound j v.d)⟩, ?_, fun r p hp => ⟨((R' r).ok p hp).2.2.2.1, ?_⟩⟩
  · exact rounds_right h rev ho hq (by omega)
  · refine List.eq_nil_iff_forall_not_mem.2 fun p hp => ?_
    obtain ⟨t, ht, hp⟩ := List.mem_flatMap.1 hp
    obtain ⟨c, c'⟩ := List.mem_filter.1 ht
    have c := (List.of_mem_zip c).1
    have c' := V6.partVal_none (Option.isNone_iff_eq_none.1 c')
    have k1 := ((R' (L n)).ok _ c).2.2.2.1
    have k2 := (R' (L n)).size _ c
    have k3 : (t.1.hi + 1 - t.1.lo) * 2 ^ L n < 2 * 2 ^ L n := by omega
    have := lt_of_mul_lt_mul_right k3 (Nat.zero_le _)
    omega
  · rw [Nat.le_div_iff_mul_le (by positivity)]
    have := (R' r).size p hp
    omega

end RangeLIS.PaperText
