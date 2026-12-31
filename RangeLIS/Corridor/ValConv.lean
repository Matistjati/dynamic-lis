module

public import RangeLIS.Corridor.ValConvRuns
public import RangeLIS.Corridor.FrozenVal
public import RangeLIS.Corridor.Transfer

/-!
# The change of weights (`ConvStmt`)

`Job.convert` lists the runs of `chg u w q x`: the best snapshot score with the weights of the box, minus the best snapshot score up to
`y` without offsets. On the starts won by the run `h` the first optimum is the optimum over the ends in `h`, plus `h.val`
(`convVal_eq`). The picked run moves to the right with the start (`pick_mono`), and so does the unrestricted least winner. Before that
winner reaches `h.lo` the difference is nondecreasing, from then on nonincreasing (`conv_mon`, from `convertStmt` of `Paths*.lean`).

* `convStmt`: `ConvStmt`, from `RunsAlgStmt` and `JobStmt`.
* `V9.convert_length`: the number of runs is at most twice the number of runs of the request plus the breaks of the function shown.
-/

@[expose] public section

namespace RangeLIS.Corridor.Alg

open Steps

namespace V9

/-- The function that `Job.convert` shows. -/
def chg (u w : Word) (q : Req) (x : ℕ) : ℤ := gain (T u) (wt w q) q.box x - opt (fun z => T u x z + T w z q.y) x q.y

variable {u w : Word} {q : Req} {n : ℕ}

/-- What `JobStmt` says about the picked run, for a start in the box. -/
def PickOK (u w : Word) (q : Req) (pk : ℕ → Run) : Prop := ∀ x, q.box.x0 ≤ x → x ≤ q.box.x1 → pk x ∈ q.runs ∧
  ∃ z, IsLeast (fun z => T u x z + wt w q z) (max x q.box.z0) q.box.z1 z ∧ (pk x).lo ≤ z ∧ z ≤ (pk x).hi

theorem pick_mono (hu : IsTransfer (T u)) (hq : ReqOK n q) {pk : ℕ → Run} (hp : PickOK u w q pk) {x x' : ℕ}
    (h0 : q.box.x0 ≤ x) (h : x ≤ x') (h1 : x' ≤ q.box.x1) : (pk x).lo ≤ (pk x').lo := by
  obtain ⟨a1, z, a2, a3, a4⟩ := hp x h0 (h.trans h1)
  obtain ⟨b1, z', b2, b3, b4⟩ := hp x' (h0.trans h) h1
  have hz : z ≤ z' := a2.mono_start hu h (by omega) le_rfl (le_max_left _ _) b2
  by_contra hc
  have := covers_lt hq.2.2.2 _ b1 _ a1 (not_le.1 hc)
  omega

/-! ### One run -/

/-- The value that `convGo` computes for the run `h`: the difference of `Paths*.lean` and the offset. -/
theorem convVal_val (hu : IsTransfer (T u)) (hw : IsTransfer (T w)) {y i : ℕ} {h : Run} (h1 : h.lo ≤ h.hi) (h2 : h.hi ≤ y)
    (h3 : i ≤ h.hi) : (convVal (splitBuild u w).val y h i).val =
      opt (fun z => T u i z + T w z y) (max i h.lo) h.hi - opt (fun z => T u i z + T w z y) i y + h.val := by
  have e1 := (splitBest_val' hu hw (x := i) (y := y) (lo := h.lo) (hi := h.hi) (by omega)).1
  have e2 := (splitBest_val' hu hw (x := i) (y := y) (lo := i) (hi := y) (by omega)).1
  rw [max_comm, min_eq_left h2] at e1
  rw [max_self, min_self] at e2
  simp only [convVal, runBest, val_bind, val_pure, max_self, min_self]
  rw [e1, e2]; ring

/-- On the starts that `h` wins this is the function shown. -/
theorem convVal_eq (hu : IsTransfer (T u)) (hw : IsTransfer (T w)) (hq : ReqOK n q) {h : Run} (hh : h ∈ q.runs) {x z : ℕ}
    (hz : IsLeast (fun z => T u x z + wt w q z) (max x q.box.z0) q.box.z1 z) (h1 : h.lo ≤ z) (h2 : z ≤ h.hi) :
    (convVal (splitBuild u w).val q.y h x).val = chg u w q x := by
  obtain ⟨-, q2, -, q4⟩ := hq
  obtain ⟨c1, c2, c3⟩ := covers_mem q4 h hh
  have hx := hz.1.1
  have key : opt (fun z => T u x z + T w z q.y) (max x h.lo) h.hi = T u x z + T w z q.y :=
    opt_eq (f := fun z => T u x z + T w z q.y) (by omega) h2 fun s s1 s2 => by
      have := hz.2.1 s (by omega) (by omega)
      simp only [wt, runAt_mem q4 h hh s (by omega) s2, runAt_mem q4 h hh z h1 h2] at this
      linarith
  have hg : gain (T u) (wt w q) q.box x = T u x z + wt w q z := hz.opt_eq
  rw [convVal_val hu hw c2 (c3.trans q2) (by omega), key, chg, hg, wt, runAt_mem q4 h hh z h1 h2]
  ring

/-- The unrestricted least winner. -/
theorem free_isLeast (hu : IsTransfer (T u)) (hw : IsTransfer (T w)) {y i : ℕ} (h : i ≤ y) :
    IsLeast (fun z => T u i z + T w z y) i y (splitBest (splitBuild u w).val i y i y).val.2 := by
  have := (splitBest_val' hu hw (x := i) (y := y) (lo := i) (hi := y) (by omega)).2
  rwa [max_self, min_self] at this

/-- The value of a run rises while the unrestricted winner is left of the run, and falls from then on. -/
theorem conv_mon (hu : IsTransfer (T u)) (hw : IsTransfer (T w)) {y : ℕ} {h : Run} (h1 : h.lo ≤ h.hi) (h2 : h.hi ≤ y)
    {x x' : ℕ} (hx : x ≤ x') (hx' : x' ≤ h.hi) :
    let f := fun i => (splitBest (splitBuild u w).val i y i y).val.2
    let g := fun i => (convVal (splitBuild u w).val y h i).val
    f x ≤ f x' ∧ (f x' < h.lo → g x ≤ g x') ∧ (h.lo ≤ f x → g x' ≤ g x) := by
  intro f g
  obtain ⟨a1, a2, a3⟩ := convertStmt (T u) (T w) h.lo h.hi y x x' (f x) (f x') hu hw h1 h2 hx hx'
    (free_isLeast hu hw (by omega)) (free_isLeast hu hw (by omega))
  simp only at a2 a3
  refine ⟨a1, fun hc => ?_, fun hc => ?_⟩
  · have := a2 hc
    simp only [g]
    rw [convVal_val hu hw h1 h2 (hx.trans hx'), convVal_val hu hw h1 h2 hx']; linarith
  · have := a3 hc
    simp only [g]
    rw [convVal_val hu hw h1 h2 hx', convVal_val hu hw h1 h2 (hx.trans hx')]; linarith

/-! ### All runs -/

theorem convGo_ok (hR : RunsAlgStmt) (hu : IsTransfer (T u)) (hw : IsTransfer (T w)) (hq : ReqOK n q) (sel : Sel)
    (hp : PickOK u w q fun x => (sel.pick x).val) : ∀ (hs : List Run) (l : ℕ), hs.Sublist q.runs → q.box.x0 ≤ l →
    l ≤ q.box.x1 + 1 → (∀ i, l ≤ i → i ≤ q.box.x1 → (sel.pick i).val ∈ hs) →
    Part (convGo (splitBuild u w).val ⟨q, sel⟩ hs l).val (chg u w q) l (q.box.x1 + 1) ∧
      (convGo (splitBuild u w).val ⟨q, sel⟩ hs l).val.length ≤ 2 * hs.length + breaks (chg u w q) l q.box.x1 := by
  intro hs
  induction hs with
  | nil =>
    intro l _ _ hl hm
    have : l = q.box.x1 + 1 := by
      by_contra hc
      have := hm l le_rfl (by omega)
      simp at this
    simp [convGo, Part, this]
  | cons h hs ih =>
    intro l hsub h0 hl hm
    have hh : h ∈ q.runs := hsub.subset (by simp)
    obtain ⟨-, c2, c3⟩ := covers_mem hq.2.2.2 h hh
    have hy : h.hi ≤ q.y := c3.trans hq.2.1
    have hrest : ∀ r ∈ hs, h.hi < r.lo := (List.pairwise_cons.1 ((covers_pairwise hq.2.2.2).sublist hsub)).1
    simp only [convGo, val_bind, val_appendL]
    -- the starts that `h` wins
    obtain ⟨⟨e1, e2⟩, e3, e4⟩ := searchS_cut (fun i => do let r ← sel.pick i; return decide (h.lo < r.lo)) hl
      fun x y a b c d => by
        simp only [val_bind, val_pure, decide_eq_true_eq] at d ⊢
        exact d.trans_le (pick_mono hu hq hp (h0.trans a) b (by omega))
    generalize (TreeAlg.searchS (fun i => do let r ← sel.pick i; return decide (h.lo < r.lo)) l (q.box.x1 + 1)).val = e at *
    simp only [val_bind, val_pure, decide_eq_true_eq, decide_eq_false_iff_not] at e3 e4
    have won : ∀ i, l ≤ i → i < e → (sel.pick i).val = h := fun i a b => by
      rcases List.mem_cons.1 (hm i a (by omega)) with hc | hc
      · exact hc
      · have := hrest _ hc
        have := e3 i a b
        omega
    have wz : ∀ i, l ≤ i → i < e → i ≤ h.hi ∧ (convVal (splitBuild u w).val q.y h i).val = chg u w q i := fun i a b => by
      obtain ⟨-, z, b1, b2, b3⟩ := hp i (h0.trans a) (by omega)
      simp only [won i a b] at b2 b3
      have := b1.1.1
      exact ⟨by omega, convVal_eq hu hw hq hh b1 b2 b3⟩
    -- the first of them whose unrestricted winner is not left of `h`
    obtain ⟨⟨m1, m2⟩, m3, m4⟩ := searchS_cut
      (fun i => do let f ← splitBest (splitBuild u w).val i q.y i q.y; return decide (h.lo ≤ f.2)) e1 fun x y a b c d => by
        simp only [val_bind, val_pure, decide_eq_true_eq] at d ⊢
        exact d.trans (conv_mon hu hw c2 hy b (wz y (by omega) c).1).1
    generalize (TreeAlg.searchS
      (fun i => do let f ← splitBest (splitBuild u w).val i q.y i q.y; return decide (h.lo ≤ f.2)) l e).val = m at *
    simp only [val_bind, val_pure, decide_eq_true_eq, decide_eq_false_iff_not, not_le] at m3 m4
    obtain ⟨u1, u2⟩ := monoRuns_part hR (convVal (splitBuild u w).val q.y h) m1
      (Or.inl fun x y a b c => (conv_mon hu hw c2 hy b (wz y (by omega) (by omega)).1).2.1 (m3 y (by omega) c))
    obtain ⟨v1, v2⟩ := monoRuns_part hR (convVal (splitBuild u w).val q.y h) m2
      (Or.inr fun x y a b c => (conv_mon hu hw c2 hy b (wz y (by omega) c).1).2.2 (m4 x a (by omega)))
    obtain ⟨r1, r2⟩ := ih e ((List.sublist_cons_self h hs).trans hsub) (h0.trans e1) e2 fun i a b => by
      rcases List.mem_cons.1 (hm i (by omega) b) with hc | hc
      · have := e4 i a (by omega)
        rw [hc] at this; omega
      · exact hc
    refine ⟨(u1.congr fun x a b => (wz x a (by omega)).2).append
      ((v1.congr fun x a b => (wz x (by omega) b).2).append r1), ?_⟩
    -- the number of runs
    have k1 : breaks (fun x => (convVal (splitBuild u w).val q.y h x).val) l (m - 1) ≤ breaks (chg u w q) l (m - 1) := by
      rcases m1.eq_or_lt with rfl | hlt
      · simp [breaks]
      · exact (breaks_congr fun x a b => (wz x a (by omega)).2).le
    have k2 : breaks (fun x => (convVal (splitBuild u w).val q.y h x).val) m (e - 1) ≤ breaks (chg u w q) m (e - 1) := by
      rcases m2.eq_or_lt with rfl | hlt
      · simp [breaks]
      · exact (breaks_congr fun x a b => (wz x (by omega) (by omega)).2).le
    have k3 : breaks (chg u w q) l (m - 1) + breaks (chg u w q) m (e - 1) ≤ breaks (chg u w q) l (e - 1) :=
      breaks_add_le _ m1 (by omega) (by omega)
    have k4 : breaks (chg u w q) l (e - 1) + breaks (chg u w q) e q.box.x1 ≤ breaks (chg u w q) l q.box.x1 :=
      breaks_add_le _ e1 (by omega) (by omega)
    simp only [List.length_append, List.length_cons]
    omega

end V9

/-- The runs of `Job.convert`, and how many. -/
theorem V9.convert_ok (h1 : RunsAlgStmt) (h2 : JobStmt) {n : ℕ} {u w : Word} {q : Req} (hu : u.Nodup) (hw : w.Nodup)
    (hq : ReqOK n q) : Shows ((mkJob (splitBuild u w).val q).val.convert (splitBuild u w).val).val (V9.chg u w q) q.box.x0 q.box.x1 ∧
      ((mkJob (splitBuild u w).val q).val.convert (splitBuild u w).val).val.length ≤
        2 * q.runs.length + breaks (V9.chg u w q) q.box.x0 q.box.x1 := by
  obtain ⟨a1, -, -, a4, -⟩ := h2 n u w q hu hw hq
  generalize (mkJob (splitBuild u w).val q).val = J at *
  obtain ⟨q', sel⟩ := J
  obtain rfl : q' = q := a1
  have hx := hq.1.1
  obtain ⟨b1, b2⟩ := V9.convGo_ok h1 (transferStmt u hu) (transferStmt w hw) hq sel a4 q'.runs q'.box.x0 (List.Sublist.refl _)
    le_rfl (by omega) fun i a b => (a4 i a b).1
  rcases b1 with ⟨b1, -⟩ | ⟨-, b1⟩
  · omega
  · exact ⟨b1, b2⟩

theorem convStmt (h1 : RunsAlgStmt) (h2 : JobStmt) : ConvStmt :=
  fun _ _ _ _ hu hw hq => (V9.convert_ok h1 h2 hu hw hq).1

/-- At most two runs for every run of the request, and one for every break of the function shown. -/
theorem V9.convert_length (h1 : RunsAlgStmt) (h2 : JobStmt) {n : ℕ} {u w : Word} {q : Req} (hu : u.Nodup) (hw : w.Nodup)
    (hq : ReqOK n q) : ((mkJob (splitBuild u w).val q).val.convert (splitBuild u w).val).val.length ≤ 2 * q.runs.length +
      breaks (fun x => gain (T u) (wt w q) q.box x - opt (fun z => T u x z + T w z q.y) x q.y) q.box.x0 q.box.x1 :=
  (V9.convert_ok h1 h2 hu hw hq).2

end RangeLIS.Corridor.Alg
