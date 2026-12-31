module

public import RangeLIS.Corridor.ValSweepLane

/-!
# The last boundary, and one step back

`BackAt t m p`: `p` holds the boundaries `t, …, k` of the canonical present path of the midpoint `m`, and its score. `choose` finds the least
best end (`laneEnd_at`); the answer of `points`, a least best end in the opposite direction, is the greatest best predecessor (`BackAt.cons`).
-/

@[expose] public section

namespace RangeLIS.Corridor.Alg.V4

open Steps

variable {n : ℕ} {v : View} {rev : Bool} {m : Mid} {t : ℕ}

structure BackAt (n : ℕ) (v : View) (rev : Bool) (t : ℕ) (m : Mid) (p : Path) : Prop where
  len : p.bd.length + t = v.k + 1
  mem : m.lo v t ≤ bdF p.bd 0 ∧ bdF p.bd 0 ≤ m.hi n t
  last : ∀ j, t + j = v.k → IsLeast (fun z => v.C n rev m.ask.x z + wtA n v rev m.ask z) (max m.ask.x m.ask.job.box.z0)
    m.ask.job.box.z1 (bdF p.bd j)
  back : ∀ j, 1 ≤ t + j → t + j < v.k → IsGreatest
    (fun s => v.P n rev (t + j) m.ask.x s + v.A n rev (t + j) s (bdF p.bd (j + 1))) m.ask.x (bdF p.bd (j + 1)) (bdF p.bd j)
  score : p.score = gain (v.C n rev) (wtA n v rev m.ask) m.ask.job.box m.ask.x

/-! ### The last boundary -/

/-- The runs of a lane at the last boundary, turned to forward coordinates. -/
theorem flip_runs {rs : List Run} {f : ℕ → ℤ} {lo hi : ℕ} (hn : hi ≤ n) (h : Shows rs f (n - hi) (n - lo)) (hl : lo ≤ hi) :
    (∀ r ∈ rs.map (Run.flip n), lo ≤ r.lo ∧ r.lo ≤ r.hi ∧ r.hi ≤ hi ∧ ∀ z, r.lo ≤ z → z ≤ r.hi → f (n - z) = r.val) ∧
      ∀ z, lo ≤ z → z ≤ hi → ∃ r ∈ rs.map (Run.flip n), r.lo ≤ z ∧ z ≤ r.hi := by
  obtain ⟨h1, h2⟩ := covers_mem h.1
  refine ⟨fun r hr => ?_, fun z z1 z2 => ?_⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr
    obtain ⟨q1, q2, q3, q4⟩ := h1 q hq
    simp only [Run.flip]
    refine ⟨by omega, by omega, by omega, fun z z1 z2 => ?_⟩
    rw [← h.2 _ (by omega) (by omega)]
    exact q4 _ (by omega) (by omega)
  · obtain ⟨q, hq, q1, q2⟩ := h2 (n - z) (by omega) (by omega)
    exact ⟨_, List.mem_map_of_mem hq, by simp only [Run.flip]; omega, by simp only [Run.flip]; omega⟩

section
variable {C : Type} {b : Block C}

theorem laneEnd_at (h0 : FactsStmt) (h2 : JobStmt) (F : Frame n b v) (hm : AskOK n b rev m.ask) (R : RowOK n v rev m)
    {L : Lane} (hL : LaneAt n v rev v.k m L) : BackAt n v rev v.k m (laneEnd n (b.selD rev) L).val := by
  obtain ⟨hk, -, -, ⟨hPk, hPk₀⟩, -, ⟨hu, hw⟩, -⟩ := h0 C n b v F rev
  have J := (h2 n (dirW n rev v.old) (v.next n rev) m.ask.job.toReq hu hw hm.1).2.2.2.2
  rw [← F.sel rev, ← hm.2.2.2] at J
  obtain ⟨r1, r2⟩ := flip_runs (R.top _ le_rfl) hL.runs (R.ne _ le_rfl)
  have P := J m.ask.x (L.runs.map (Run.flip n)) (fun z => dif n v rev m v.k (n - z)) (m.lo v v.k) (m.hi n v.k) hm.2.1 hm.2.2.1
    R.box.1 (R.ne _ le_rfl) R.box.2 r1 r2
  have ho : (laneEnd n (b.selD rev) L).val =
      ⟨((choose (b.selD rev) m.ask (L.runs.map (Run.flip n))).val.getD (0, L.ask.job.box.z1)).1,
        [((choose (b.selD rev) m.ask (L.runs.map (Run.flip n))).val.getD (0, L.ask.job.box.z1)).2]⟩ := by
    rw [← hL.ask]; rfl
  rw [ho]
  change Pick _ _ _ (choose (b.selD rev) m.ask (L.runs.map (Run.flip n))).val at P
  rcases hc : (choose (b.selD rev) m.ask (L.runs.map (Run.flip n))).val with _ | p
  · rw [hc] at P
    exact absurd (R.ne _ le_rfl) (not_le.2 P)
  · rw [hc] at P
    obtain ⟨P1, P2⟩ := P
    have e : ∀ z, m.lo v v.k ≤ z → z ≤ m.hi n v.k →
        T (dirW n rev v.old) m.ask.x z + wt (v.next n rev) m.ask.job.toReq z + dif n v rev m v.k (n - z) =
          v.C n rev m.ask.x z + wtA n v rev m.ask z := fun z _ z2 => by
      have h3 : n - (n - z) = z := by have := R.top _ le_rfl; omega
      rw [dif, h3, hPk, hPk₀, wtA, View.C₀]
      ring
    have h4 := R.last (P1.congr e)
    refine ⟨by simp; omega, P1.1, fun j hj => ?_, fun j _ h => by omega, ?_⟩
    · have : j = 0 := by omega
      subst this
      exact h4
    · simp only [Option.getD_some]
      exact P2.trans ((e _ P1.1.1 P1.1.2).trans h4.opt_eq.symm)

end

/-! ### One step back -/

theorem headD0_eq (l : List ℕ) : headD0 l = bdF l 0 := by cases l <;> rfl

/-- The start of the request on the way back lies in its box. -/
theorem BackAt.start {q : Req} (hq : ReqAt n v rev t m q) {p : Path} (hp : BackAt n v rev (t + 1) m p) :
    q.box.x0 ≤ n - headD0 p.bd ∧ n - headD0 p.bd ≤ q.box.x1 := by
  have := hp.mem
  rw [hq.box, headD0_eq]
  simp only
  omega

/-- **One step back.** -/
theorem BackAt.cons (R : RowOK n v rev m) (ht : t < v.k) {u : View} (K : KidOK n v rev t u) {q : Req} (hq : ReqAt n v rev t m q)
    {p : Path} (hp : BackAt n v rev (t + 1) m p) {r : ℤ × ℕ}
    (h : Pick (fun y => u.C n (!rev) (n - headD0 p.bd) y + wt (u.next n (!rev)) q y) (max (n - headD0 p.bd) q.box.z0) q.box.z1 (some r)) :
    BackAt n v rev t m ⟨p.score, (n - r.2) :: p.bd⟩ := by
  obtain ⟨p1, p2⟩ := hp.mem
  have a1 := R.top (t + 1) ht
  have a3 := R.top t ht.le
  have a4 := R.ne t ht.le
  have a6 := R.loS t ht
  have h1 := h.1
  rw [headD0_eq, hq.box] at h1
  simp only at h1
  have e : max (n - bdF p.bd 0) (n - m.hi n t) = n - min (m.hi n t) (bdF p.bd 0) := by omega
  rw [e] at h1
  have g := isGreatest_refl (g := fun s => v.P n rev t m.ask.x s + v.A n rev t s (bdF p.bd 0)) (by omega) (by omega) h1
    fun s s1 s2 => hq.score R ht K (by omega) s1 (by omega)
  refine ⟨?_, ⟨g.1.1, g.1.2.trans (min_le_left _ _)⟩, fun j hj => ?_, fun j j1 j2 => ?_, hp.score⟩
  · have := hp.len
    simp only [List.length_cons]; omega
  · rcases j with _ | j
    · omega
    · exact hp.last j (by omega)
  · rcases j with _ | j
    · exact R.back j1 ht p1 p2 g
    · have := hp.back j (by omega) (by omega)
      have e : t + 1 + j = t + (j + 1) := by omega
      rw [e] at this
      exact this

end RangeLIS.Corridor.Alg.V4
