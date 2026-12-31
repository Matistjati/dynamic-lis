module

public import RangeLIS.Corridor.ValJobSel
public import RangeLIS.Corridor.Transfer

/-!
# One weighted box

`best_ok`: the visit of the tree for an interval of ends. Proves `jobStmt` (and imports `runsAlgStmt`).
-/

@[expose] public section

namespace RangeLIS.Corridor.Alg

open Steps

namespace V1

section Best

variable {δ : ℕ → ℤ} {R : List Run} {y : ℕ} {u w : Word}

theorem best_ok (hu : IsTransfer (T u)) (hw : IsTransfer (T w)) {i lo hi : ℕ} (hil : i ≤ lo) : ∀ {t : Sel} {L H : ℕ},
    SelOK δ R (score u w y δ) y t L H →
    Pick (score u w y δ i) (max lo L) (min hi H) (t.best (splitBuild u w).val y i lo hi).val
  | .one r, L, H, h => by
    obtain ⟨h1, h2, h3, h4⟩ := h
    simp only [Sel.best, val_bind, val_ite, val_pure]
    split_ifs with hc
    · have := runBest_ok (i := i) hu hw h4 (by omega : max (max lo r.lo) i ≤ min hi r.hi)
      rw [show max (max lo r.lo) i = max lo L by omega, h2] at this
      exact this
    · change min hi H < max lo L
      omega
  | .two cut l h' a b, L, H, h => by
    have h0 := h
    obtain ⟨rfl, rfl, ⟨m, m1, m2, ha, hb⟩, -⟩ := h
    simp only [Sel.best, val_bind, val_ite, val_pure]
    split_ifs with c1 c2
    · change min hi _ < max lo _
      omega
    · have hp := h0.pick i (by omega)
      have := runBest_pick (lo := lo) (hi := hi) hu hw hp (c2.1.trans hp.2.1) (hp.2.2.1.trans c2.2)
      -- the interval is the whole node
      rw [show max lo l = l by omega, show min hi h' = h' by omega]
      rwa [show max i l = l by omega] at this
    · have p1 := pick_iff.1 (best_ok (hi := hi) hu hw hil ha)
      have p2 := pick_iff.1 (best_ok (hi := hi) hu hw hil hb)
      exact pick_iff.2 ((better_ok p1 p2).congr (fun z => by omega) fun _ _ => rfl)

end Best

variable {n : ℕ} {u w : Word} {q : Req}

/-- The selector of a request is right. -/
theorem mkJob_ok (hu : IsTransfer (T u)) (hw : IsTransfer (T w)) (hq : ReqOK n q) :
    SelOK (runAt q.runs) q.runs (score u w q.y (runAt q.runs)) q.y (mkJob (splitBuild u w).val q).val.sel q.box.z0 q.box.z1 := by
  obtain ⟨-, h1, -, h2⟩ := hq
  obtain ⟨h3, h4⟩ := sh_runAt h2
  simp only [mkJob, val_bind, val_lenL, val_pure, (SqrtAlg.log2S_spec _).1]
  exact mkSel_ok hu hw _ _ _ _ (Nat.lt_pow_succ_log_self Nat.one_lt_two _).le h3 h4 fun r hr => by
    obtain ⟨-, -, c, d⟩ := h3.mem r hr
    exact ⟨hr, c.trans h1, d⟩

theorem choose_ok {F f : ℕ → ℤ} {S : Split} {a : Ask} {lo hi : ℕ}
    (hb : ∀ l h, lo ≤ l → l ≤ h → h ≤ hi → Pick F l h (a.job.best S a.x l h).val) : ∀ rs : List Run,
    (∀ r ∈ rs, lo ≤ r.lo ∧ r.lo ≤ r.hi ∧ r.hi ≤ hi ∧ ∀ z, r.lo ≤ z → z ≤ r.hi → f z = r.val) →
    BestOn (fun z => F z + f z) (fun z => ∃ r ∈ rs, r.lo ≤ z ∧ z ≤ r.hi) (choose S a rs).val
  | [], _ => by simp [choose, BestOn]
  | r :: rs, h => by
    obtain ⟨h1, h2, h3, h4⟩ := h r List.mem_cons_self
    have p1 := ((pick_iff.1 (hb r.lo r.hi h1 h2 h3)).add r.val).congr (g' := fun z => F z + f z) (fun _ => Iff.rfl)
      fun z hz => by simp only [h4 z hz.1 hz.2]
    have p2 := choose_ok hb rs fun s hs => h s (List.mem_cons_of_mem _ hs)
    simp only [choose, val_bind, val_pure]
    exact (better_ok p1 p2).congr (fun z => by simp) fun _ _ => rfl

end V1

/-- **one weighted box.** -/
theorem jobStmt : JobStmt := by
  intro n u w q hu hw hq S J
  have tu := transferStmt u hu
  have tw := transferStmt w hw
  have hs := V1.mkJob_ok tu tw hq
  have hG := hq.1
  have hbest : ∀ x lo hi, q.box.x0 ≤ x → x ≤ q.box.x1 →
      Pick (fun z => T u x z + wt w q z) (max (max x lo) q.box.z0) (min hi q.box.z1) (J.best S x lo hi).val :=
    fun x lo hi _ _ => V1.best_ok tu tw (le_max_left x lo) hs
  have hbx := hG.2.2.2
  have hbz := hG.2.1
  refine ⟨rfl, hbest, fun x h0 h1 => ?_, fun x h0 h1 => ?_, fun x rs f lo hi h0 h1 h2 h3 h4 h5 h6 => ?_⟩
  · have := hbest x q.box.z0 q.box.z1 h0 h1
    rw [show max (max x q.box.z0) q.box.z0 = max x q.box.z0 by omega, Nat.min_self] at this
    simp only [Job.top, val_bind, val_pure]
    change Pick _ _ _ (some ((J.best S x q.box.z0 q.box.z1).val.getD (0, q.box.z1)))
    cases h : (J.best S x q.box.z0 q.box.z1).val with
    | none => rw [h] at this; have this : q.box.z1 < max x q.box.z0 := this; omega
    | some p => rw [h] at this; exact this
  · obtain ⟨⟨p1, -⟩, -, -, z, p2⟩ := hs.pick x (h1.trans hbx)
    exact ⟨p1, z, p2⟩
  · refine V1.pick_iff.2 ((V1.choose_ok (F := fun z => T u x z + wt w q z) (lo := lo) (hi := hi) (fun l h a b c => ?_) rs h5).congr
      (fun z => ⟨?_, fun hz => h6 z hz.1 hz.2⟩) fun _ _ => rfl)
    · have := hbest x l h h0 h1
      rwa [show max (max x l) q.box.z0 = l by omega, show min h q.box.z1 = h by omega] at this
    · rintro ⟨r, hr, a, b⟩
      obtain ⟨c, -, d, -⟩ := h5 r hr
      exact ⟨c.trans a, b.trans d⟩

end RangeLIS.Corridor.Alg
