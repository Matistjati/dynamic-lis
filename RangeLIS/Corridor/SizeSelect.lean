module

public import RangeLIS.Corridor.SizeResult

/-!
# The size of the numbers in weighted boxes, their selectors and runs

What `SizeResult.lean` says about the procedures of a height, for the steps inside one weighted box (`AlgDefsJob.lean`) and for lists of runs. Here **nothing is assumed about the arguments** but their size: no order, no
`ReqOK`. The selector `S` is that of two words with at most `m` heights together, all at most `B`; for a block that stands for a view this is so with `m = B = n` (`Frame.selOK`).

`splitBest_small`: a score in `0, …, m`, a place at most `B`. `mkJob_small`: the tree over the runs of a request. `best_small`, `top_small`: scores at most `m + V` for weights at most `V`. `choose_small`: with a second list of runs
with values at most `V'`: `m + V + V'`. `convert_small`: runs with values at most `2 m + V`. `plusRuns_small`, `joinRuns_small`, `monoRuns_small`.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.Corridor

open Steps

variable {B m : ℕ}

/-! ### Kernels and selectors, for all arguments -/

theorem kerAt_between (w : Word) (x z : ℕ) : 0 ≤ (kerAt (kerBuild w).val x z).val ∧ (kerAt (kerBuild w).val x z).val ≤ w.length := by
  rw [kerAt_val]; exact Alg.T_between w x z

/-- The selector of two words with at most `m` heights together, all at most `B`. -/
def SelOK (B m : ℕ) (S : Split) : Prop := ∃ u w : Word, S = (splitBuild u w).val ∧ u.length + w.length ≤ m ∧ Words.word B u ∧ Words.word B w

variable {S : Split}

/-- What holds for a score with a place, if there is one. -/
def Some' (P : ℤ × ℕ → Prop) (o : Option (ℤ × ℕ)) : Prop := ∀ p, o = some p → P p

theorem some_small {P : ℤ × ℕ → Prop} {p : ℤ × ℕ} (h : P p) : Some' P (some p) := fun _ hq => Option.some.inj hq ▸ h

theorem none_small {P : ℤ × ℕ → Prop} : Some' P none := fun _ hq => absurd hq (Option.some_ne_none _).symm

theorem swBetter_small {P : ℤ × ℕ → Prop} : ∀ {r r' : Option (ℤ × ℕ)}, Some' P r → Some' P r' → Some' P (swBetter r r')
  | none, _, _, h => h
  | some _, none, h, _ => h
  | some x, some y, h, h' => by change Some' P (if x.1 < y.1 then some y else some x); split_ifs <;> assumption

theorem SelOK.score (h : SelOK B m S) (i k j : ℕ) : 0 ≤ (swScore S.cs S.left S.right i k j).val ∧ (swScore S.cs S.left S.right i k j).val ≤ m := by
  obtain ⟨u, w, rfl, h1, -, -⟩ := h
  have a := kerAt_between u ((splitBuild u w).val.cs.getD i 0) ((splitBuild u w).val.cs.getD k 0)
  have b := kerAt_between w ((splitBuild u w).val.cs.getD k 0) ((splitBuild u w).val.cs.getD j 0)
  have h2 : (u.length : ℤ) + w.length ≤ m := by exact_mod_cast h1
  simp only [swScore, val_bind, val_pure]
  change 0 ≤ (kerAt (kerBuild u).val _ _).val + (kerAt (kerBuild w).val _ _).val ∧ (kerAt (kerBuild u).val _ _).val + (kerAt (kerBuild w).val _ _).val ≤ m
  constructor <;> omega

/-- A score between `0` and `m`. -/
def Score (m : ℕ) (p : ℤ × ℕ) : Prop := 0 ≤ p.1 ∧ p.1 ≤ m

theorem SelOK.score' (h : SelOK B m S) (i k j a : ℕ) : Some' (Score m) (some ((swScore S.cs S.left S.right i k j).val, a)) := some_small (h.score i k j)

theorem swVisit_small (h : SelOK B m S) (i j p q : ℕ) : ∀ (t : SwTree) (a b : ℕ), Some' (Score m) (swVisit S.cs S.left S.right i j p q t a b).val
  | .leaf, a, b => by
    simp only [swVisit, val_bind, val_ite, val_pure]
    split_ifs
    · exact h.score' i a j a
    · exact none_small
  | .node cut l r, a, b => by
    simp only [swVisit, val_bind, val_ite, val_pure]
    split_ifs
    · exact none_small
    · exact h.score' i _ j _
    · exact swBetter_small (swVisit_small h i j p q l _ _) (swVisit_small h i j p q r _ _)

theorem SelOK.cs (h : SelOK B m S) : ∀ c ∈ S.cs, c ≤ B := by
  obtain ⟨u, w, rfl, -, h2, h3⟩ := h
  have hp := msort_perm (fun x y : ℕ => decide (x ≤ y)) (u ++ w).length (u ++ w)
  intro c hc
  have hc' : c ∈ (0 :: (msort (fun x y : ℕ => decide (x ≤ y)) (u ++ w).length (u ++ w)).1).toArray := hc
  rcases List.mem_cons.1 (List.mem_toArray.1 hc') with rfl | hc
  · exact Nat.zero_le _
  · rcases List.mem_append.1 (hp.mem_iff.1 hc) with hc | hc
    · exact h2 c hc
    · exact h3 c hc

/-- **A question to a selector**, for all arguments: a score in `0, …, m`, and a place that is not above the start, the interval and the heights. -/
theorem splitBest_small (h : SelOK B m S) (x y lo hi : ℕ) : Score m (splitBest S x y lo hi).val ∧ (x ≤ B → lo ≤ B → (splitBest S x y lo hi).val.2 ≤ B) := by
  have hm : (0 : ℤ) ≤ m := Int.natCast_nonneg m
  have hc : ∀ k, S.cs.getD k 0 ≤ B := fun k => by
    rw [Array.getD_eq_getD_getElem?]
    rcases Nat.lt_or_ge k S.cs.size with hk | hk
    · rw [Array.getElem?_eq_getElem hk]; exact h.cs _ (Array.getElem_mem hk)
    · rw [Array.getElem?_eq_none hk]; exact Nat.zero_le _
  have V := swVisit_small h (swRank S.cs x).val (swRank S.cs y).val (swRank S.cs (max lo x)).val (swRank S.cs (min hi y)).val (S.trees.getD (swRank S.cs y).val .leaf) 0 (S.cs.size - 1)
  simp only [splitBest, val_bind, val_ite, val_pure]
  split_ifs
  · exact ⟨⟨le_rfl, hm⟩, fun hx hl => max_le hl hx⟩
  · generalize (swVisit S.cs S.left S.right _ _ _ _ _ _ _).val = r at V ⊢
    rcases r with _ | ⟨s, k⟩
    · exact ⟨⟨le_rfl, hm⟩, fun hx hl => max_le hl hx⟩
    · exact ⟨V (s, k) rfl, fun hx hl => max_le (max_le hl hx) (hc k)⟩

namespace Alg

/-- For a block that stands for a view. -/
theorem Frame.selOK {n : ℕ} {C : Type} {b : Block C} {v : View} (F : Frame n b v) (rev : Bool) : SelOK n n (b.selD rev) := by
  have g : OnGrid n (v.pre ++ v.old ++ v.post) := F.grid
  have g1 : OnGrid n v.old := V0.onGrid_sublist g ((List.sublist_append_right v.pre _).trans (List.sublist_append_left _ v.post))
  have g2 : OnGrid n v.pre := V0.onGrid_sublist g ((List.sublist_append_left v.pre _).trans (List.sublist_append_left _ v.post))
  have g3 : OnGrid n v.post := V0.onGrid_sublist g (List.sublist_append_right _ v.post)
  refine ⟨_, _, F.sel rev, (F.lengths rev).1, fun h hh => ((V0.onGrid_dirW g1 rev).2 h hh).2, fun h hh => ?_⟩
  cases rev
  · exact (g3.2 h hh).2
  · exact ((V0.onGrid_flip g2).2 h hh).2

variable {V V' : ℕ}

/-! ### One weighted box -/

/-- For all starts and intervals. -/
theorem runBest_score (hS : SelOK B m S) (y i : ℕ) {r : Run} (hr : |r.val| ≤ (V : ℤ)) (lo hi : ℕ) : |(runBest S y i r lo hi).val.1| ≤ ((m + V : ℕ) : ℤ) := by
  obtain ⟨⟨h1, h2⟩, -⟩ := splitBest_small hS i y (max lo r.lo) (min hi r.hi)
  have h4 := abs_le.1 hr
  simp only [runBest, val_bind, val_pure]
  rw [abs_le]; push_cast; constructor <;> omega

theorem runBest_small (hS : SelOK B m S) {y i : ℕ} {r : Run} (hr : Words.run B V r) (hi : i ≤ B) {lo hi' : ℕ} (hl : lo ≤ B) : Words.pick B (m + V) (runBest S y i r lo hi').val :=
  ⟨runBest_score hS y i hr.2.2 lo hi', (splitBest_small hS i y (max lo r.lo) (min hi' r.hi)).2 hi (max_le hl hr.1)⟩

theorem pick_small : ∀ {T : Sel}, Words.sel B V T → ∀ i, Words.run B V (T.pick i).val
  | .one _, h, _ => h
  | .two cut lo hi a b, h, i => by
    simp only [Sel.pick, val_bind, val_ite]
    split_ifs
    · exact pick_small h.2.2.2.1 i
    · exact pick_small h.2.2.2.2 i

theorem sel_ends : ∀ {T : Sel}, Words.sel B V T → T.lo ≤ B ∧ T.hi ≤ B
  | .one _, h => ⟨h.1, h.2.1⟩
  | .two _ _ _ _ _, h => ⟨h.2.1, h.2.2.1⟩

theorem mkSel_small (y : ℕ) : ∀ (fuel : ℕ) (rs : List Run), (∀ r ∈ rs, Words.run B V r) → Words.sel B V (mkSel S y fuel rs).val
  | 0, _, _ => ⟨Nat.zero_le _, Nat.zero_le _, by simp⟩
  | _ + 1, [], _ => ⟨Nat.zero_le _, Nat.zero_le _, by simp⟩
  | _ + 1, [r], h => h r List.mem_cons_self
  | fuel + 1, r :: s :: l, h => by
    have h1 := mkSel_small y fuel ((r :: s :: l).take ((r :: s :: l).length / 2)) fun x hx => h x (List.mem_of_mem_take hx)
    have h2 := mkSel_small y fuel ((r :: s :: l).drop ((r :: s :: l).length / 2)) fun x hx => h x (List.mem_of_mem_drop hx)
    simp only [mkSel, val_bind, val_pure]
    exact ⟨(searchS_le _ _ _).trans (Nat.succ_le_succ (sel_ends h1).2), (sel_ends h1).1, (sel_ends h2).2, h1, h2⟩

/-- **A request with its selector.** -/
theorem mkJob_small {q : Req} (h : Words.req B V q) : Words.weighted B V (mkJob S q).val := by
  simp only [mkJob, val_bind, val_pure]; exact ⟨h, mkSel_small _ _ _ h.2.2⟩

theorem better_small {P : ℤ × ℕ → Prop} : ∀ {r r' : Option (ℤ × ℕ)}, Some' P r → Some' P r' → Some' P (better r r')
  | none, _, _, h => h
  | some _, none, h, _ => h
  | some x, some y, h, h' => by change Some' P (if x.1 < y.1 ∨ (x.1 = y.1 ∧ y.2 < x.2) then some y else some x); split_ifs <;> assumption

theorem selBest_small (hS : SelOK B m S) (y : ℕ) {i lo hi : ℕ} (hi' : i ≤ B) (hl : lo ≤ B) : ∀ {T : Sel}, Words.sel B V T → Some' (Words.pick B (m + V)) (T.best S y i lo hi).val
  | .one r, h => by
    simp only [Sel.best, val_bind, val_ite, val_pure]
    split_ifs
    · exact some_small (runBest_small hS h hi' hl)
    · exact none_small
  | .two cut a0 b1 a b, h => by
    simp only [Sel.best, val_bind, val_ite, val_pure]
    split_ifs
    · exact none_small
    · exact some_small (runBest_small hS (pick_small h i) hi' hl)
    · exact better_small (selBest_small hS y hi' hl h.2.2.2.1) (selBest_small hS y hi' hl h.2.2.2.2)

theorem best_small (hS : SelOK B m S) {J : Job} (hJ : Words.weighted B V J) {i lo hi : ℕ} (hi' : i ≤ B) (hl : lo ≤ B) : Some' (Words.pick B (m + V)) (J.best S i lo hi).val :=
  selBest_small hS _ hi' (max_le hi' hl) hJ.2

theorem top_small (hS : SelOK B m S) {J : Job} (hJ : Words.weighted B V J) {i : ℕ} (hi' : i ≤ B) : Words.pick B (m + V) (J.top S i).val := by
  have h := best_small hS hJ hi' hJ.1.1.2.2.1 (hi := J.box.z1)
  simp only [Job.top, val_bind, val_pure]
  generalize (J.best S i J.box.z0 J.box.z1).val = r at h ⊢
  rcases r with _ | p
  · exact ⟨by rw [abs_zero]; exact Int.natCast_nonneg _, hJ.1.1.2.2.2⟩
  · exact h p rfl

/-- The best end over a second list of runs, whose values are added. -/
theorem choose_small (hS : SelOK B m S) {a : Ask} (hJ : Words.weighted B V a.job) (hx : a.x ≤ B) : ∀ {rs : List Run}, (∀ r ∈ rs, Words.run B V' r) → Some' (Words.pick B (m + V + V')) (choose S a rs).val
  | [], _ => fun p hp => by simp [choose] at hp
  | r :: rs, h => by
    have h1 := h r List.mem_cons_self
    have h2 := best_small hS hJ hx h1.1 (hi := r.hi)
    simp only [choose, val_bind, val_pure]
    refine better_small ?_ (choose_small hS hJ hx fun s hs => h s (List.mem_cons_of_mem _ hs))
    intro p hp
    obtain ⟨p', e, rfl⟩ := Option.map_eq_some_iff.1 hp
    obtain ⟨h3, h4⟩ := h2 p' e
    have h5 := abs_le.1 h3
    have h6 := abs_le.1 h1.2.2
    refine ⟨?_, h4⟩
    rw [abs_le]; push_cast at h5 ⊢; constructor <;> omega

/-! ### Lists of runs -/

/-- The runs of a function with values at most `V`. -/
theorem monoRuns_small {f : ℕ → Steps ℤ} (hf : ∀ x, |(f x).val| ≤ V) : ∀ (fuel lo hi : ℕ), hi ≤ B + 1 → ∀ r ∈ (monoRuns f fuel lo hi).val, Words.run B V r
  | 0, _, _, _, _, h => absurd h List.not_mem_nil
  | fuel + 1, lo, hi, hB, r, h => by
    simp only [monoRuns, val_bind, val_ite, val_pure] at h
    split_ifs at h with h1
    · exact absurd h List.not_mem_nil
    · have h2 := searchS_le (fun t => do let u ← f t; return decide (u ≠ (f lo).val)) (lo + 1) hi
      rcases List.mem_cons.1 h with rfl | h
      · exact ⟨by change lo ≤ B; omega, by change _ - 1 ≤ B; omega, hf lo⟩
      · exact monoRuns_small hf fuel _ hi hB r h

theorem joinRuns_small : ∀ {rs : List Run}, (∀ r ∈ rs, Words.run B V r) → ∀ r ∈ (joinRuns rs).val, Words.run B V r
  | [], _ => fun r h => absurd h List.not_mem_nil
  | r :: l, h => by
    have ih := joinRuns_small fun s hs => h s (List.mem_cons_of_mem r hs)
    have hr := h r List.mem_cons_self
    simp only [joinRuns, val_bind, val_pure]
    generalize (joinRuns l).val = k at ih ⊢
    rcases k with _ | ⟨s, k⟩
    · exact fun x hx => by rw [List.mem_singleton.1 hx]; exact hr
    · dsimp only
      split_ifs
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨hr.1, (ih s List.mem_cons_self).2.1, hr.2.2⟩
        · exact ih x (List.mem_cons_of_mem _ hx)
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact hr
        · exact ih x hx

theorem plusRuns_small : ∀ (k : ℕ) (l l' : List Run), l.length + l'.length ≤ k → (∀ r ∈ l, Words.run B V r) → (∀ r ∈ l', Words.run B V' r) → ∀ r ∈ (plusRuns l l').val, Words.run B (V + V') r := by
  intro k
  induction k with
  | zero =>
    intro l l' hk _ _
    rw [List.eq_nil_of_length_eq_zero (by omega : l.length = 0), plusRuns.eq_def]
    exact fun r h => absurd h List.not_mem_nil
  | succ k ih =>
    intro l l' hk h h'
    rcases l with _ | ⟨a, as⟩
    · rw [plusRuns.eq_def]; exact fun r h => absurd h List.not_mem_nil
    rcases l' with _ | ⟨b, bs⟩
    · rw [plusRuns.eq_def]; exact fun r h => absurd h List.not_mem_nil
    simp only [List.length_cons] at hk
    have ha := h a List.mem_cons_self
    have hb := h' b List.mem_cons_self
    have tl : ∀ r ∈ as, Words.run B V r := fun r hr => h r (List.mem_cons_of_mem _ hr)
    have tl' : ∀ r ∈ bs, Words.run B V' r := fun r hr => h' r (List.mem_cons_of_mem _ hr)
    rw [plusRuns.eq_def]
    simp only [val_bind, val_ite, val_pure]
    have hd : Words.run B (V + V') ⟨max a.lo b.lo, min a.hi b.hi, a.val + b.val⟩ := by
      refine ⟨max_le ha.1 hb.1, (min_le_left _ _).trans ha.2.1, ?_⟩
      push_cast; exact (abs_add_le _ _).trans (add_le_add ha.2.2 hb.2.2)
    intro r hr
    split_ifs at hr <;> rcases List.mem_cons.1 hr with rfl | hr
    · exact hd
    · exact ih as (b :: bs) (by simp only [List.length_cons]; omega) tl h' r hr
    · exact hd
    · exact ih (a :: as) bs (by simp only [List.length_cons]; omega) h tl' r hr
    · exact hd
    · exact ih as bs (by omega) tl tl' r hr

/-! ### The change of weights -/

theorem convVal_small (hS : SelOK B m S) (y : ℕ) {h : Run} (hh : |h.val| ≤ (V : ℤ)) (i : ℕ) : |(convVal S y h i).val| ≤ ((2 * m + V : ℕ) : ℤ) := by
  have h1 := runBest_score hS y i hh h.lo h.hi
  obtain ⟨⟨h2, h3⟩, -⟩ := splitBest_small hS i y i y
  rw [abs_le] at h1
  simp only [convVal, val_bind, val_pure]
  rw [abs_le]; push_cast at h1 ⊢; constructor <;> omega

theorem convGo_small (hS : SelOK B m S) {J : Job} (hx : J.box.x1 ≤ B) : ∀ (hs : List Run) (l : ℕ), (∀ h ∈ hs, Words.run B V h) → ∀ r ∈ (convGo S J hs l).val, Words.run B (2 * m + V) r
  | [], _, _ => fun r h => absurd h List.not_mem_nil
  | h :: hs, l, hh => fun r hr => by
    have hv := convVal_small hS J.y (hh h List.mem_cons_self).2.2
    have he := searchS_le (fun i => do let r ← J.sel.pick i; return decide (h.lo < r.lo)) l (J.box.x1 + 1)
    simp only [convGo, val_bind, val_appendL] at hr
    have hm := searchS_le (fun i => do let f ← splitBest S i J.y i J.y; return decide (h.lo ≤ f.2)) l (TreeAlg.searchS (fun i => do let r ← J.sel.pick i; return decide (h.lo < r.lo)) l (J.box.x1 + 1)).val
    rcases List.mem_append.1 hr with hr | hr
    · exact monoRuns_small hv _ _ _ (by omega) r hr
    · rcases List.mem_append.1 hr with hr | hr
      · exact monoRuns_small hv _ _ _ (by omega) r hr
      · exact convGo_small hS hx hs _ (fun x h => hh x (List.mem_cons_of_mem _ h)) r hr

/-- **The change of weights of a request.** -/
theorem convert_small (hS : SelOK B m S) {J : Job} (hJ : Words.weighted B V J) : ∀ r ∈ (J.convert S).val, Words.run B (2 * m + V) r := convGo_small hS hJ.1.1.2.1 _ _ hJ.1.2.2

/-- What `profiles` returns for one request: the change `rs` of the best score, plus the change of weights. -/
theorem fullRuns_small (hS : SelOK B m S) {J : Job} (hJ : Words.weighted B V J) {rs : List Run} (hr : ∀ r ∈ rs, Words.run B V' r) : ∀ r ∈ (fullRuns S (J, rs)).val, Words.run B (V' + (2 * m + V)) r := by
  simp only [fullRuns, val_bind]
  exact joinRuns_small (plusRuns_small _ _ _ le_rfl hr (convert_small hS hJ))

end Alg

end RangeLIS.Corridor
