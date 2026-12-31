import RangeLIS.Machine.SafeKerSw
import RangeLIS.Corridor.SizeLane

/-!
# Word-size conditions of a query (1): one weighted box

`f.Safe σ args` says that every number that the program of `f` makes on these arguments fits into a word, and that every function argument is called in its domain. Here for the
steps of `AlgDefsJob.lean` inside one weighted box: a question to a selector, the best end in a run, the selector tree over the runs of a request, and the best end in an interval.

* `Ample σ n c`: the only assumption about the word length `L`. `6 n + 8 ≤ 2 ^ (L - 1)` for the numbers (scores are at most `3 n`, their differences at most `6 n`), and
  `2 c ≤ 2 ^ (L - 1)` for the lengths of lists, where `c` is a bound for the cost of the whole query: a program that walks a list pays for every element.
* `SelGood n S`: `S` is the selector of two words with at most `n` letters together, all at most `n`. For a block that stands for a view this is so (`Frame.selGood`).
* The runs of all requests have ends and values at most `n` (`Words.run n n`, …). That this is so for the requests that occur is in `SafeAskSweep.lean`.

Nothing is asked of the starts and intervals: every lemma here holds for all of them, up to the size of the start in `best_safe`.
-/

set_option autoImplicit false

namespace RangeLIS.Machine

open Steps RangeLIS.Corridor RangeLIS.Corridor.Alg C.RangeLIS C.RangeLIS.Steps C.RangeLIS.Corridor C.RangeLIS.Corridor.Alg

/-- **The assumption about the word length**: `n` the size of the instance, `c` a bound for the cost of the query. -/
structure Ample (σ : Setting) (n c : ℕ) : Prop where
  num : 6 * n + 8 ≤ 2 ^ (σ.L - 1)
  len : 2 * c ≤ 2 ^ (σ.L - 1)

variable {σ : Setting} {n c m M V : ℕ} {S : Split}

/-- An integer that is at most `6 n + 8`. -/
theorem Ample.int (h : Ample σ n c) {z : ℤ} (hz : |z| ≤ 6 * n + 8) : σ.fits z := Setting.int (b := 6 * n + 8) (by push_cast; exact hz) h.num

theorem Ample.nat (h : Ample σ n c) {a : ℕ} (ha : a ≤ 6 * n + 8) : σ.fits a := Setting.nat (ha.trans h.num)

theorem Setting.down_nat {a b : ℕ} (h : σ.fits (b : ℤ)) (hab : a ≤ b) : σ.fits (a : ℤ) := σ.down _ _ (by simpa using hab) h

/-- A length, or two more. -/
theorem Ample.cnt (h : Ample σ n c) {a : ℕ} (ha : a ≤ 2 * c ∨ a ≤ c + 500) : σ.fits a := Setting.nat (by have := h.len; have := σ.big; omega)

theorem Ample.list {α : Type} (h : Ample σ n c) {l : List α} (hl : l.length ≤ c) : C.RangeLIS.Steps.lenL.Safe σ α l := lenL_safe σ (by have := h.len; omega)

/-- `⌊log₂ x⌋ + 2`, the fuel of most recursions. -/
theorem Ample.log2 (h : Ample σ n c) {x : ℕ} (hx : x ≤ c) : log2S.Safe σ x ∧ σ.fits ↑((log2S x).val + 2) := by
  refine ⟨log2S_safe (by have := h.len; omega), h.cnt (.inr ?_)⟩
  rw [(SqrtAlg.log2S_spec _).1]
  have : Nat.log 2 x ≤ x := Nat.log_le_self _ _
  omega

/-- A selector as the blocks have it. -/
def SelGood (n : ℕ) (S : Split) : Prop := SplitOK n S ∧ SelOK n n S

theorem frame_selGood {C : Type} {b : Block C} {v : Alg.View} (F : Frame n b v) (rev : Bool) : SelGood n (b.selD rev) := by
  refine ⟨?_, F.selOK rev⟩
  rw [F.sel rev]
  exact (splitBuild_ok _ _).mono (F.lengths rev).1

/-! ### Questions to a selector -/

theorem swVisit_safe {cs : Array ℕ} {A B : Ker} (hA : KerOK m A) (hB : KerOK m B) (hm : 2 * m + 2 ≤ 2 ^ (σ.L - 1)) (hM : 2 * M + 2 ≤ 2 ^ (σ.L - 1)) {i j p q : ℕ}
    {t : SwTree} {a b : ℕ} (ha : a ≤ M + 1) (hb : b ≤ M) : swVisit.Safe σ cs A B i j p q t a b := by
  refine ⟨fun _ A B _ _ _ _ _ a b => KerOK m A ∧ KerOK m B ∧ a ≤ M + 1 ∧ b ≤ M, ⟨hA, hB, ha, hb⟩, fun _ A B _ _ _ _ _ a b ⟨hA, hB, ha, hb⟩ => ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros
  · exact swScore_safe hA hB hm _ _ _
  · exact swArg_safe hM ha hb
  · exact swScore_safe hA hB hm _ _ _
  · exact ⟨hA, hB, ha, by omega⟩
  · exact Setting.nat (by omega)
  · exact ⟨hA, hB, by omega, hb⟩
  · exact Setting.nat (by omega)
  · exact Setting.nat (by omega)

/-- **Every question to a selector is safe.** -/
theorem splitBest_safe (h : SplitOK m S) (hm : 2 * m + 2 ≤ 2 ^ (σ.L - 1)) (x y lo hi : ℕ) : splitBest.Safe σ S x y lo hi := by
  have h1 := h.1
  have r : ∀ x, swRank.Safe σ S.cs x := fun x => bsearch_safe σ (by omega) (fun _ _ => trivial) le_rfl
  refine ⟨fun _ => r _, fun _ => r _, fun _ => r _, fun _ => r _, ?_⟩
  intros
  exact swVisit_safe h.2.1 h.2.2 hm hm (Nat.zero_le _) (by omega)

theorem SelGood.ask (h : SelGood n S) (hB : Ample σ n c) (x y lo hi : ℕ) : splitBest.Safe σ S x y lo hi := splitBest_safe h.1 (by have := hB.num; omega) x y lo hi

theorem runBest_safe (h : SelGood n S) (hB : Ample σ n c) (y i : ℕ) {r : Run} (hr : |r.val| ≤ (n : ℤ)) (lo hi : ℕ) : runBest.Safe σ S y i r lo hi := by
  refine ⟨h.ask hB _ _ _ _, ?_⟩
  rintro _ rfl
  have := runBest_score h.2 y i hr lo hi
  simp only [runBest, val_bind, val_pure] at this
  exact hB.int (this.trans (by push_cast; omega))

/-! ### The selector tree of a request -/

theorem selBeats_safe (h : SelGood n S) (hB : Ample σ n c) (y : ℕ) {a b : Sel} (ha : Words.sel n n a) (hb : Words.sel n n b) (i : ℕ) : selBeats.Safe σ S y a b i := by
  refine ⟨?_, ?_⟩
  · rintro _ rfl; exact runBest_safe h hB _ _ (pick_small ha i).2.2 _ _
  · rintro _ rfl; exact runBest_safe h hB _ _ (pick_small hb i).2.2 _ _

theorem mkSel_safe (h : SelGood n S) (hB : Ample σ n c) (y fuel : ℕ) {rs : List Run} (hl : rs.length ≤ c) (hr : ∀ r ∈ rs, Words.run n n r) : mkSel.Safe σ S y fuel rs := by
  refine ⟨fun S' _ _ rs => S' = S ∧ rs.length ≤ c ∧ ∀ r ∈ rs, Words.run n n r, ⟨rfl, hl, hr⟩, ?_⟩
  rintro S' y fuel rs ⟨rfl, hl, hr⟩
  have hu : ∀ k, (rs.take k).length ≤ c ∧ ∀ r ∈ rs.take k, Words.run n n r := fun k => ⟨by rw [List.length_take]; omega, fun r h => hr r (List.mem_of_mem_take h)⟩
  have hv : ∀ k, (rs.drop k).length ≤ c ∧ ∀ r ∈ rs.drop k, Words.run n n r := fun k => ⟨by rw [List.length_drop]; omega, fun r h => hr r (List.mem_of_mem_drop h)⟩
  have hs : ∀ f k, Words.sel n n (mkSel S' y f (rs.take k)).val := fun f k => mkSel_small _ _ _ (hu k).2
  have hs' : ∀ f k, Words.sel n n (mkSel S' y f (rs.drop k)).val := fun f k => mkSel_small _ _ _ (hv k).2
  have e : ∀ f k, (mkSel S' y f (rs.take k)).val.hi ≤ n := fun f k => (sel_ends (hs f k)).2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro f rfl r l rfl s l rfl; exact hB.list hl
  · rintro f rfl r l rfl s l rfl _ rfl _ rfl; exact ⟨rfl, hu _⟩
  · rintro f rfl r l rfl s l rfl _ rfl _ rfl; exact ⟨rfl, hv _⟩
  · rintro f rfl r l rfl s l rfl _ rfl _ rfl _ rfl; exact hB.nat ((Nat.succ_le_succ (e _ _)).trans (by omega))
  · rintro f rfl r l rfl s l rfl _ rfl _ rfl _ rfl _ rfl _ rfl
    exact searchS_safe (by have := e f ((lenL (r :: s :: l)).val / 2); have := hB.num; simp only [val_takeL]; omega) fun i _ _ => selBeats_safe h hB y (hs _ _) (hs' _ _) i

/-- **A request can be prepared.** Its number of runs is paid for. -/
theorem mkJob_safe (h : SelGood n S) (hB : Ample σ n c) {q : Req} (hq : Words.req n n q) (hc : (mkJob S q).cost ≤ c) : mkJob.Safe σ S q := by
  have hl : q.runs.length ≤ c := by simp only [mkJob, cost_bind, cost_tick, cost_lenL] at hc; omega
  refine ⟨hB.list hl, ?_, ?_, ?_⟩
  · rintro _ rfl; exact (hB.log2 hl).1
  · rintro _ rfl _ rfl; exact (hB.log2 hl).2
  · rintro _ rfl _ rfl; exact mkSel_safe h hB _ _ hl hq.2.2

/-! ### The best end -/

theorem selBest_safe (h : SelGood n S) (hB : Ample σ n c) (y i lo hi : ℕ) {T : Sel} (hT : Words.sel n n T) : Sel.best.Safe σ S y i lo hi T := by
  refine ⟨fun S' _ _ _ _ T => S' = S ∧ Words.sel n n T, ⟨rfl, hT⟩, ?_⟩
  rintro S' y i lo hi T ⟨rfl, hT⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro r rfl _; exact runBest_safe h hB _ _ hT.2.2 _ _
  · rintro cut a0 b1 a b rfl _ _ _ rfl; exact runBest_safe h hB _ _ (pick_small hT i).2.2 _ _
  · rintro cut a0 b1 a b rfl _ _; exact ⟨rfl, hT.2.2.2.1⟩
  · rintro cut a0 b1 a b rfl _ _; exact ⟨rfl, hT.2.2.2.2⟩

theorem best_safe (h : SelGood n S) (hB : Ample σ n c) {J : Job} (hJ : Words.weighted n n J) (i lo hi : ℕ) : Job.best.Safe σ S J i lo hi := selBest_safe h hB _ _ _ _ hJ.2

theorem top_safe (h : SelGood n S) (hB : Ample σ n c) {J : Job} (hJ : Words.weighted n n J) (i : ℕ) : Job.top.Safe σ S J i := best_safe h hB hJ _ _ _

/-- A second list of runs, with values at most `n`. -/
theorem choose_safe (h : SelGood n S) (hB : Ample σ n c) {a : Ask} (hJ : Words.weighted n n a.job) (hx : a.x ≤ n) {rs : List Run} (hr : ∀ r ∈ rs, Words.run n n r) :
    choose.Safe σ S a rs := by
  refine ⟨fun S' a' rs => S' = S ∧ a' = a ∧ ∀ r ∈ rs, Words.run n n r, ⟨rfl, rfl, hr⟩, ?_⟩
  rintro S' a' rs ⟨rfl, rfl, hr⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro r rs rfl; exact best_safe h hB hJ _ _ _
  · rintro r rs rfl; exact ⟨rfl, rfl, fun s hs => hr s (List.mem_cons_of_mem _ hs)⟩
  · rintro r rs rfl _ rfl p hp
    have h1 := hr r List.mem_cons_self
    have h2 := (best_small h.2 hJ hx h1.1 p hp).1
    exact hB.int ((abs_add_le _ _).trans ((add_le_add h2 h1.2.2).trans (by push_cast; omega)))

/-- The end of a lane. -/
theorem laneEnd_safe (h : SelGood n S) (hB : Ample σ n c) {L : Lane} (hJ : Words.weighted n n L.ask.job) (hx : L.ask.x ≤ n) (hr : ∀ r ∈ L.runs, Words.run n n r) :
    laneEnd.Safe σ n S L := by
  refine ⟨mapL_safe σ fun _ _ => trivial, ?_⟩
  rintro _ rfl
  refine choose_safe h hB hJ hx fun r hr' => ?_
  obtain ⟨r, h', rfl⟩ := List.mem_map.1 (show r ∈ L.runs.map (Run.flip n) from hr')
  exact ⟨Nat.sub_le _ _, Nat.sub_le _ _, (hr r h').2.2⟩

end RangeLIS.Machine
