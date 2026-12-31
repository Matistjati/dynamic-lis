module

public import RangeLIS.Corridor.SizeSelect
public import RangeLIS.Corridor.SizeMain

/-!
# The numbers inside a query do not grow with the depth

`SizeResult.lean` bounds what a procedure returns by the values `V` of the runs in its request. Here: the requests that a block sends to its children have values at most `n`, **whatever `V` is** (`ReqAt.small`), since
such a value is the difference of two scores of parts of the word of the block. So `V ≤ n` in all requests of a query, at all heights, and

* `points`, `paths`, `old`: scores at most `3 n`; `profiles`: values at most `3 n` (`points_small`, … with `V = n`);
* `laneEnd_small`: the path that begins at the last boundary has a score at most `2 n + V ≤ 3 n`;
* `query_small`: a query of the program returns a number at most `n`.

`LaneAt` and `ReqAt` hold for all lanes and requests of a sweep: `V4.sweepGo_ok`. **What this does not say.** There is no statement of the form "every number that occurs in the course of a query": that the
procedures get their requests from each other only in this way is by reading `AlgDefsPaths.lean` and `AlgDefsAnswer.lean`.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.Corridor

open Steps

namespace Alg

variable {n t V : ℕ} {C : Type} {b : Block C} {v : View} {rev : Bool} {m : Mid}

/-- The words of the first children are at most as long as the word of the block. -/
theorem take_length (l : List (Word × Word)) (f : Word × Word → Word) (t : ℕ) : ((l.take t).flatMap f).length ≤ (l.flatMap f).length := by
  conv_rhs => rw [← List.take_append_drop t l, List.flatMap_append, List.length_append]
  exact Nat.le_add_right _ _

/-- The difference of the present and the snapshot score of the first children. -/
theorem dif_small (F : Frame n b v) (y : ℕ) : |V4.dif n v rev m t y| ≤ (n : ℤ) := by
  obtain ⟨L, L'⟩ := F.lengths rev
  have h1 := T_between (((v.dirKids n rev).take t).flatMap Prod.snd) m.ask.x (n - y)
  have h2 := T_between (((v.dirKids n rev).take t).flatMap Prod.fst) m.ask.x (n - y)
  have l1 := take_length (v.dirKids n rev) Prod.snd t
  have l2 := take_length (v.dirKids n rev) Prod.fst t
  rw [V0.dirKids_snd] at l1
  rw [V0.dirKids_fst] at l2
  change |T (((v.dirKids n rev).take t).flatMap Prod.snd) _ _ - T (((v.dirKids n rev).take t).flatMap Prod.fst) _ _| ≤ (n : ℤ)
  rw [abs_le]; constructor <;> omega

/-- Runs that show a small function are small. -/
theorem shows_small {rs : List Run} {f : ℕ → ℤ} {lo hi : ℕ} (h : Shows rs f lo hi) (hf : ∀ x, |f x| ≤ (V : ℤ)) (hn : hi ≤ n) : ∀ r ∈ rs, Words.run n V r := fun r hr => by
  obtain ⟨c1, c2, c3⟩ := V9.covers_mem h.1 r hr
  have e := V9.runAt_mem h.1 r hr r.lo le_rfl c2
  rw [h.2 r.lo c1 (c2.trans c3)] at e
  exact ⟨by omega, by omega, e ▸ hf r.lo⟩

theorem LaneAt.small (F : Frame n b v) {L : Lane} (h : V4.LaneAt n v rev t m L) : ∀ r ∈ L.runs, Words.run n n r := shows_small h.runs (dif_small F) (Nat.sub_le _ _)

/-- **A request to a child**, whatever the weights of the request to the block are. -/
theorem ReqAt.small (F : Frame n b v) {q : Req} (h : V4.ReqAt n v rev t m q) : Words.req n n q := by
  have h1 := shows_small h.runs (dif_small F) (Nat.sub_le _ _)
  rcases q with ⟨q, y, rs⟩
  obtain rfl : q = _ := h.box
  obtain rfl : y = _ := h.y
  exact ⟨⟨Nat.sub_le _ _, Nat.sub_le _ _, Nat.sub_le _ _, Nat.sub_le _ _⟩, Nat.sub_le _ _, h1⟩

theorem req_light {q : Req} (h : Words.req n V q) : Light V q.runs := fun r hr => (h.2.2 r hr).2.2

/-- **The last boundary of a lane**, for a block that stands for a view and a weighted box with values at most `V`. -/
theorem laneEnd_small (F : Frame n b v) {L : Lane} (hr : ∀ r ∈ L.runs, Words.run n n r) (hJ : Words.weighted n V L.ask.job) (hx : L.ask.x ≤ n) :
    Words.path n (2 * n + V) (laneEnd n (b.selD rev) L).val := by
  have h1 : ∀ r ∈ L.runs.map (Run.flip n), Words.run n n r := fun r h => by
    obtain ⟨r, h', rfl⟩ := List.mem_map.1 h
    exact ⟨Nat.sub_le _ _, Nat.sub_le _ _, (hr r h').2.2⟩
  have h2 := choose_small (F.selOK rev) hJ hx h1
  simp only [laneEnd, val_bind, val_mapL, val_pure]
  generalize (choose (b.selD rev) L.ask (L.runs.map (Run.flip n))).val = r at h2 ⊢
  rcases r with _ | p
  · exact ⟨(abs_zero (α := ℤ)).le.trans (Int.natCast_nonneg _), fun t ht => by rw [List.mem_singleton.1 ht]; exact hJ.1.1.2.2.2⟩
  · obtain ⟨h3, h4⟩ := h2 p rfl
    refine ⟨?_, fun t ht => by rw [List.mem_singleton.1 ht]; exact h4⟩
    rw [show 2 * n + V = n + V + n by omega]; exact h3

/-! ### All heights, with the same bounds -/

variable {j : ℕ} {w : Blk j}

theorem profiles_small' (h : Is n j w v) (rev : Bool) {qs : List Req} (hq : ∀ q ∈ qs, ReqOK n q) (ho : (qs.map Req.box).Pairwise Box.Before) (hV : ∀ q ∈ qs, Words.req n n q) :
    ∀ rs ∈ ((ops n j).profiles w rev qs).val, ∀ r ∈ rs, Words.run n (3 * n) r := by
  rw [show 3 * n = 2 * n + n by omega]; exact profiles_small h rev hq ho fun q hq => req_light (hV q hq)

end Alg

/-- **The answer of a query of the program.** -/
theorem Worst.query_small (a₀ : Arr) {E : ℕ} (hE : 1 ≤ E) {per : ℕ → Steps ℕ} (hp : (per a₀.length).val = E) (ops : List (ℕ × Option ℤ)) (l r : ℕ) :
    (Worst.query corridor (Worst.run corridor per (Worst.phiS 149) a₀ ops) l r).val ≤ a₀.length := by
  have I := Worst.run_inv corridor_good a₀ hE hp (Worst.phiS_val 149 _) ops
  rw [(Worst.query_good corridor_good I l r).1]
  exact (Alg.rangeLis_le _ _ _).trans (by rw [length_opsApply])

end RangeLIS.Corridor
