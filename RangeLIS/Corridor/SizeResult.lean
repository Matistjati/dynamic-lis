module

public import RangeLIS.Corridor.SizePut
public import RangeLIS.Corridor.Val

/-!
# The size of the numbers that the procedures of a query return

From the correctness theorems. `b` is a block of any height that stands for some view (`Is n j b v`; the root of a query does, `editedStmt`, and so do all blocks below it). If the runs in the requests have
values at most `V` in absolute value:

* `join_small`: a score at most `n`, a place at most `n`;
* `screen_small`: every certified difference is at most `n`;
* `points_small`: scores at most `2 n + V`, ends at most `n`;
* `profiles_small`: runs with ends at most `n` and values at most `2 n + V`;
* `paths_small`, `old_small`: the same for paths and snapshot paths, for every level that keeps its contract (`LvlGood`), so for all heights;
* `ask_small`: the answer of a query is at most `n`.

They are for the arguments of the contracts in `AlgSpec.lean` (`ReqOK`, ordered boxes). `edited_build_small` (`SizePut.lean`) bounds what the blocks store.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.Corridor.Alg

open Steps

variable {n : ℕ}

/-! ### Transfers -/

theorem grid_length {w : Word} (h : OnGrid n w) : w.length ≤ n := by
  have := Finset.card_le_card (s := w.toFinset) (t := Finset.Icc 1 n) fun x hx => Finset.mem_Icc.2 (h.2 x (List.mem_toFinset.1 hx))
  rwa [List.toFinset_card_of_nodup h.1, Nat.card_Icc, Nat.add_sub_cancel] at this

/-- A score is at most the number of heights. -/
theorem T_between (w : Word) (x z : ℕ) : 0 ≤ T w x z ∧ T w x z ≤ w.length := by
  rw [T_unfold]
  refine ⟨Int.natCast_nonneg _, ?_⟩
  exact_mod_cast (lis_le_length _).trans (by rw [List.length_map]; exact List.length_filter_le _ _)

variable {C B : Type} {b : Block C} {v : View}

/-- The snapshot word and the snapshot word that follows have together at most `n` heights; the present word has at most `n`. -/
theorem Frame.lengths (F : Frame n b v) (rev : Bool) : (dirW n rev v.old).length + (v.next n rev).length ≤ n ∧ (dirW n rev v.new).length ≤ n := by
  have h1 := grid_length F.grid
  have h2 := grid_length F.gridNew
  rw [List.length_append, List.length_append] at h1
  rw [V0.length_dirW, V0.length_dirW]
  refine ⟨?_, h2⟩
  cases rev
  · change _ + v.post.length ≤ n; omega
  · change _ + (flip n v.pre).length ≤ n; rw [V0.length_flip]; omega

/-! ### Weights -/

/-- All runs have values at most `V`. -/
def Light (V : ℕ) (rs : List Run) : Prop := ∀ r ∈ rs, |r.val| ≤ V

theorem Light.at {V : ℕ} : ∀ {rs : List Run}, Light V rs → ∀ z, |runAt rs z| ≤ V
  | [], _, z => by simp [runAt]
  | r :: l, h, z => by
    unfold runAt
    split_ifs
    · exact h r List.mem_cons_self
    · exact Light.at (rs := l) (fun s hs => h s (List.mem_cons_of_mem _ hs)) z

/-- A best value lies between the bounds of the function. -/
theorem opt_between {f : ℕ → ℤ} {lo hi : ℕ} {p q : ℤ} (h : lo ≤ hi) (hf : ∀ z, p ≤ f z ∧ f z ≤ q) : p ≤ opt f lo hi ∧ opt f lo hi ≤ q := by
  have hne : (Finset.Icc lo hi).Nonempty := Finset.nonempty_Icc.2 h
  rw [opt, dite_eq_left hne]
  obtain ⟨z, -, e⟩ := Finset.exists_mem_eq_sup' hne f
  rw [e]; exact hf z

variable {V : ℕ} {q : Req}

/-- A score with a weight. `u`: the word of the block, `w`: the word that follows. -/
theorem weighted_between {u w : Word} {m : ℕ} (hl : u.length + w.length ≤ m) (hV : Light V q.runs) (x z : ℕ) : -(V : ℤ) ≤ T u x z + wt w q z ∧ T u x z + wt w q z ≤ m + V := by
  have h1 := T_between u x z
  have h2 := T_between w z q.y
  have h3 := abs_le.1 (hV.at z)
  have h4 : (u.length : ℤ) + w.length ≤ m := by exact_mod_cast hl
  unfold wt
  constructor <;> omega

theorem gain_between {u w : Word} {m : ℕ} (hl : u.length + w.length ≤ m) (hV : Light V q.runs) {x : ℕ} (hq : q.box.Good) (hx : x ≤ q.box.x1) :
    -(V : ℤ) ≤ gain (T u) (wt w q) q.box x ∧ gain (T u) (wt w q) q.box x ≤ m + V :=
  opt_between (max_le (hx.trans hq.2.2.2) hq.2.1) (weighted_between hl hV x)

/-! ### The procedures of all heights -/

variable {j : ℕ} {b : Blk j}

theorem is_frame : ∀ {j : ℕ} {b : Blk j} {v : View}, Is n j b v → Frame n b v
  | 0, _, _, h => h.1
  | _ + 1, _, _, h => h.1

theorem join_small (h : Is n j b v) (rev : Bool) {x y lo hi : ℕ} (hy : y ≤ n) (hlo : max lo x ≤ min hi y) : Words.pick n n ((ops n j).join b rev x y lo hi).val := by
  have P := (opsStmt n j).join b v h rev x y lo hi hlo
  have L := ((is_frame h).lengths rev).1
  obtain ⟨⟨⟨-, h1⟩, -⟩, h2⟩ := P
  have t1 := T_between (dirW n rev v.old) x ((ops n j).join b rev x y lo hi).val.2
  have t2 := T_between (v.next n rev) ((ops n j).join b rev x y lo hi).val.2 y
  have L' : ((dirW n rev v.old).length : ℤ) + (v.next n rev).length ≤ n := by exact_mod_cast L
  refine ⟨?_, h1.trans ((min_le_right _ _).trans hy)⟩
  rw [h2, abs_le]
  change -(n : ℤ) ≤ T (dirW n rev v.old) _ _ + _ ∧ T (dirW n rev v.old) _ _ + _ ≤ (n : ℤ)
  constructor <;> omega

theorem mem_forall₂ {α β : Type} {R : α → β → Prop} {l : List α} {m : List β} (h : List.Forall₂ R l m) : ∀ y ∈ m, ∃ x ∈ l, R x y := by
  induction h with
  | nil => exact fun y h => absurd h List.not_mem_nil
  | cons h1 _ ih =>
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨_, List.mem_cons_self, h1⟩
    · obtain ⟨x, hx, h⟩ := ih y hy; exact ⟨x, List.mem_cons_of_mem _ hx, h⟩

theorem screen_small (h : Is n j b v) (rev : Bool) {qs : List Box} (hq : ∀ q ∈ qs, q.Good ∧ q.z1 ≤ n) (ho : qs.Pairwise Box.Before) :
    ∀ o ∈ ((ops n j).screen b rev qs).val, ∀ c, o = some c → |c| ≤ (n : ℤ) := fun o hm c hc => by
  obtain ⟨q, hqm, H⟩ := mem_forall₂ ((opsStmt n j).screen b v h rev qs hq ho) o hm
  obtain ⟨L, L'⟩ := (is_frame h).lengths rev
  obtain ⟨g1, g2, g3, g4⟩ := (hq q hqm).1
  have e := H c hc q.x0 q.z1 le_rfl g1 g2 le_rfl (g3.trans g2)
  have t1 := T_between (dirW n rev v.new) q.x0 q.z1
  have t2 := T_between (dirW n rev v.old) q.x0 q.z1
  change T (dirW n rev v.new) _ _ - T (dirW n rev v.old) _ _ = c at e
  have l1 : ((dirW n rev v.old).length : ℤ) ≤ n := by exact_mod_cast (Nat.le_add_right _ _).trans L
  have l2 : ((dirW n rev v.new).length : ℤ) ≤ n := by exact_mod_cast L'
  rw [← e, abs_le]
  constructor <;> omega

theorem points_small (h : Is n j b v) (rev : Bool) {qs : List (Req × ℕ)} (hq : ∀ q ∈ qs, ReqOK n q.1 ∧ q.1.box.x0 ≤ q.2 ∧ q.2 ≤ q.1.box.x1)
    (ho : (qs.map fun q => q.1.box).Pairwise Box.Before) (hV : ∀ q ∈ qs, Light V q.1.runs) : ∀ r ∈ ((ops n j).points b rev qs).val, Words.pick n (2 * n + V) r := fun r hr => by
  obtain ⟨q, hqm, ⟨⟨⟨-, h1⟩, -⟩, h2⟩⟩ := mem_forall₂ ((opsStmt n j).points b v h rev qs hq ho) r hr
  obtain ⟨L, L'⟩ := (is_frame h).lengths rev
  obtain ⟨⟨-, z1, z2, -⟩, -⟩ := hq q hqm
  have W := weighted_between (u := dirW n rev v.new) (w := v.next n rev) (m := 2 * n) (by omega) (hV q hqm) q.2 r.2
  refine ⟨?_, by omega⟩
  rw [h2, abs_le]
  change -((2 * n + V : ℕ) : ℤ) ≤ T (dirW n rev v.new) _ _ + _ ∧ T (dirW n rev v.new) _ _ + _ ≤ ((2 * n + V : ℕ) : ℤ)
  push_cast at W ⊢
  constructor <;> omega

theorem profiles_small (h : Is n j b v) (rev : Bool) {qs : List Req} (hq : ∀ q ∈ qs, ReqOK n q) (ho : (qs.map Req.box).Pairwise Box.Before) (hV : ∀ q ∈ qs, Light V q.runs) :
    ∀ rs ∈ ((ops n j).profiles b rev qs).val, ∀ r ∈ rs, Words.run n (2 * n + V) r := fun rs hrs r hr => by
  obtain ⟨q, hqm, ⟨⟨hc, hs⟩, -⟩⟩ := mem_forall₂ ((opsStmt n j).profiles b v h rev qs hq ho) rs hrs
  obtain ⟨L, L'⟩ := (is_frame h).lengths rev
  obtain ⟨good, z1, z2, -⟩ := hq q hqm
  obtain ⟨c1, c2, c3⟩ := V9.covers_mem hc r hr
  have e := V9.runAt_mem hc r hr r.lo le_rfl c2
  rw [hs r.lo c1 (c2.trans c3)] at e
  have hx : r.lo ≤ q.box.x1 := c2.trans c3
  have hy : q.box.x1 ≤ q.y := good.2.2.2.trans z1
  have G := gain_between (u := dirW n rev v.new) (w := v.next n rev) (m := 2 * n) (by omega) (hV q hqm) good hx
  have O := opt_between (f := fun z => v.C₀ n rev r.lo z + T (v.next n rev) z q.y) (p := 0) (q := n) (hx.trans hy) fun z => by
    have t1 := T_between (dirW n rev v.old) r.lo z
    have t2 := T_between (v.next n rev) z q.y
    have l : ((dirW n rev v.old).length : ℤ) + (v.next n rev).length ≤ n := by exact_mod_cast L
    change 0 ≤ T (dirW n rev v.old) _ _ + _ ∧ T (dirW n rev v.old) _ _ + _ ≤ (n : ℤ)
    constructor <;> omega
  refine ⟨by omega, by omega, ?_⟩
  change gain (T (dirW n rev v.new)) _ _ _ - _ = r.val at e
  rw [← e, abs_le]
  push_cast at G ⊢
  constructor <;> omega

/-! ### Paths -/

/-- The heights of a canonical path are at most its last one. -/
theorem canon_le {A P : ℕ → ℕ → ℕ → ℤ} {β : ℕ → ℤ} {bx : Box} {p : ℕ → ℕ} {x k : ℕ} (h : Canon A k P β bx p x) (hz : bx.z1 ≤ n) (hx : x ≤ n) : ∀ t ≤ k, p t ≤ n := by
  obtain ⟨h0, ⟨⟨-, h1⟩, -⟩, h2⟩ := h
  have key : ∀ m t : ℕ, t + m = k → 1 ≤ t → p t ≤ n := by
    intro m
    induction m with
    | zero => intro t ht _; rw [show t = k by omega]; exact h1.trans hz
    | succ m ih => intro t ht h3; exact (h2 t h3 (by omega)).1.2.trans (ih (t + 1) (by omega) (by omega))
  intro t ht
  rcases Nat.eq_zero_or_pos t with rfl | h3
  · rw [h0]; exact hx
  · exact key (k - t) t (by omega) h3

theorem path_heights {k : ℕ} {l : List ℕ} (hl : l.length = k + 1) (h : ∀ t ≤ k, bdF l t ≤ n) : ∀ t ∈ l, t ≤ n := fun t ht => by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ht
  have := h i (by omega)
  rwa [bdF, List.getD_eq_getElem _ _ hi] at this

variable {C : Type} {S : Block C → View → Prop} {Lv : Lvl C} {c : Block C} {a : Ask} {p : Path}

theorem now_small (F : Frame n c v) (rev : Bool) (ha : AskOK n c rev a) (hV : Light V a.job.runs) (h : IsNow n v rev a p) : Words.path n (2 * n + V) p := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨⟨good, z1, z2, -⟩, x0, x1, -⟩ := ha
  obtain ⟨L, L'⟩ := F.lengths rev
  have hk : 1 ≤ v.k := List.length_pos_iff.2 F.kids
  have G := gain_between (u := dirW n rev v.new) (w := v.next n rev) (m := 2 * n) (by omega) hV good x1
  have g4 := good.2.2.2
  refine ⟨?_, path_heights h1 (canon_le h2 (by omega) (by omega))⟩
  rw [h3, abs_le]
  change -((2 * n + V : ℕ) : ℤ) ≤ gain (T (dirW n rev v.new)) _ _ _ ∧ gain (T (dirW n rev v.new)) _ _ _ ≤ ((2 * n + V : ℕ) : ℤ)
  push_cast at G ⊢
  constructor <;> omega

/-- **The canonical present paths.** -/
theorem paths_small (hL : LvlGood n S Lv) (h : S c v) (rev : Bool) {asks : List Ask} (ha : ∀ a ∈ asks, AskOK n c rev a) (ho : asks.Pairwise Ask.Le) (hV : ∀ a ∈ asks, Light V a.job.runs) :
    ∀ p ∈ (paths Lv c rev asks).val, Words.path n (2 * n + V) p := fun p hp => by
  obtain ⟨a, ham, H⟩ := mem_forall₂ (bisectStmt factsStmt C n S Lv hL c v h rev asks ha ho) p hp
  exact now_small (hL.frame c v h) rev (ha a ham) (hV a ham) H

/-- **The canonical snapshot path.** -/
theorem old_small (hL : LvlGood n S Lv) (h : S c v) (rev : Bool) (ha : AskOK n c rev a) (hV : Light V a.job.runs) : Words.path n (2 * n + V) (Lv.old c rev a).val := by
  obtain ⟨h1, h2, h3⟩ := hL.old c v h rev a ha
  obtain ⟨⟨good, z1, z2, -⟩, x0, x1, -⟩ := ha
  have F := hL.frame c v h
  obtain ⟨L, L'⟩ := F.lengths rev
  have hk : 1 ≤ v.k := List.length_pos_iff.2 F.kids
  have G := gain_between (u := dirW n rev v.old) (w := v.next n rev) (m := 2 * n) (by omega) hV good x1
  have g4 := good.2.2.2
  refine ⟨?_, path_heights h1 (canon_le h2 (by omega) (by omega))⟩
  rw [h3, abs_le]
  change -((2 * n + V : ℕ) : ℤ) ≤ gain (T (dirW n rev v.old)) _ _ _ ∧ gain (T (dirW n rev v.old)) _ _ _ ≤ ((2 * n + V : ℕ) : ℤ)
  push_cast at G ⊢
  constructor <;> omega

/-- Both theorems are for the blocks of every height: the level of a leaf and of a node keep their contracts. -/
theorem leaf_level (n : ℕ) : LvlGood n (Is n 0) (lvlLeaf n) := (leafStmt factsStmt runsAlgStmt jobStmt n).1

theorem node_level (n j : ℕ) : LvlGood n (Is n (j + 1)) (lvlNode (ops n j) n) :=
  have h := sweepStmt factsStmt kidsStmt jobStmt _ n _ _ (opsStmt n j)
  ⟨fun _ _ hb => hb.1, h.1, h.2, nodeCertsStmt factsStmt kidsStmt _ n _ _ (opsStmt n j).screen⟩

/-! ### The answer -/

theorem rangeLis_le (a : Arr) (l r : ℕ) : rangeLis a l r ≤ a.length := by
  have h := arrayStmt a l r
  have h1 := (T_between (wordOf a) l (r + 1)).2
  have h2 := grid_length (V7.grid_wordOf a)
  omega

/-- **The answer of a query.** -/
theorem ask_small (a : Arr) {ch : List (ℕ × Option ℤ)} (hd : (ch.map Prod.fst).Nodup) (hc : ∀ c ∈ ch, c.1 < a.length) (l r : ℕ) : (ask (build a).val ch l r).val ≤ a.length := by
  have e := corridor_exact a ch hd hc l r
  have h := rangeLis_le (opsApply a ch) l r
  rw [length_opsApply] at h
  exact (congrArg (· ≤ a.length) e).mpr h

end RangeLIS.Corridor.Alg
