import RangeLIS.PaperText.YGrowDefs
import RangeLIS.PaperText.XGrowRun

/-!
# Lists of any length: the run between two builds, and runs in parts

* `quiet`: before the build the run is that of the structure of the last build, with one step more for each operation; the list has not become much shorter (`near_of`): "so `ℓ` is always at most a constant times `max(n, m)`".
* `quiet_next`: one operation before the build, or the one that builds.
* `gst_add` and its companions: after `a` operations the run is a run from the state of this moment, against the adversary that knows the reports so far.
-/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube.GrowList

open RangeLIS.PaperText Steps RangeLIS.Gap
open RangeLIS.PaperText.XGap (Edit listG Holds ListOk Vals Near free_facts listG_spec)
open RangeLIS.PaperText.Cube.GapList (isSet EditOk IsAdvL listAt runS editS ed ct movesTo runS_holds)

variable {F : Fam} {U n : ℕ}

/-! ## Operations -/

theorem isSet_moves (e : Edit) : isSet e ↔ e.moves = false := by cases e <;> simp [isSet, Edit.moves]

theorem not_isSet {e : Edit} (h : ¬ isSet e) : e.moves = true := by
  cases k : e.moves with
  | true => rfl
  | false => exact absurd ((isSet_moves e).2 k) h

theorem listOk {e : Edit} (h : EditOk U e) : ListOk (fun v => |v| ≤ (U : ℤ)) (.edit e) := by
  cases e with
  | ins i c => exact h
  | del i => trivial
  | set i c => exact h

/-- One operation on a list with less than `c` places. -/
theorem free_step {xs : List (Option ℤ)} {c : ℕ} {e : Edit} (hx : ∀ v, some v ∈ xs → |v| ≤ (U : ℤ)) (he : EditOk U e) (hc : xs.length < c ∨ isSet e) :
    e.after c xs = e.free xs ∧ (∀ v, some v ∈ e.free xs → |v| ≤ (U : ℤ)) ∧ (e.free xs).length ≤ xs.length + (if isSet e then 0 else 1) ∧ xs.length ≤ (e.free xs).length + (if isSet e then 0 else 1) := by
  obtain ⟨h1, h2, h3, h4⟩ := free_facts (ok := fun v => |v| ≤ (U : ℤ)) (c := c) e hx (listOk he) (hc.imp_right (isSet_moves e).1)
  have e1 : (if e.moves = true then 1 else 0) = if isSet e then 0 else 1 := by
    by_cases g : isSet e
    · rw [if_pos g, (isSet_moves e).1 g]; rfl
    · rw [if_neg g, not_isSet g]; rfl
  rw [e1] at h3 h4
  exact ⟨h1, h2, h3, h4⟩

theorem free_small {xs : List (Option ℤ)} {e : Edit} (hx : ∀ v, some v ∈ xs → |v| ≤ (U : ℤ)) (he : EditOk U e) : ∀ v, some v ∈ e.free xs → |v| ≤ (U : ℤ) :=
  (free_step (c := xs.length + 1) hx he (Or.inl (Nat.lt_succ_self _))).2.1

/-! ## Lists after operations -/

theorem freeAt_congr {xs : List (Option ℤ)} {adv : List ℕ → Edit} {r r' : List ℕ} : ∀ i, r.take i = r'.take i → freeAt xs adv r i = freeAt xs adv r' i
  | 0, _ => rfl
  | i+1, h => by
    have h1 : r.take i = r'.take i := by
      have := congrArg (List.take i) h; rwa [List.take_take, List.take_take, min_eq_left (Nat.le_succ i)] at this
    rw [freeAt, freeAt, freeAt_congr i h1, h1]

theorem listAt_congr {N : ℕ} {xs : List (Option ℤ)} {adv : List ℕ → Edit} {r r' : List ℕ} : ∀ i, r.take i = r'.take i → listAt N xs adv r i = listAt N xs adv r' i
  | 0, _ => rfl
  | i+1, h => by
    have h1 : r.take i = r'.take i := by
      have := congrArg (List.take i) h; rwa [List.take_take, List.take_take, min_eq_left (Nat.le_succ i)] at this
    rw [listAt, listAt, listAt_congr i h1, h1]

theorem freeAt_small {xs : List (Option ℤ)} {adv : List ℕ → Edit} (hx : ∀ v, some v ∈ xs → |v| ≤ (U : ℤ)) (ha : IsAdvL U adv) (r : List ℕ) : ∀ i, ∀ v, some v ∈ freeAt xs adv r i → |v| ≤ (U : ℤ)
  | 0 => hx
  | i+1 => free_small (freeAt_small hx ha r i) (ha _)

theorem freeAt_add {xs : List (Option ℤ)} {adv : List ℕ → Edit} {r r' : List ℕ} : ∀ j, freeAt xs adv (r ++ r') (r.length + j) = freeAt (freeAt xs adv r r.length) (fun s => adv (r ++ s)) r' j
  | 0 => freeAt_congr _ (List.take_append_of_le_length le_rfl)
  | j+1 => by
    rw [← Nat.add_assoc, freeAt, freeAt_add j, freeAt, List.take_length_add_append]

/-! ## Runs in parts -/

section parts
variable (F U n) (σ0 : GrowSt F) (xs : List (Option ℤ)) (adv : List ℕ → Edit)

theorem run_next (i : ℕ) : gst F U n σ0 adv (i+1) = (growS F U n (ged F U n σ0 adv i) (gst F U n σ0 adv i)).val.1 ∧
    grp F U n σ0 adv (i+1) = grp F U n σ0 adv i ++ [(growS F U n (ged F U n σ0 adv i) (gst F U n σ0 adv i)).val.2] := by
  unfold gst grp; rw [runG]; exact ⟨rfl, rfl⟩

theorem grp_length : ∀ i, (grp F U n σ0 adv i).length = i
  | 0 => rfl
  | i+1 => by rw [(run_next F U n σ0 adv i).2, List.length_append, grp_length i]; rfl

theorem grp_take {i : ℕ} : ∀ t, i ≤ t → (grp F U n σ0 adv t).take i = grp F U n σ0 adv i := by
  refine Nat.le_induction ?_ fun t h ih => ?_
  · exact List.take_of_length_le (grp_length F U n σ0 adv i).le
  · rw [(run_next F U n σ0 adv t).2, List.take_append_of_le_length (by rw [grp_length]; exact h), ih]

theorem gls_next (i : ℕ) : gls F U n σ0 xs adv (i+1) = (ged F U n σ0 adv i).free (gls F U n σ0 xs adv i) := by
  have h := grp_take F U n σ0 adv (i+1) (Nat.le_succ i)
  unfold gls
  rw [freeAt, h, ged, freeAt_congr i (h.trans (List.take_of_length_le (grp_length F U n σ0 adv i).le).symm)]

/-- The adversary after `a` operations. -/
def later (a : ℕ) : List ℕ → Edit := fun r => adv (grp F U n σ0 adv a ++ r)

/-- **After `a` operations.** -/
theorem run_add (a : ℕ) : ∀ j, gst F U n σ0 adv (a + j) = gst F U n (gst F U n σ0 adv a) (later F U n σ0 adv a) j ∧
    grp F U n σ0 adv (a + j) = grp F U n σ0 adv a ++ grp F U n (gst F U n σ0 adv a) (later F U n σ0 adv a) j
  | 0 => ⟨rfl, (List.append_nil _).symm⟩
  | j+1 => by
    obtain ⟨h1, h2⟩ := run_add a j
    obtain ⟨g1, g2⟩ := run_next F U n σ0 adv (a + j)
    obtain ⟨k1, k2⟩ := run_next F U n (gst F U n σ0 adv a) (later F U n σ0 adv a) j
    have e : ged F U n σ0 adv (a + j) = ged F U n (gst F U n σ0 adv a) (later F U n σ0 adv a) j := by rw [ged, h2]; rfl
    rw [← Nat.add_assoc, g1, g2, k1, k2, e, h1, h2, List.append_assoc]
    exact ⟨rfl, rfl⟩

theorem ged_add (a j : ℕ) : ged F U n σ0 adv (a + j) = ged F U n (gst F U n σ0 adv a) (later F U n σ0 adv a) j := by rw [ged, (run_add F U n σ0 adv a j).2]; rfl

theorem gct_add (a j : ℕ) : gct F U n σ0 adv (a + j) = gct F U n (gst F U n σ0 adv a) (later F U n σ0 adv a) j := by rw [gct, ged_add, (run_add F U n σ0 adv a j).1]; rfl

theorem gtn_add (a j : ℕ) : gtn F U n σ0 adv (a + j) = gtn F U n (gst F U n σ0 adv a) (later F U n σ0 adv a) j := by rw [gtn, ged_add, (run_add F U n σ0 adv a j).1]; rfl

theorem gls_add (a j : ℕ) : gls F U n σ0 xs adv (a + j) = gls F U n (gst F U n σ0 adv a) (gls F U n σ0 xs adv a) (later F U n σ0 adv a) j := by
  have h := freeAt_add (xs := xs) (adv := adv) (r := grp F U n σ0 adv a) (r' := grp F U n (gst F U n σ0 adv a) (later F U n σ0 adv a) j) j
  rw [grp_length] at h
  rw [gls, (run_add F U n σ0 adv a j).2, h]; rfl

end parts

/-! ## A build -/

theorem build_facts (w : Bits) (xs : List (Option ℤ)) : let ℓ := max n xs.length; let S := F.start (2 * ℓ) (fun i => w i) xs
    (buildS F n w xs).val = ⟨ℓ, ℓ / 2, S.val.1, S.val.2.1, S.val.2.2, fun i => w (i + F.need (2 * ℓ))⟩ ∧ (buildS F n w xs).cost = S.cost + xs.length + 2 := by
  intro ℓ S
  refine ⟨by simp only [buildS, val_bind, val_pure, val_lenL]; rfl, ?_⟩
  simp only [buildS, val_bind, cost_bind, cost_tick, cost_pure, val_lenL, cost_lenL]
  change 1 + (xs.length + 1 + (S.cost + 0)) = _
  omega

/-! ## Between two builds -/

theorem moves_succ {σ : Type} {B : ℕ × ℤ → σ → Steps (σ × ℕ)} (S0 : GapSt × σ) (adv : List ℕ → Edit) (i : ℕ) : #(movesTo U B S0 adv (i+1)) = #(movesTo U B S0 adv i) + if isSet (ed U B S0 adv i) then 0 else 1 := by
  unfold movesTo
  rw [range_add_one, filter_insert]
  by_cases g : isSet (ed U B S0 adv i)
  · rw [if_pos g, if_neg (not_not.2 g), Nat.add_zero]
  · rw [if_neg g, if_pos g, card_insert_of_notMem (by simp)]

section quiet
variable {ℓ : ℕ} {x : F.Mem (2 * ℓ)} {G0 : GapSt} {T0 : F.St (2 * ℓ)} {v : Bits} {xs : List (Option ℤ)} {adv : List ℕ → Edit} {j : ℕ}

/-- The state and the report of one operation, and its steps. -/
theorem grow_one (e : Edit) (G : GapSt) (T : F.St (2 * ℓ)) : let E := editS U (F.step (2 * ℓ) x) e (G, T); let σ : GrowSt F := ⟨ℓ, j, x, G, T, v⟩; let τ := turnS F n e σ E.val.1
    (growS F U n e σ).val = (τ.val, E.val.2) ∧ (growS F U n e σ).cost = E.cost + 1 + τ.cost := by
  intro E σ τ
  refine ⟨rfl, ?_⟩
  simp only [growS, cost_bind, cost_tick, cost_pure]
  change 1 + (E.cost + (τ.cost + 0)) = _
  omega

theorem turn_quiet {e : Edit} {s : GapSt × F.St (2 * ℓ)} {G : GapSt} {T : F.St (2 * ℓ)} (h : isSet e ∨ 1 ≤ j) :
    turnS F n e (⟨ℓ, j, x, G, T, v⟩ : GrowSt F) s = pure ⟨ℓ, j - if isSet e then 0 else 1, x, s.1, s.2, v⟩ := by
  by_cases g : isSet e
  · rw [if_pos g, turnS, (isSet_moves e).1 g]; rfl
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by have := h.resolve_left g; omega⟩
    rw [if_neg g, turnS, not_isSet g]; rfl

variable (U n x G0 T0 v xs adv j)

/-- The run `T` of the structure for `2ℓ` places, and the run of the whole program, agree before the operation number `i`; `k` insertions and deletions are done. -/
structure Quiet (i k : ℕ) : Prop where
  st : gst F U n ⟨ℓ, j, x, G0, T0, v⟩ adv i = ⟨ℓ, j - k, x, (runS U (F.step (2 * ℓ) x) (G0, T0) adv i).val.1.1, (runS U (F.step (2 * ℓ) x) (G0, T0) adv i).val.1.2, v⟩
  rp : grp F U n ⟨ℓ, j, x, G0, T0, v⟩ adv i = (runS U (F.step (2 * ℓ) x) (G0, T0) adv i).val.2
  ls : gls F U n ⟨ℓ, j, x, G0, T0, v⟩ xs adv i = listAt (2 * ℓ) xs adv (runS U (F.step (2 * ℓ) x) (G0, T0) adv i).val.2 i
  up : (gls F U n ⟨ℓ, j, x, G0, T0, v⟩ xs adv i).length ≤ xs.length + k
  lo : xs.length ≤ (gls F U n ⟨ℓ, j, x, G0, T0, v⟩ xs adv i).length + k

/-- What the next operation does, also if it builds. -/
structure Next (i k : ℕ) : Prop where
  op : ged F U n ⟨ℓ, j, x, G0, T0, v⟩ adv i = ed U (F.step (2 * ℓ) x) (G0, T0) adv i
  out : (growS F U n (ged F U n ⟨ℓ, j, x, G0, T0, v⟩ adv i) (gst F U n ⟨ℓ, j, x, G0, T0, v⟩ adv i)).val.2 = (editS U (F.step (2 * ℓ) x) (ed U (F.step (2 * ℓ) x) (G0, T0) adv i) (runS U (F.step (2 * ℓ) x) (G0, T0) adv i).val.1).val.2
  rp : grp F U n ⟨ℓ, j, x, G0, T0, v⟩ adv (i+1) = (runS U (F.step (2 * ℓ) x) (G0, T0) adv (i+1)).val.2
  ls : gls F U n ⟨ℓ, j, x, G0, T0, v⟩ xs adv (i+1) = listAt (2 * ℓ) xs adv (runS U (F.step (2 * ℓ) x) (G0, T0) adv (i+1)).val.2 (i+1)
  up : (gls F U n ⟨ℓ, j, x, G0, T0, v⟩ xs adv (i+1)).length ≤ xs.length + (k + if isSet (ed U (F.step (2 * ℓ) x) (G0, T0) adv i) then 0 else 1)
  lo : xs.length ≤ (gls F U n ⟨ℓ, j, x, G0, T0, v⟩ xs adv (i+1)).length + (k + if isSet (ed U (F.step (2 * ℓ) x) (G0, T0) adv i) then 0 else 1)
  time : gct F U n ⟨ℓ, j, x, G0, T0, v⟩ adv i = ct U (F.step (2 * ℓ) x) (G0, T0) adv i + 1 + gtn F U n ⟨ℓ, j, x, G0, T0, v⟩ adv i
  calm : isSet (ed U (F.step (2 * ℓ) x) (G0, T0) adv i) ∨ k + 1 ≤ j → gtn F U n ⟨ℓ, j, x, G0, T0, v⟩ adv i = 0 ∧
    gst F U n ⟨ℓ, j, x, G0, T0, v⟩ adv (i+1) = ⟨ℓ, j - (k + if isSet (ed U (F.step (2 * ℓ) x) (G0, T0) adv i) then 0 else 1), x, (runS U (F.step (2 * ℓ) x) (G0, T0) adv (i+1)).val.1.1, (runS U (F.step (2 * ℓ) x) (G0, T0) adv (i+1)).val.1.2, v⟩
  turn : ¬ isSet (ed U (F.step (2 * ℓ) x) (G0, T0) adv i) → k = j → gst F U n ⟨ℓ, j, x, G0, T0, v⟩ adv (i+1) = (buildS F n v (gls F U n ⟨ℓ, j, x, G0, T0, v⟩ xs adv (i+1))).val ∧
    gtn F U n ⟨ℓ, j, x, G0, T0, v⟩ adv i ≤ 120 * ℓ + (buildS F n v (gls F U n ⟨ℓ, j, x, G0, T0, v⟩ xs adv (i+1))).cost

variable {U n x G0 T0 v xs adv j}

theorem quiet_next (h0 : Holds (2 * ℓ) xs G0) (hx : ∀ v, some v ∈ xs → |v| ≤ (U : ℤ)) (ha : IsAdvL U adv) (hl : 1 ≤ ℓ) (room : xs.length + j + 1 ≤ 2 * ℓ) {i k : ℕ} (hk : k ≤ j)
    (h : Quiet U n x G0 T0 v xs adv j i k) : Next U n x G0 T0 v xs adv j i k := by
  obtain ⟨h1, h2, h4, h5, h6⟩ := h
  have hh := runS_holds (U := U) (B := F.step (2 * ℓ) x) (T0 := T0) (adv := adv) h0 (i+1)
  have nx : (runS U (F.step (2 * ℓ) x) (G0, T0) adv (i+1)).val = ((editS U (F.step (2 * ℓ) x) (ed U (F.step (2 * ℓ) x) (G0, T0) adv i) (runS U (F.step (2 * ℓ) x) (G0, T0) adv i).val.1).val.1,
      (runS U (F.step (2 * ℓ) x) (G0, T0) adv i).val.2 ++ [(editS U (F.step (2 * ℓ) x) (ed U (F.step (2 * ℓ) x) (G0, T0) adv i) (runS U (F.step (2 * ℓ) x) (G0, T0) adv i).val.1).val.2]) := by rw [runS]; rfl
  have h3 : ged F U n ⟨ℓ, j, x, G0, T0, v⟩ adv i = ed U (F.step (2 * ℓ) x) (G0, T0) adv i := by rw [ged, h2]; rfl
  have len : (runS U (F.step (2 * ℓ) x) (G0, T0) adv i).val.2.length = i := by rw [← h2]; exact grp_length F U n _ adv i
  have he : EditOk U (ed U (F.step (2 * ℓ) x) (G0, T0) adv i) := ha _
  obtain ⟨g1, g2⟩ := run_next F U n ⟨ℓ, j, x, G0, T0, v⟩ adv i
  obtain ⟨f1, f2, f3, f4⟩ := free_step (c := 2 * ℓ) (xs := gls F U n ⟨ℓ, j, x, G0, T0, v⟩ xs adv i) (freeAt_small hx ha _ i) he (Or.inl (by omega))
  have ls := gls_next F U n ⟨ℓ, j, x, G0, T0, v⟩ xs adv i
  rw [h3] at ls
  obtain ⟨o1, o2⟩ := grow_one (F := F) (n := n) (U := U) (x := x) (v := v) (j := j - k) (ed U (F.step (2 * ℓ) x) (G0, T0) adv i) (runS U (F.step (2 * ℓ) x) (G0, T0) adv i).val.1.1 (runS U (F.step (2 * ℓ) x) (G0, T0) adv i).val.1.2
  have tn : gtn F U n ⟨ℓ, j, x, G0, T0, v⟩ adv i = (turnS F n (ed U (F.step (2 * ℓ) x) (G0, T0) adv i) (⟨ℓ, j - k, x, (runS U (F.step (2 * ℓ) x) (G0, T0) adv i).val.1.1, (runS U (F.step (2 * ℓ) x) (G0, T0) adv i).val.1.2, v⟩ : GrowSt F)
      (runS U (F.step (2 * ℓ) x) (G0, T0) adv (i+1)).val.1).cost := by rw [gtn, h1, h3, nx]
  have r1 : grp F U n ⟨ℓ, j, x, G0, T0, v⟩ adv (i+1) = (runS U (F.step (2 * ℓ) x) (G0, T0) adv (i+1)).val.2 := by rw [g2, h2, nx, h3, h1, o1]
  have l1 : gls F U n ⟨ℓ, j, x, G0, T0, v⟩ xs adv (i+1) = listAt (2 * ℓ) xs adv (runS U (F.step (2 * ℓ) x) (G0, T0) adv (i+1)).val.2 (i+1) := by
    rw [ls, ← f1, h4, listAt, nx]
    dsimp only
    rw [List.take_append_of_le_length len.ge, List.take_of_length_le len.le, listAt_congr i (List.take_append_of_le_length len.ge)]; rfl
  rw [← l1] at hh
  refine ⟨h3, by rw [h3, h1, o1], r1, l1, by rw [ls]; omega, by rw [ls]; omega, ?_, fun hq => ?_, fun g hj => ?_⟩
  · rw [tn, gct, h3, h1, o2, nx]; rfl
  · have q := turn_quiet (F := F) (n := n) (x := x) (v := v) (j := j - k) (e := ed U (F.step (2 * ℓ) x) (G0, T0) adv i) (s := (runS U (F.step (2 * ℓ) x) (G0, T0) adv (i+1)).val.1)
      (G := (runS U (F.step (2 * ℓ) x) (G0, T0) adv i).val.1.1) (T := (runS U (F.step (2 * ℓ) x) (G0, T0) adv i).val.1.2) (hq.imp_right fun _ => by omega)
    refine ⟨by rw [tn, q]; rfl, ?_⟩
    rw [nx] at q
    rw [g1, h3, h1, o1, q, nx]; simp only [val_pure, Nat.sub_sub]
  · subst hj
    obtain ⟨r1, r2⟩ := listG_spec (by omega : 1 ≤ 2 * ℓ) hh
    have q : turnS F n (ed U (F.step (2 * ℓ) x) (G0, T0) adv i) (⟨ℓ, k - k, x, (runS U (F.step (2 * ℓ) x) (G0, T0) adv i).val.1.1, (runS U (F.step (2 * ℓ) x) (G0, T0) adv i).val.1.2, v⟩ : GrowSt F)
        (runS U (F.step (2 * ℓ) x) (G0, T0) adv (i+1)).val.1 = (do let xs ← listG (runS U (F.step (2 * ℓ) x) (G0, T0) adv (i+1)).val.1.1; buildS F n v xs) := by
      rw [Nat.sub_self, turnS, not_isSet g]
    constructor
    · rw [nx] at q r1
      rw [g1, h3, h1, o1, q, val_bind, r1]
    · rw [tn, q, cost_bind, r1]; omega

/-- **Before the build** the run is that of the structure for `2ℓ` places. -/
theorem quiet (h0 : Holds (2 * ℓ) xs G0) (hx : ∀ v, some v ∈ xs → |v| ≤ (U : ℤ)) (ha : IsAdvL U adv) (hl : 1 ≤ ℓ) (room : xs.length + j + 1 ≤ 2 * ℓ) : ∀ i, #(movesTo U (F.step (2 * ℓ) x) (G0, T0) adv i) ≤ j →
    Quiet U n x G0 T0 v xs adv j i #(movesTo U (F.step (2 * ℓ) x) (G0, T0) adv i)
  | 0 => fun _ => ⟨rfl, rfl, rfl, le_rfl, le_rfl⟩
  | i+1 => fun hk => by
    have mk := moves_succ (U := U) (B := F.step (2 * ℓ) x) (G0, T0) adv i
    have h := quiet h0 hx ha hl room i (by omega)
    obtain ⟨-, -, h1, h2, h3, h4, -, h5, -⟩ := quiet_next h0 hx ha hl room (by omega) h
    rw [mk]
    refine ⟨(h5 ?_).2, h1, h2, h3, h4⟩
    by_cases g : isSet (ed U (F.step (2 * ℓ) x) (G0, T0) adv i)
    · exact Or.inl g
    · rw [if_neg g] at mk; exact Or.inr (by omega)

/-- "`ℓ` is always at most a constant times `max(n, m)`." -/
theorem near_of {k m l : ℕ} (hk : k ≤ max n l / 2) (h : l ≤ m + k) : Near n (max n l) m := ⟨le_max_left _ _, by omega⟩

end quiet

end RangeLIS.PaperText.Cube.GrowList
