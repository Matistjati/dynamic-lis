module

public import RangeLIS.Corridor.AlgSpec
public import RangeLIS.Corridor.Transfer
public import RangeLIS.Corridor.TransferJoin

/-!
# `FactsStmt`, `KidsStmt`, `CanonOptStmt`

* `flip_append`, `flip_flatMap`, `dirKids_flatMap`: the word of a direction is the join of the children in that direction.
* `onGrid_*`, `diff_dirW`: grid and difference pass to parts and to the other direction; `edits_of_diff`: first all deletions, then all
  insertions, so every word on the way is a sublist of the old or of the new word.
* `T_dirW_not`: a transfer in one direction, read in the coordinates of the other.
* `factsStmt`, `kidsStmt`, `canonOptStmt`.
-/

@[expose] public section

namespace RangeLIS.Corridor.Alg

namespace V0

/-! ### The other direction -/

theorem flip_append (n : ℕ) (u v : Word) : flip n (u ++ v) = flip n v ++ flip n u := by
  simp [flip]

/-- The flip of a join is the join of the flips in the other order. -/
theorem flip_flatMap {α : Type} (n : ℕ) (f : α → Word) (l : List α) :
    flip n (l.flatMap f) = l.reverse.flatMap fun a => flip n (f a) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [flip_append, ih]

theorem flip_sublist (n : ℕ) {u w : Word} (h : u.Sublist w) : (flip n u).Sublist (flip n w) := (h.map _).reverse

theorem length_flip (n : ℕ) (w : Word) : (flip n w).length = w.length := by simp [flip]

theorem dirW_sublist (n : ℕ) (rev : Bool) {u w : Word} (h : u.Sublist w) : (dirW n rev u).Sublist (dirW n rev w) := by
  cases rev
  · exact h
  · exact flip_sublist n h

theorem length_dirW (n : ℕ) (rev : Bool) (w : Word) : (dirW n rev w).length = w.length := by
  cases rev
  · rfl
  · exact length_flip n w

/-! ### Words on the grid -/

theorem onGrid_sublist {n : ℕ} {u w : Word} (h : OnGrid n w) (hu : u.Sublist w) : OnGrid n u :=
  ⟨h.1.sublist hu, fun a ha => h.2 a (hu.subset ha)⟩

theorem onGrid_flip {n : ℕ} {w : Word} (h : OnGrid n w) : OnGrid n (flip n w) :=
  ⟨nodup_flip h.2 h.1, mem_flip h.2⟩

theorem onGrid_dirW {n : ℕ} {w : Word} (h : OnGrid n w) (rev : Bool) : OnGrid n (dirW n rev w) := by
  cases rev
  · exact h
  · exact onGrid_flip h

/-- A transfer in the opposite direction, read in the coordinates of this one. -/
theorem T_dirW_not {n : ℕ} {w : Word} (h : ∀ a ∈ w, 1 ≤ a ∧ a ≤ n) (rev : Bool) {x z : ℕ} (hx : x ≤ n) (hz : z ≤ n) :
    T (dirW n (!rev) w) (n - z) (n - x) = T (dirW n rev w) x z := by
  cases rev
  · exact flipStmt n w h x z hx hz
  · have := flipStmt n w h (n - z) (n - x) (Nat.sub_le _ _) (Nat.sub_le _ _)
    rw [Nat.sub_sub_self hx, Nat.sub_sub_self hz] at this
    exact this.symm

/-! ### Differences and edits -/

theorem diff_dirW {d : ℕ} {w w' : Word} (h : Diff d w w') (n : ℕ) (rev : Bool) :
    Diff d (dirW n rev w) (dirW n rev w') := by
  obtain ⟨m, h1, h2, h3⟩ := h
  exact ⟨dirW n rev m, dirW_sublist n rev h1, dirW_sublist n rev h2, by simpa only [length_dirW] using h3⟩

theorem eq_of_diff_zero {w w' : Word} (h : Diff 0 w w') : w = w' := by
  obtain ⟨m, h1, h2, h3⟩ := h
  have := h1.length_le
  have := h2.length_le
  exact (h1.eq_of_length (by omega)).symm.trans (h2.eq_of_length (by omega))

/-- Delete the heights of `w` that are not in `m`, from the last to the first. -/
theorem edits_del {m w : Word} (h : m.Sublist w) : ∀ p : Word, (p ++ w).Nodup →
    Edits (w.length - m.length) (p ++ w) (p ++ m) := by
  induction h with
  | slnil => intro p hp; exact Edits.refl _ hp
  | @cons m w a h ih =>
    intro p hp
    have h1 := ih (p ++ [a]) (by simpa using hp)
    have h2 : (p ++ a :: m).Nodup := hp.sublist ((h.cons_cons a).append_left p)
    have e : (a :: w).length - m.length = (w.length - m.length) + 1 := by
      have := h.length_le
      rw [List.length_cons]; omega
    rw [e]
    exact Edits.step (by simpa using h1) (Edit.del p m a h2)
  | @cons_cons m w a h ih =>
    intro p hp
    have h1 := ih (p ++ [a]) (by simpa using hp)
    simpa using h1

/-- Insert the heights of `w` that are not in `m`, after some other edits. -/
theorem edits_ins {m w : Word} (h : m.Sublist w) : ∀ (p : Word) (e : ℕ) (w₀ : Word), (p ++ w).Nodup →
    Edits e w₀ (p ++ m) → Edits (e + (w.length - m.length)) w₀ (p ++ w) := by
  induction h with
  | slnil => intro p e w₀ _ h; exact h
  | @cons m w a h ih =>
    intro p e w₀ hp h0
    have h1 := ih p e w₀ (hp.sublist ((List.sublist_cons_self a w).append_left p)) h0
    have e' : e + ((a :: w).length - m.length) = (e + (w.length - m.length)) + 1 := by
      have := h.length_le
      rw [List.length_cons]; omega
    rw [e']
    exact Edits.step h1 (Edit.ins p w a hp)
  | @cons_cons m w a h ih =>
    intro p e w₀ hp h0
    have h1 := ih (p ++ [a]) e w₀ (by simpa using hp) (by simpa using h0)
    simpa using h1

/-- A difference of at most `d` heights is made by at most `d` edits. -/
theorem edits_of_diff {d : ℕ} {w w' : Word} (h : Diff d w w') (hw : w.Nodup) (hw' : w'.Nodup) :
    ∃ e ≤ d, Edits e w w' := by
  obtain ⟨m, h1, h2, h3⟩ := h
  exact ⟨_, h3, edits_ins h2 [] _ w hw' (edits_del h1 [] hw)⟩

/-! ### The children in a direction -/

theorem length_dirKids (v : View) (n : ℕ) (rev : Bool) : (v.dirKids n rev).length = v.k := by
  cases rev <;> simp [View.dirKids, View.k]

theorem dirKids_fst (v : View) (n : ℕ) (rev : Bool) : (v.dirKids n rev).flatMap Prod.fst = dirW n rev v.old := by
  cases rev
  · rfl
  · simp only [View.dirKids, dirW, View.old, ite_true, flip_flatMap, ← List.map_reverse, List.flatMap_map]

theorem dirKids_snd (v : View) (n : ℕ) (rev : Bool) : (v.dirKids n rev).flatMap Prod.snd = dirW n rev v.new := by
  cases rev
  · rfl
  · simp only [View.dirKids, dirW, View.new, ite_true, flip_flatMap, ← List.map_reverse, List.flatMap_map]

/-- The transfers of the first `t` words of a list compose to that of their join. -/
theorem joins_take {α : Type} (f : α → Word) (a₀ : α) (l : List α) {t : ℕ} (h1 : 1 ≤ t) (h2 : t ≤ l.length) :
    Joins (fun s => T (f (l.getD s a₀))) t (T ((l.take t).flatMap f)) := by
  have hl : ((l.take t).map f).length = t := by simp [h2]
  have h := joinsStmt ((l.take t).map f) (by intro h; rw [h] at hl; simp at hl; omega)
  rw [hl] at h
  refine h.congr (fun s hs x z => ?_) fun x z _ => by rw [List.flatMap_def]
  have hs' : s < l.length := by omega
  simp [List.getD, hs, hs']

theorem val_revGo {α : Type} (l acc : List α) : (revGo l acc).val = l.reverse ++ acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons x l ih => simp [revGo, ih]

theorem val_revL {α : Type} (l : List α) : (revL l).val = l.reverse := by simp [revL, val_revGo]

theorem val_kidsD {B : Type} (b : Node B) (rev : Bool) : (kidsD b rev).val = if rev then b.body.reverse else b.body := by
  cases rev
  · rfl
  · exact val_revL _

/-- The place, from the left, of the `t`-th of `k` children in a direction. -/
def idx (k : ℕ) (rev : Bool) (t : ℕ) : ℕ := if rev then k - 1 - t else t

theorem idx_lt {k t : ℕ} (rev : Bool) (h : t < k) : idx k rev t < k := by
  unfold idx; split <;> omega

theorem kidsD_get {B : Type} (b : Node B) (rev : Bool) {t : ℕ} (h : t < (kidsD b rev).val.length) :
    ∃ h' : idx b.body.length rev t < b.body.length, (kidsD b rev).val[t] = b.body[idx b.body.length rev t] := by
  have hl : (kidsD b rev).val.length = b.body.length := by rw [val_kidsD]; cases rev <;> simp
  refine ⟨idx_lt rev (hl ▸ h), ?_⟩
  cases rev
  · rfl
  · simp [val_kidsD, idx]

/-- The words of the `t`-th child in a direction. -/
theorem dirKids_getD (v : View) (n : ℕ) (rev : Bool) {t : ℕ} (h : t < v.k) :
    (v.dirKids n rev).getD t ([], []) =
      (dirW n rev (v.kids[idx v.k rev t]'(idx_lt rev h)).1, dirW n rev (v.kids[idx v.k rev t]'(idx_lt rev h)).2) := by
  have h' : t < v.kids.length := h
  cases rev
  · simp [View.dirKids, idx, dirW, List.getD, h']
  · simp [View.dirKids, idx, dirW, List.getD, h', View.k]

/-- The snapshot words of the first `t` children in a direction. -/
theorem take_dirKids (v : View) (n : ℕ) (rev : Bool) {t : ℕ} (h : t < v.k) :
    ((v.dirKids n rev).take t).flatMap Prod.fst =
      dirW n rev (if rev then (v.kids.drop (idx v.k rev t + 1)).flatMap Prod.fst else (v.kids.take t).flatMap Prod.fst) := by
  cases rev
  · rfl
  · have e : v.kids.length - t = v.k - 1 - t + 1 := by unfold View.k at *; omega
    have e' : v.kids.reverse.take t = (v.kids.drop (v.k - 1 - t + 1)).reverse := by rw [List.take_reverse, e]
    simp only [View.dirKids, dirW, idx, ite_true, flip_flatMap, ← List.map_reverse, ← List.map_take, List.flatMap_map, e']

end V0

open V0

/-- **`FactsStmt`.** -/
theorem factsStmt : FactsStmt := fun C n b v F rev => by
  have hk : 1 ≤ v.k := List.length_pos_iff.2 F.kids
  have hold : OnGrid n v.old := onGrid_sublist F.grid ((List.sublist_append_right _ _).trans (List.sublist_append_left _ _))
  have hpre : OnGrid n v.pre := onGrid_sublist F.grid ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))
  have hpost : OnGrid n v.post := onGrid_sublist F.grid (List.sublist_append_right _ _)
  have hlen := length_dirKids v n rev
  refine ⟨hk, fun t => ⟨isTransfer_T _, isTransfer_T _, isTransfer_T _, isTransfer_T _⟩, fun t h1 h2 => ⟨?_, ?_⟩, ⟨?_, ?_⟩,
    ⟨isTransfer_T _, isTransfer_T _, isTransfer_T _⟩, ⟨(onGrid_dirW hold rev).1, ?_⟩, fun h0 => ?_, ?_⟩
  · exact joins_take Prod.snd ([], []) _ h1 (hlen.symm ▸ h2)
  · exact joins_take Prod.fst ([], []) _ h1 (hlen.symm ▸ h2)
  · rw [View.P, ← hlen, List.take_length, dirKids_snd, View.C]
  · rw [View.P₀, ← hlen, List.take_length, dirKids_fst, View.C₀]
  · cases rev
    · exact hpost.1
    · exact (onGrid_flip hpre).1
  · have h := F.diff
    rw [h0] at h
    rw [View.C, View.C₀, eq_of_diff_zero h]
  · exact edits_of_diff (diff_dirW F.diff n rev) (onGrid_dirW hold rev).1 (onGrid_dirW F.gridNew rev).1

/-- **`KidsStmt`.** -/
theorem kidsStmt : KidsStmt := fun B n S b v N rev => by
  obtain ⟨F, us, hS, hk, hd, hw⟩ := N
  have hlen : b.body.length = us.length := hS.length_eq
  have hvk : v.k = us.length := by rw [View.k, hk, List.length_map]
  have hl : (kidsD b rev).val.length = v.k := by rw [val_kidsD, hvk, ← hlen]; cases rev <;> simp
  refine ⟨hl, fun t h => ?_⟩
  have ht : t < v.k := hl ▸ h
  obtain ⟨h1, h2⟩ := kidsD_get b rev h
  have ek : b.body.length = v.k := hlen.trans hvk.symm
  simp only [ek] at h1 h2
  have hi : idx v.k rev t < us.length := hvk ▸ h1
  have hget : v.kids[idx v.k rev t]'h1 = (us[idx v.k rev t].old, us[idx v.k rev t].new) := by simp [hk]
  have hmem : us[idx v.k rev t] ∈ us := List.getElem_mem hi
  have eold : v.old = us.flatMap View.old := by rw [View.old, hk, List.flatMap_map]
  have enew : v.new = us.flatMap View.new := by rw [View.new, hk, List.flatMap_map]
  have gold : ∀ a ∈ us.flatMap View.old, 1 ≤ a ∧ a ≤ n := fun a ha =>
    F.grid.2 a (List.mem_append_left _ (List.mem_append_right _ (eold ▸ ha)))
  have gnew : ∀ a ∈ us.flatMap View.new, 1 ≤ a ∧ a ≤ n := fun a ha => F.gridNew.2 a (enew ▸ ha)
  have eA : v.A n rev t = us[idx v.k rev t].C n rev := by rw [View.A, dirKids_getD v n rev ht, hget, View.C]
  have eA₀ : v.A₀ n rev t = us[idx v.k rev t].C₀ n rev := by rw [View.A₀, dirKids_getD v n rev ht, hget, View.C₀]
  have hSi : S (kidsD b rev).val[t] us[idx v.k rev t] := by rw [h2]; exact hS.get (ek.symm ▸ h1) hi
  refine ⟨us[idx v.k rev t], hSi, hd ▸ List.le_sum_of_mem (List.mem_map_of_mem hmem), ⟨eA, eA₀⟩,
    fun x z hx hz => ⟨?_, ?_, ?_⟩⟩
  · rw [eA]
    exact T_dirW_not (fun a ha => gnew a (List.mem_flatMap.2 ⟨_, hmem, ha⟩)) rev hx hz
  · rw [eA₀]
    exact T_dirW_not (fun a ha => gold a (List.mem_flatMap.2 ⟨_, hmem, ha⟩)) rev hx hz
  · rw [View.P₀, take_dirKids v n rev ht]
    have e : us[idx v.k rev t].next n (!rev) = dirW n (!rev)
        (if rev then (v.kids.drop (idx v.k rev t + 1)).flatMap Prod.fst else (v.kids.take t).flatMap Prod.fst) := by
      cases rev
      · simp only [View.next, dirW, Bool.not_false, ite_true, (hw _ hi).1, hk, ← List.map_take, List.flatMap_map]; rfl
      · simp only [View.next, dirW, Bool.not_true, ite_true, (hw _ hi).2, hk, ← List.map_drop, List.flatMap_map]; rfl
    rw [e]
    refine T_dirW_not (fun a ha => F.grid.2 a (List.mem_append_left _ (List.mem_append_right _ ?_))) rev hx hz
    cases rev
    · obtain ⟨q, hq, hq'⟩ := List.mem_flatMap.1 (show a ∈ (v.kids.take t).flatMap Prod.fst from ha)
      exact List.mem_flatMap.2 ⟨q, List.mem_of_mem_take hq, hq'⟩
    · obtain ⟨q, hq, hq'⟩ := List.mem_flatMap.1 (show a ∈ (v.kids.drop _).flatMap Prod.fst from ha)
      exact List.mem_flatMap.2 ⟨q, List.mem_of_mem_drop hq, hq'⟩

/-- **`CanonOptStmt`.** -/
theorem canonOptStmt : CanonOptStmt := fun k A P β b p x hk hJ _ _ h => by
  have key : ∀ t, 1 ≤ t → t ≤ k → pathVal A t p = P t x (p t) := fun t h1 => by
    induction t, h1 using Nat.le_induction with
    | base =>
      intro h2
      rw [(hJ 1 le_rfl h2).unique (joins_one A) (h.low h2)]
      simp [pathVal, h.1]
    | succ t h1 ih =>
      intro h2
      rw [pathVal_succ, ih (by omega), joins_step (hJ t h1 (by omega)) (hJ (t + 1) (by omega) h2) (h.low h2),
        (h.2.2 t h1 h2).opt_eq]
  exact ⟨⟨h.isPath, key k hk le_rfl⟩, h.2.1.1.1, h.2.1.1.2, h.2.1.opt_eq.symm⟩

end RangeLIS.Corridor.Alg
