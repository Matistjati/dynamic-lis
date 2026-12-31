import RangeLIS.Machine.SafeAskSweep
import RangeLIS.Machine.SafeAskLeaf

/-!
# Word-size conditions of a query (10): a node, and all heights

`node_safe`: the three steps of the level of a node are safe under their contracts, if the operations of its children are. `opsSafe`: **the four operations of every height are safe** under their
contracts, with one bound for all heights. By induction on the height; the conditions `opsDoms` are those of the machine certificate (`TypeRec.lean`).
-/

set_option autoImplicit false

namespace RangeLIS.Machine

open Steps RangeLIS.Corridor RangeLIS.Corridor.Alg C.RangeLIS C.RangeLIS.Steps C.RangeLIS.Corridor C.RangeLIS.Corridor.Alg

variable {σ : Setting} {n c : ℕ} {B : Type} {S : B → Alg.View → Prop} {O : Ops B} {D : Doms B} {v : Alg.View} {rev : Bool}

/-! ### The snapshot path -/

/-- Every child stands for something. -/
theorem kid_mem {b : Node B} (N : NodeIs n S b v) (rev : Bool) : ∀ k ∈ (kidsD b rev).val, ∃ u, S k u := fun k hk => by
  obtain ⟨t, h, rfl⟩ := List.mem_iff_getElem.1 hk
  obtain ⟨u, hu, -⟩ := (V4.kidsAre kidsStmt N rev).2 t h
  exact ⟨u, hu⟩

theorem oldGo_safe (H : OpsSafe n c S O D) (rev : Bool) (x z : ℕ) {cs : List B} (h : ∀ k ∈ cs, ∃ u, S k u) :
    oldGo.Safe σ B O n rev x z cs D.join D.screen D.points D.profiles := by
  refine ⟨fun _ _ _ _ cs => ∀ k ∈ cs, ∃ u, S k u, h, fun _ _ _ _ cs h => ⟨?_, ?_⟩⟩
  · rintro k cs rfl; exact fun k hk => h k (List.mem_cons_of_mem _ hk)
  · rintro k cs rfl _ rfl _ rfl
    obtain ⟨u, hu⟩ := h k List.mem_cons_self
    exact H.join k u hu _ _ _ _ _

theorem nodeOld_safe (hB : Ample σ n c) (H : OpsSafe n c S O D) {b : Node B} (N : NodeIs n S b v) {a : Ask} (h1 : AskOK n b rev a) (h2 : Light n a.job.runs) :
    nodeOld.Safe σ B O n b rev a D.join D.screen D.points D.profiles := by
  refine ⟨top_safe (frame_selGood N.1 rev) hB (ask_small' h1 h2).1 _, ?_⟩
  rintro _ rfl _ rfl
  refine oldGo_safe H rev _ _ fun k hk => kid_mem N rev k ?_
  generalize (kidsD b rev).val = l at hk ⊢
  rcases l with _ | ⟨k', l⟩
  · exact absurd hk List.not_mem_nil
  · exact List.mem_cons_of_mem _ hk

/-! ### Certificates -/

theorem certGo_safe (H : OpsSafe n c S O D) {cs : List B} (h : ∀ k ∈ cs, ∃ u, S k u) {ts : List ((List ℕ × List ℕ) × Bool)} (ht : V5.PairsK n cs.length (ts.map Prod.fst))
    (hc : (certGo O rev cs ts).cost ≤ c) : certGo.Safe σ B O rev cs ts D.join D.screen D.points D.profiles := by
  refine ⟨fun rev' cs ts => rev' = rev ∧ (∀ k ∈ cs, ∃ u, S k u) ∧ V5.PairsK n cs.length (ts.map Prod.fst) ∧ (certGo O rev cs ts).cost ≤ c, ⟨rfl, h, ht, hc⟩, ?_⟩
  clear h ht hc
  rintro rev' cs ts ⟨rfl, h, ht, hc⟩
  refine ⟨fun _ => mapL_safe σ fun _ _ => trivial, ?_, ?_, ?_, ?_⟩ <;> rintro k cs rfl
  all_goals
    have hb := ht.boxes
    rw [List.map_map] at hb
    simp only [certGo, cost_bind, cost_tick, val_mapL] at hc
  · exact mapL_safe σ fun _ _ => trivial
  · rintro _ rfl
    obtain ⟨u, hu⟩ := h k List.mem_cons_self
    exact H.screen k u hu _ _ hb.1 hb.2 (by rw [val_mapL]; omega)
  · intros; exact mapL_safe σ fun _ _ => trivial
  · rintro _ rfl _ rfl _ rfl _ rfl
    refine ⟨rfl, fun k hk => h k (List.mem_cons_of_mem _ hk), ?_, by simp only [val_mapL]; omega⟩
    have := ht.next (O.screen k rev' (ts.map fun t => boxOf t.1)).val
    simp only [val_mapL, V5.zipL_val]
    exact this

theorem nodeCerts_safe (H : OpsSafe n c S O D) {b : Node B} (N : NodeIs n S b v) {ps : List (List ℕ × List ℕ)} (h1 : ∀ p ∈ ps, PairOK n v p)
    (h2 : ps.Pairwise fun p p' => ∀ t ≤ v.k, bdF p.2 t ≤ bdF p'.1 t) (hc : (nodeCerts O b rev ps).cost ≤ c) :
    nodeCerts.Safe σ B O b rev ps D.join D.screen D.points D.profiles := by
  refine ⟨mapL_safe σ fun _ _ => trivial, ?_⟩
  rintro _ rfl _ rfl
  simp only [nodeCerts, cost_bind, cost_tick] at hc
  refine certGo_safe H (kid_mem N rev) ?_ (by omega)
  rw [val_mapL, V5.map_fst_flag, (V4.kidsAre kidsStmt N rev).1]
  exact ⟨h1, h2⟩

/-- **A node is safe** if the operations of its children are. -/
theorem node_safe (hB : Ample σ n c) (G : OpsGood n S O) (H : OpsSafe n c S O D) :
    LvlSafe n c (NodeIs n S) (lvlNode O n) (nodeSweepD σ n O D) (nodeOldD σ n O D) (nodeCertsD σ O D) :=
  ⟨fun _ _ N _ _ h1 h2 hc _ _ => nodeSweep_safe hB G H N h1 h2 hc, fun _ _ N _ _ h1 h2 _ _ _ => nodeOld_safe hB H N h1 h2, fun _ _ N _ _ h1 h2 hc _ _ => nodeCerts_safe H N h1 h2 hc⟩

/-! ### All heights -/

theorem lvlNode_safe (hB : Ample σ n c) (j : ℕ) (H : OpsSafe n c (Is n j) (ops n j) (opsDoms σ n j)) :
    LvlSafe n c (Is n (j + 1)) (lvlNode (ops n j) n) (nodeSweepD σ n (ops n j) (opsDoms σ n j)) (nodeOldD σ n (ops n j) (opsDoms σ n j)) (nodeCertsD σ (ops n j) (opsDoms σ n j)) :=
  node_safe hB (opsStmt n j) H

/-- **The operations of every height are safe** under their contracts. -/
theorem opsSafe (hB : Ample σ n c) : ∀ j, OpsSafe n c (Is n j) (ops n j) (opsDoms σ n j)
  | 0 => by
    have H : LvlSafe n c (Is n 0) (lvlLeaf n) (leafSweepD σ n) (leafOldD σ) (leafCertsD σ) := by
      have h := leaf_safe (σ := σ) hB
      exact ⟨fun b v hb rev ms h1 h2 h3 _ _ => h.sweep b v hb rev ms h1 h2 h3, fun b v hb rev a h1 h2 h3 _ _ => h.old b v hb rev a h1 h2 h3,
        fun b v hb rev ps h1 h2 h3 _ _ => h.certs b v hb rev ps h1 h2 h3⟩
    have hS : ScreenGood n (Is n 0) leafScreen := (opsStmt n 0).screen
    have hs : ScreenSafe n c (Is n 0) leafScreen (leafScreenD σ) := fun b v hb rev qs h1 h2 h3 _ _ => leafScreen_safe hB b v hb rev qs h1 h2 h3
    exact ⟨fun b v hb rev x y lo hi => (frame_selGood (is_frame hb) rev).ask hB _ _ _ _, leafScreen_safe hB,
      fun b v hb rev qs h1 h2 h3 hc => pointsWith_safe hB (leaf_level n) H hS hs hb h1 h2 h3 hc,
      fun b v hb rev qs h1 h2 h3 hc => profilesWith_safe hB (leaf_level n) H hS hs hb h1 h2 h3 hc⟩
  | j + 1 => by
    have H := lvlNode_safe hB j (opsSafe hB j)
    have hS : ScreenGood n (Is n (j + 1)) (nodeScreen (lvlNode (ops n j) n)) := (opsStmt n (j + 1)).screen
    have ns := nodeScreen_safe hB (node_level n j) H
    have hs : ScreenSafe n c (Is n (j + 1)) (nodeScreen (lvlNode (ops n j) n)) (nodeScreenD σ n (ops n j) (opsDoms σ n j)) :=
      fun b v hb rev qs h1 h2 h3 _ _ => ns b v hb rev qs h1 h2 h3
    exact ⟨fun b v hb rev x y lo hi => (frame_selGood (is_frame hb) rev).ask hB _ _ _ _, ns,
      fun b v hb rev qs h1 h2 h3 hc => pointsWith_safe hB (node_level n j) H hS hs hb h1 h2 h3 hc,
      fun b v hb rev qs h1 h2 h3 hc => profilesWith_safe hB (node_level n j) H hS hs hb h1 h2 h3 hc⟩

end RangeLIS.Machine
