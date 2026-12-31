module

public import RangeLIS.BelowHalf.CertDefs
public import RangeLIS.BelowHalf.PartCross

/-!
# Range LIS with both operations below `√n`, part 6: the layers

* **`layersS_spec`**: the counted program returns the longest chain `H` and, for each word `w`, the layer of rank `1 + w mod H`; multiple ones stay.
  `layersS_cost`: at most `(40 lg N + 5 |ws|) (m + 1)` steps.
* `layer_anti`, `layer_rising`: along a layer columns fall and heights grow. So no point of a layer is strictly southwest of another.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf

open Steps WaveLIS
open DynLIS.CubeOuter (lg)
open DynLIS.CubeBlock (rank)
open DynLIS.CubeBlock.K2 (rank_lt rank_ex rank_ge)
open DynLIS.CubeOuter.O2 (ranks oneLayer byKeyR ranks_val ranks_cost Keyed tails_nil oneLayer_val oneLayer_cost keyed_of byKey_trans byKey_total
  sublist_of_keyed msort_steps chain_le chain_ex)
open DynLIS.CubeBlock.K3 (two_le_lg)

variable {B H N : ℕ} {Z : List Point}

/-! ### Order in a layer -/

theorem mem_level {r : ℕ} {p : Point} : p ∈ level Z r ↔ p ∈ Z ∧ rank Z p = r := by simp [level]

theorem mem_layer {r : ℕ} {p : Point} : p ∈ layer B H Z r ↔ (level Z r).length * H ≤ B * Z.length ∧ p ∈ Z ∧ rank Z p = r := by
  unfold layer
  split_ifs with h
  · simp [h, mem_level]
  · simp [h]

theorem level_anti (hZ : Sorted Z) (r : ℕ) : (level Z r).reverse.Pairwise fun p q => q.1 < p.1 ∧ p.2 ≤ q.2 := by
  rw [List.pairwise_reverse]
  refine List.Pairwise.imp_of_mem (fun {p q} hp hq (h : p.1 < q.1) => ⟨h, ?_⟩) (hZ.filter _ : (level Z r).Pairwise _)
  have p1 := mem_level.1 hp
  have q1 := mem_level.1 hq
  by_contra hlt
  have := rank_lt hZ p1.1 (show p.1 < q.1 ∧ p.2 < q.2 from ⟨h, not_le.1 hlt⟩)
  omega

/-- Along a layer the columns fall and the heights do not. -/
theorem layer_anti (hZ : Sorted Z) (r : ℕ) : (layer B H Z r).Pairwise fun p q => q.1 < p.1 ∧ p.2 ≤ q.2 := by
  unfold layer
  split_ifs
  · exact level_anti hZ r
  · exact List.Pairwise.nil

theorem layer_rising (hZ : Sorted Z) (hd : (Z.map Prod.snd).Nodup) (r : ℕ) : (layer B H Z r).Pairwise fun p q => q.1 < p.1 ∧ p.2 < q.2 := by
  refine List.Pairwise.imp_of_mem (fun {p q} hp hq h => ⟨h.1, lt_of_le_of_ne h.2 fun e => ?_⟩) (layer_anti hZ r)
  have := List.inj_on_of_nodup_map hd (mem_layer.1 hp).2.1 (mem_layer.1 hq).2.1 e
  rw [this] at h; omega

theorem layer_keyed (hZ : Sorted Z) (r : ℕ) : Keyed (layer B H Z r) := by
  refine (layer_anti hZ r).imp fun {p q} h => ?_
  change p.2 < q.2 ∨ p.2 = q.2 ∧ q.1 < p.1
  omega

/-- No point of a layer is strictly southwest of another. -/
theorem layer_apart (hZ : Sorted Z) {r : ℕ} {p q : Point} (hp : p ∈ layer B H Z r) (hq : q ∈ layer B H Z r) (h1 : p.1 < q.1) (h2 : p.2 < q.2) : False := by
  have a := mem_layer.1 hp
  have b := mem_layer.1 hq
  have := rank_lt hZ a.2.1 ⟨h1, h2⟩
  omega

/-! ### Sizes -/

theorem layer_size (B H : ℕ) (Z : List Point) (r : ℕ) : (layer B H Z r).length * H ≤ B * Z.length := by
  unfold layer
  split_ifs with h
  · rwa [List.length_reverse]
  · simp

theorem layer_width {S : ℕ} (hB : 0 < B) (h : B * S ≤ H) (r : ℕ) : (layer B H Z r).length * S ≤ Z.length := by
  have h1 := layer_size B H Z r
  have h2 : B * ((layer B H Z r).length * S) ≤ B * Z.length := by
    calc _ = (layer B H Z r).length * (B * S) := by ring
      _ ≤ (layer B H Z r).length * H := Nat.mul_le_mul_left _ h
      _ ≤ _ := h1
  exact Nat.le_of_mul_le_mul_left h2 hB

/-! ### The program -/

theorem rank_le (hZ : Sorted Z) {p : Point} (hp : p ∈ Z) : 1 ≤ rank Z p ∧ rank Z p ≤ DynLIS.lis (Z.map Prod.snd) := by
  refine ⟨Nat.succ_le_succ (Nat.zero_le _), ?_⟩
  obtain ⟨C, hc, sub, e⟩ := rank_ex hZ p
  rw [← e]
  have := chain_le hZ (C := C ++ [p]) (List.pairwise_append.2 ⟨hc, List.pairwise_singleton _ _, fun a ha b hb => by
    rw [List.mem_singleton.1 hb]; exact (sub a ha).2⟩) fun a ha => by
      rcases List.mem_append.1 ha with ha | ha
      · exact (sub a ha).1
      · rw [List.mem_singleton.1 ha]; exact hp
  simpa using this

theorem rank_top (hZ : Sorted Z) (h : Z ≠ []) : ∃ p ∈ Z, rank Z p = DynLIS.lis (Z.map Prod.snd) := by
  obtain ⟨C, hc, sub, e⟩ := chain_ex hZ
  rcases List.eq_nil_or_concat' C with rfl | ⟨D, p, rfl⟩
  · obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil Z h
    have := rank_le hZ hp
    simp only [List.length_nil] at e
    omega
  · obtain ⟨hD, -, hy⟩ := List.pairwise_append.1 hc
    have hp := sub p (by simp)
    have := rank_ge (z := p) hZ hD fun a ha => ⟨sub a (by simp [ha]), hy a ha p (by simp)⟩
    rw [List.length_append, List.length_singleton] at e
    exact ⟨p, hp, le_antisymm (rank_le hZ hp).2 (by omega)⟩

theorem maxS_spec (rs : List (Point × ℕ)) : (∀ q ∈ rs, q.2 ≤ (maxS rs).val) ∧ ((maxS rs).val = 0 ∨ ∃ q ∈ rs, q.2 = (maxS rs).val) ∧
    (maxS rs).cost = rs.length + 1 := by
  induction rs with
  | nil => exact ⟨by simp, Or.inl rfl, rfl⟩
  | cons q rs ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    simp only [maxS, val_bind, val_pure, cost_bind, cost_tick, cost_pure, h3, List.length_cons]
    refine ⟨fun x hx => ?_, ?_, by omega⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact le_max_left _ _
      · exact (h1 x hx).trans (le_max_right _ _)
    · rcases le_total (maxS rs).val q.2 with h | h
      · exact Or.inr ⟨q, by simp, (max_eq_left h).symm⟩
      · rw [max_eq_right h]
        exact h2.imp id fun ⟨x, hx, e⟩ => ⟨x, by simp [hx], e⟩

theorem ranks_rank (hZ : Sorted Z) : (ranks .nil Z).val.map Prod.fst = Z ∧ ∀ q ∈ (ranks .nil Z).val, q.2 = rank Z q.1 := by
  obtain ⟨r1, r2⟩ := ranks_val Z [] .nil hZ tails_nil
  refine ⟨r1, fun q hq => ?_⟩
  have hm : q.1 ∈ Z := by rw [← r1]; exact List.mem_map_of_mem hq
  rw [r2 q hq, rank, List.nil_append]
  congr 3
  refine List.filter_congr fun z hz => decide_eq_decide.2 ⟨fun h => ⟨lt_of_le_of_ne h.1 fun e => ?_, h.2⟩, fun h => ⟨h.1.le, h.2⟩⟩
  have : z = q.1 := by
    rcases List.Pairwise.forall_of_forall_of_flip (R := fun a b : Point => a.1 = b.1 → a = b) (fun _ _ _ => rfl)
      (hZ.imp fun h e => absurd e h.ne) (hZ.imp fun h e => absurd e.symm h.ne) hz hm e with rfl
    rfl
  rw [this] at h; omega

/-- **The layers are right.** -/
theorem layersS_spec (hZ : Sorted Z) (ws : List ℕ) : (layersS B ws Z).val.1 = DynLIS.lis (Z.map Prod.snd) ∧
    (layersS B ws Z).val.2 = ws.map fun w => layer B (DynLIS.lis (Z.map Prod.snd)) Z (1 + w % DynLIS.lis (Z.map Prod.snd)) := by
  obtain ⟨r1, r2⟩ := ranks_rank hZ
  have hH : (maxS (ranks .nil Z).val).val = DynLIS.lis (Z.map Prod.snd) := by
    obtain ⟨m1, m2, -⟩ := maxS_spec (ranks .nil Z).val
    by_cases hz : Z = []
    · subst hz; rfl
    · obtain ⟨p, hp, e⟩ := rank_top hZ hz
      rw [← r1] at hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      refine le_antisymm ?_ (by rw [← e, ← r2 q hq]; exact m1 q hq)
      rcases m2 with h | ⟨x, hx, h⟩
      · rw [h]; exact Nat.zero_le _
      · rw [← h, r2 x hx]; exact (rank_le hZ (by rw [← r1]; exact List.mem_map_of_mem hx)).2
  simp only [layersS, val_bind, val_lenL, val_ofPair, val_traverseL, val_pure, hH]
  refine ⟨trivial, List.map_congr_left fun w _ => ?_⟩
  have nd : Z.Nodup := hZ.imp fun h e => h.ne (congrArg Prod.fst e)
  have perm := msort_perm byKeyR Z.length (ranks .nil Z).val
  have perm' := perm.map Prod.fst
  rw [r1] at perm'
  have keyed : Keyed ((msort byKeyR Z.length (ranks .nil Z).val).1.map Prod.fst) := by
    refine keyed_of (List.pairwise_map.mpr ?_) (perm'.nodup_iff.mpr nd)
    refine KP.msort_pairwise byKeyR (fun a b c => byKey_trans a.1 b.1 c.1) (fun a b => byKey_total a.1 b.1) _ _ ?_
    rw [← List.length_map (f := Prod.fst), r1]
  have o := oneLayer_val (c := B) (ℓ := DynLIS.lis (Z.map Prod.snd)) (m := Z.length) (x := 1 + w % DynLIS.lis (Z.map Prod.snd)) (f := rank Z) keyed
    fun q m => r2 q (perm.mem_iff.mp m)
  rw [List.toFinset_eq_of_perm _ _ perm'] at o
  have card : (Z.toFinset.filter fun z => rank Z z = 1 + w % DynLIS.lis (Z.map Prod.snd)).card = (level Z (1 + w % DynLIS.lis (Z.map Prod.snd))).length := by
    rw [level, ← List.toFinset_card_of_nodup (nd.filter _), List.toFinset_filter]
    simp
  have same : ∀ p, p ∈ (oneLayer (DynLIS.lis (Z.map Prod.snd)) B Z.length (msort byKeyR Z.length (ranks .nil Z).val).1 (1 + w % DynLIS.lis (Z.map Prod.snd))).val ↔
      p ∈ layer B (DynLIS.lis (Z.map Prod.snd)) Z (1 + w % DynLIS.lis (Z.map Prod.snd)) := fun p => by
    rw [o.2 p, mem_layer, card]
    split_ifs with h <;> simp [h]
  have k := layer_keyed (B := B) (H := DynLIS.lis (Z.map Prod.snd)) hZ (1 + w % DynLIS.lis (Z.map Prod.snd))
  exact (sublist_of_keyed k o.1 fun p hp => (same p).1 hp).antisymm (sublist_of_keyed o.1 k fun p hp => (same p).2 hp)

theorem layersS_cost (hN : Z.length ≤ N) (ws : List ℕ) : (layersS B ws Z).cost ≤ (40 * lg N + 5 * ws.length) * (Z.length + 1) := by
  have g := two_le_lg N
  have c1 := ranks_cost (N := N) Z [] .nil tails_nil (by simpa using hN)
  have l1 : (ranks .nil Z).val.length = Z.length := by
    have : ∀ (ps : List Point) (t : Ordnode ℤ), (ranks t ps).val.length = ps.length := by
      intro ps
      induction ps with
      | nil => intro t; rfl
      | cons p ps ih => intro t; simp [ranks, ih]
    exact this _ _
  have c2 := (maxS_spec (ranks .nil Z).val).2.2
  have c3 := msort_steps (N := N) byKeyR Z.length (ranks .nil Z).val (by rw [l1]; exact hN)
  have l2 : (msort byKeyR Z.length (ranks .nil Z).val).1.length = Z.length := by rw [msort_length, l1]
  have c4 := fun H => cost_traverseL_le (fun w => do tick; oneLayer H B Z.length (msort byKeyR Z.length (ranks .nil Z).val).1 (1 + w % H)) ws (3 * Z.length + 4)
    fun w _ => by
      have := oneLayer_cost H B Z.length (msort byKeyR Z.length (ranks .nil Z).val).1 (1 + w % H)
      rw [l2] at this
      simp only [cost_bind, cost_tick]; omega
  have c5 := c4 (maxS (ranks .nil Z).val).val
  rw [l1] at c2 c3
  simp only [layersS, cost_bind, cost_lenL, val_lenL, cost_ofPair, val_ofPair, cost_pure, c2]
  have e1 : (40 * lg N + 5 * ws.length) * (Z.length + 1) = 40 * (lg N * Z.length) + 40 * lg N + (5 * Z.length + 5) * ws.length := by ring
  have e2 : 27 * lg N * Z.length = 27 * (lg N * Z.length) := by ring
  have e3 : 4 * lg N * Z.length = 4 * (lg N * Z.length) := by ring
  have e4 : 2 * Z.length ≤ lg N * Z.length := Nat.mul_le_mul_right _ g
  have e5 : (3 * Z.length + 4 + 1) * ws.length ≤ (5 * Z.length + 5) * ws.length := Nat.mul_le_mul_right _ (by omega)
  rw [e2] at c1
  rw [e3] at c3
  rw [e1]
  omega

end RangeLIS.BelowHalf
