import RangeLIS.Short.VoteTotal

/-!
# Short proof, §12.5: **`lem_group_boxes`** (lem:group-boxes, without programs)

**Paper:** `lem:group-boxes`.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Pass

open RangeLIS.Curve
open RangeLIS.BelowHalf.Meet (Shape Mat Rising Boxed)

variable {τ : Type} {Γ : τ → Type} [Fintype τ] [∀ t, Fintype (Γ t)] {H : GroupStep τ Γ} {High : τ → Prop}

open Classical in
/-- What has happened since the save: the family has changed by `mF` patches through ordered families (`mF ≤ 3k`, (ii) of def:calculation), `T_f` by `kT`; `k` events, `con v t`: the event `v` concerns the marked term `t`; each leg changes by one patch for each of these events. -/
structure GroupStep.Changes (H : GroupStep τ Γ) (High : τ → Prop) (mF kT k D c e : ℕ) (M : ℕ → Mat) (A : ℕ → ℤ → ℤ → Prop) (con : Fin k → τ → Prop) : Prop where
  fam : PatchSeq (full H.G.i₀ H.G.i₁ H.G.h₀ H.G.h₁) mF M A
  first : M 0 = H.Go.F
  last : M mF = H.G.F
  scores : Curve.Path (full H.G.h₀ H.G.h₁ H.G.h₀ H.G.h₁) kT H.Go.T H.G.T
  tree : Tree H.P D c
  marked : ∀ t, ∃ v, con v t
  few : ∀ v, (Finset.univ.filter fun t => con v t).card ≤ e
  fst : ∀ t γ, High t → Curve.Path (full (H.P t).X₀ (H.P t).X₁ 1 (H.l t γ).W) (Finset.univ.filter fun v => con v t).card (H.lo t γ).fl (H.l t γ).fl
  snd : ∀ t γ, High t → Curve.Path (full 1 (H.l t γ).W (H.P t).C₀ (H.P t).C₁) (Finset.univ.filter fun v => con v t).card (H.lo t γ).sl (H.l t γ).sl

variable {mF kT k D c e : ℕ} {M : ℕ → Mat} {A : ℕ → ℤ → ℤ → Prop} {con : Fin k → τ → Prop}

/-- Flags of the helpers of the ordinary terms. -/
noncomputable def flagsT (L : List (Work τ Γ)) : ℕ := by classical exact L.countP fun w => decide (w.kind = .low ∧ w.ansT = none)
/-- Flags of the helper of the first legs of the layer `γ` of `t`; and of its second legs. -/
noncomputable def flagsA (L : List (Work τ Γ)) (t : τ) (γ : Γ t) : ℕ := by classical exact L.countP fun w => decide (w.kind = .high t ∧ ∃ j ∈ w.job t γ, j.ansA = none)
noncomputable def flagsC (L : List (Work τ Γ)) (t : τ) (γ : Γ t) : ℕ := by classical exact L.countP fun w => decide (w.kind = .high t ∧ ∃ j ∈ w.job t γ, j.ansC = none)

/-- "There are at most … marked terms." -/
theorem marked_card (C : H.Changes High mF kT k D c e M A con) : Fintype.card τ ≤ e * k := by
  classical
  have : (Finset.univ : Finset τ) ⊆ (Finset.univ : Finset (Fin k)).biUnion fun v => Finset.univ.filter fun t => con v t := fun t _ => by
    obtain ⟨v, hv⟩ := C.marked t
    exact Finset.mem_biUnion.2 ⟨v, Finset.mem_univ _, by simpa using hv⟩
  refine (Finset.card_le_card this).trans ((Finset.card_biUnion_le_card_mul _ _ e fun v _ => ?_).trans (by simp [mul_comm]))
  convert C.few v

/-- `ΔF^{f-1}` and `ΔF^f` in the whole group. -/
theorem group_masks (K : H.Ok High) (C : H.Changes High mF kT k D c e M A con) (hi : H.G.i₀ ≤ H.G.i₁) :
    ∃ n ≤ mF, ∃ ξ : ℤ, Masks (full H.G.i₀ H.G.i₁ H.G.h₀ H.G.h₁) n (fun i s => H.G.F i s - H.Go.F i s - ξ) ∧ Masks (full H.G.i₀ H.G.i₁ H.G.h₀ H.G.h₁) (n + kT) fun i z => H.G.val i z - H.Go.val i z - ξ := by
  classical
  obtain ⟨N, ξ, p, h⟩ := path_charge C.fam (b := ⟨H.G.i₀, H.G.i₁, H.G.h₀, H.G.h₁⟩) fun i j h => feas_full.2 h
  rw [C.first] at p; rw [C.last] at h
  have h : ∀ i x, (H.G.i₀ ≤ i ∧ i ≤ H.G.i₁) → (H.G.h₀ ≤ x ∧ x ≤ H.G.h₁) → H.G.F i x = N i x + ξ := fun i x a b => h i x ⟨a, b⟩
  obtain ⟨N₂, p₂, h₂⟩ := product_charge hi K.range K.range p h C.scores
  refine ⟨_, (Finset.card_filter_le _ _).trans (by simp), ξ, masks_of_path p h, ?_⟩
  rw [(old_ok K.old K.same).2.2]
  exact masks_of_path p₂ fun i s a _ => h₂ i s a

/-- The boxes that are neither cut nor in a marked high term. -/
theorem low_count (K : H.Ok High) (C : H.Changes High mF kT k D c e M A con) (hi : H.G.i₀ ≤ H.G.i₁) {L : List (Work τ Γ)} (g : ∀ w ∈ L, w.Good H High) (o : Ordered (L.map Work.B)) :
    L.countP (fun w => by classical exact decide (w.kind = .low ∧ w.out H = none)) ≤ flagsT L + 4 * (mF + kT) := by
  classical
  obtain ⟨n, hn, ξ, m1, m2⟩ := group_masks K C hi
  obtain ⟨P, P'⟩ := group_products K.old K.new K.same K.range
  have o' : Ordered (((L.filter fun w => decide (w.kind = .low)).map Work.item).map Item.box) := by
    rw [List.map_map]
    exact List.pairwise_map.2 ((List.pairwise_map.1 o).filter _)
  have r := refused_masks (X := axis H.G.i₀ H.G.i₁ H.G.h₀ H.G.h₁ H.G.h₀ H.G.h₁) m1 C.scores.masks m2 P P' o' fun I hI => by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hI
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hw
    exact (g w h1).item K (by simpa using h2)
  simp only [countP_map', List.countP_filter] at r
  have e1 : L.countP (fun w => decide (w.kind = .low ∧ w.out H = none)) ≤ L.countP fun w => w.item.accept.isNone && decide (w.kind = .low) := List.countP_mono_left fun w _ h => by
    simp only [decide_eq_true_eq] at h
    have h2 := h.2
    unfold Work.out at h2
    rw [h.1] at h2
    simp only at h2
    simp [h.1, h2]
  have e2 : L.countP (fun w => w.item.tF.isNone && decide (w.kind = .low)) = 0 := by simp [Work.item]
  have e3 : L.countP (fun w => w.item.tσ.isNone && decide (w.kind = .low)) = flagsT L := by
    unfold flagsT
    refine List.countP_congr fun w _ => ?_
    simp [Work.item, and_comm]
  omega

/-- The boxes that one layer refuses. -/
theorem vote_count (K : H.Ok High) (C : H.Changes High mF kT k D c e M A con) {L : List (Work τ Γ)} (g : ∀ w ∈ L, w.Good H High) (o : Ordered (L.map Work.B)) {t : τ} (γ : Γ t) {a b : ℤ} (N : NameHull (L.map Work.B) (H.P t).toTerm a b)
    (some : ∃ w ∈ L, w.kind = .high t) :
    L.countP (fun w => by classical exact decide (w.kind = .high t ∧ (w.job t γ).isSome ∧ w.vote H t γ = none)) ≤ flagsA L t γ + flagsC L t γ + 12 * charge mF con A H.P (fun _ => a) (fun _ => b) t := by
  classical
  obtain ⟨w₀, hw₀, k₀⟩ := some
  have S₀ := (g w₀ hw₀).setup K k₀
  obtain ⟨hi, -, -⟩ := (g w₀ hw₀).high t k₀
  have asks : ∀ w ∈ L, w.kind = .high t → a ≤ w.B.r₁ ∧ w.B.r₂ ≤ b := fun w hw hk => N.all _ (List.mem_map_of_mem hw) ((g w hw).setup K hk).ends
  have ab : a ≤ b := (asks w₀ hw₀ k₀).1.trans (S₀.ne.1.trans (asks w₀ hw₀ k₀).2)
  have na : H.G.i₀ ≤ a := by
    obtain ⟨q, hq, -, rfl⟩ := N.low
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hq
    exact (g w hw).names.1
  have nb : b ≤ H.G.i₁ := by
    obtain ⟨q, hq, -, rfl⟩ := N.high
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hq
    exact (g w hw).names.2
  have T := K.term t hi
  obtain ⟨N', ξ, p, h⟩ := path_charge C.fam (b := ⟨a, b, (H.P t).X₀, (H.P t).X₁⟩) fun i j h => feas_full.2 ⟨⟨na.trans h.1.1, h.1.2.trans nb⟩, T.x₀.trans h.2.1, h.2.2.trans T.x₁⟩
  rw [C.first] at p; rw [C.last] at h
  have mv : Moves (H.P t).toTerm a b _ _ H.Go.F H.G.F (H.lo t γ) (H.l t γ) := ⟨⟨N', ξ, p, fun i x u v => h i x ⟨u, v⟩⟩, C.fst t γ hi, C.snd t γ hi⟩
  let q : Work τ Γ → Bool := fun w => decide (w.kind = .high t ∧ (w.job t γ).isSome)
  let f : Work τ Γ → Case := fun w => ⟨w.B, w.x₁, w.x₂, w.ξ₁, (w.job t γ).getD ⟨0, 0, 0, 0, 0, 0, none, none⟩⟩
  have mem : ∀ r ∈ (L.filter q).map f, ∃ w ∈ L, w.kind = .high t ∧ (∃ j ∈ w.job t γ, f w = ⟨w.B, w.x₁, w.x₂, w.ξ₁, j⟩) ∧ f w = r := fun r hr => by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hr
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hw
    obtain ⟨h2, h3⟩ : w.kind = .high t ∧ (w.job t γ).isSome := by simpa [q] using h2
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 h3
    exact ⟨w, h1, h2, ⟨j, hj, by simp [f, hj]⟩, rfl⟩
  by_cases W1 : 1 ≤ (H.l t γ).W
  swap
  · refine (List.countP_eq_zero.2 fun w hw h => ?_).trans_le (Nat.zero_le _)
    obtain ⟨h1, h2, -⟩ : w.kind = .high t ∧ (w.job t γ).isSome ∧ w.vote H t γ = none := by simpa using h
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 h2
    have := (((g w hw).high t h1).2.2 γ j hj).rep₁.1.1; omega
  have r := layer_count (S₀.ends.1.trans (S₀.ne.2.trans S₀.ends.2)) (K.layO t γ hi) (K.layN t γ hi) (K.piv t γ hi) W1 ab
    ((old_ok K.old K.same).1.mono na nb T.x₀ T.x₁) (K.new.famF.mono na nb T.x₀ T.x₁) mv (L := (L.filter q).map f)
    (by rw [List.map_map]; exact List.pairwise_map.2 ((List.pairwise_map.1 o).filter _))
    (fun r hr => by obtain ⟨w, h1, h2, -, rfl⟩ := mem r hr; exact asks w h1 h2)
    (fun r hr => by obtain ⟨w, h1, h2, -, rfl⟩ := mem r hr; exact (g w h1).setup K h2)
    (fun r hr => by obtain ⟨w, h1, h2, ⟨j, hj, e⟩, rfl⟩ := mem r hr; rw [e]; exact ((g w h1).high t h2).2.2 γ j hj)
  simp only [countP_map', List.countP_filter] at r
  have e1 : L.countP (fun w => decide (w.kind = .high t ∧ (w.job t γ).isSome ∧ w.vote H t γ = none)) ≤ L.countP (fun w => ((f w).j.ret (H.P t).toTerm H.Go.F H.G.F (H.lo t γ) (H.l t γ) (f w).B (f w).x₁ (f w).x₂ (f w).ξ₁).isNone && q w) := List.countP_mono_left fun w _ h => by
    obtain ⟨h1, h2, h3⟩ : w.kind = .high t ∧ (w.job t γ).isSome ∧ w.vote H t γ = none := by simpa using h
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 h2
    simp only [Work.vote, hj, Option.bind_some] at h3
    simp [f, q, h1, hj, h3]
  have e2 : L.countP (fun w => (f w).j.ansA.isNone && q w) ≤ flagsA L t γ := List.countP_mono_left fun w _ h => by
    obtain ⟨h1, h2, h3⟩ : (f w).j.ansA = none ∧ w.kind = .high t ∧ (w.job t γ).isSome := by simpa [q] using h
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 h3
    simp only [f, hj, Option.getD_some] at h1
    simp [h2, hj, h1]
  have e3 : L.countP (fun w => (f w).j.ansC.isNone && q w) ≤ flagsC L t γ := List.countP_mono_left fun w _ h => by
    obtain ⟨h1, h2, h3⟩ : (f w).j.ansC = none ∧ w.kind = .high t ∧ (w.job t γ).isSome := by simpa [q] using h
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 h3
    simp only [f, hj, Option.getD_some] at h1
    simp [h2, hj, h1]
  unfold charge
  beta_reduce
  omega

end RangeLIS.Short.Pass
