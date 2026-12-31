import RangeLIS.Short.QuerySteps

/-!
# lem:query: what a scan costs

**Paper:** `lem:query`: "The selectors do not change the bounds of lem:structure-time, lem:units."

* `sum_new`: a sum over all terms that are new is at most the sum over the names that the group reported.
* `points_le`: the weights of all terms are at most those that the group has paid since its birth.
* **`scan_new`**: the records of the new terms are paid by their weights; **`scan_all`**: all records, `≲ pivots + points/ℓ_*`.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Query

open Steps
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L)

variable {E : Env} {b ω K ℓ N : ℕ} {A : GMaker} {W : Truth} {r : Life} {k : ℕ}

theorem sum_new {f g h : ℕ → ℕ} {l new old : List ℕ} (nd : l.Nodup) (H : ∀ j ∈ l, (j ∈ new ∧ f j ≤ g j) ∨ (j ∈ old ∧ f j ≤ h j)) : (l.map f).sum ≤ (new.map g).sum + (old.map h).sum := by
  classical
  have e : (l.map f).sum = ∑ j ∈ l.toFinset, f j := (List.sum_toFinset f nd).symm
  have up : ∀ (m : List ℕ) (g : ℕ → ℕ), ∑ j ∈ m.toFinset, g j ≤ (m.map g).sum := fun m g => by
    induction m with
    | nil => simp
    | cons a m ih =>
      rw [List.toFinset_cons, List.map_cons, List.sum_cons]
      by_cases h : a ∈ m.toFinset
      · rw [Finset.insert_eq_of_mem h]; omega
      · rw [Finset.sum_insert h]; omega
  rw [e]
  refine le_trans ?_ (Nat.add_le_add (up new g) (up old h))
  calc _ ≤ ∑ j ∈ l.toFinset, ((if j ∈ new.toFinset then g j else 0) + if j ∈ old.toFinset then h j else 0) := by
        refine Finset.sum_le_sum fun j hj => ?_
        rcases H j (List.mem_toFinset.1 hj) with ⟨a, b⟩ | ⟨a, b⟩
        · rw [if_pos (List.mem_toFinset.2 a)]; omega
        · rw [if_pos (List.mem_toFinset.2 a)]; omega
    _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
        refine Nat.add_le_add (Finset.sum_le_sum_of_subset fun j hj => ?_) (Finset.sum_le_sum_of_subset fun j hj => ?_)
        · exact (Finset.mem_filter.1 hj).2
        · exact (Finset.mem_filter.1 hj).2

/-- The names of a view, and the pivots of all its terms. -/
def names (V : GView) : List ℕ := V.all.val
def sizeIn (V : GView) (j : ℕ) : ℕ := ((V.term j).val.map TermView.size).getD 0
/-- The price of the new terms of the command `k`. -/
def paid (A : GMaker) (r : Life) (k : ℕ) : ℕ := r.gbirth A + ∑ i ∈ Finset.range k, r.gprice A i

section
variable (H : Sight E b ω K ℓ A W r)
include H

theorem Sight.size_pos (hk : k ≤ r.cs.length) : ∀ j ∈ names (A.view (r.gplay A k)), 1 ≤ sizeIn (A.view (r.gplay A k)) j := fun j hj => by
  obtain ⟨κ, cφ, cρ, V⟩ := H.view hk
  obtain ⟨τ, h⟩ := Option.ne_none_iff_exists'.1 ((V.term j).2.1.1 hj)
  have := ((V.term j).2.2 τ h).size.1
  have : 1 ≤ τ.count := by unfold TermView.count; split <;> omega
  unfold sizeIn; rw [h]; simp only [Option.map_some, Option.getD_some]; omega

/-- **The weights of all terms are paid.** -/
theorem Sight.points_le : ∀ {k : ℕ}, k ≤ r.cs.length → ((names (A.view (r.gplay A k))).map (Life.weight (A.view (r.gplay A k)))).sum ≤ paid A r k
  | 0, _ => by unfold paid Life.gbirth names; simp only [Finset.range_zero, Finset.sum_empty]; omega
  | k + 1, hk => by
    have ih := Sight.points_le (k := k) (by omega)
    obtain ⟨c, hc⟩ : ∃ c, r.cs[k]? = some c := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨κ, cφ, cρ, V⟩ := H.view hk
    obtain ⟨κ', cφ', cρ', V'⟩ := H.view (k := k) (by omega)
    have key := sum_new (f := Life.weight (A.view (r.gplay A (k + 1)))) (g := Life.weight (A.view (r.gplay A (k + 1)))) (h := Life.weight (A.view (r.gplay A k)))
      (new := (A.act (r.gplay A k) c.1 c.2).val.2) (old := names (A.view (r.gplay A k))) V.all.1 fun j hj => by
        obtain ⟨τ, h⟩ := Option.ne_none_iff_exists'.1 ((V.term j).2.1.1 hj)
        rcases H.next hc h with ⟨-, m⟩ | ⟨τ₀, h3, h4⟩
        · exact Or.inl ⟨m, le_rfl⟩
        · refine Or.inr ⟨(V'.term j).2.1.2 (by rw [h3]; simp), ?_⟩
          obtain ⟨-, -, s1, s2, -⟩ := h4
          unfold Life.weight; rw [h, h3]; simp only [s1, s2, le_refl]
    have p : ((A.act (r.gplay A k) c.1 c.2).val.2.map (Life.weight (A.view (r.gplay A (k + 1))))).sum ≤ r.gprice A k := by
      rw [Life.gprice, hc]; exact Nat.le_add_left _ _
    unfold paid at ih ⊢
    rw [Finset.sum_range_succ]
    unfold names at ih key ⊢
    omega

/-- The price of a term of a scan. -/
theorem Sight.term_cost (hk : k ≤ r.cs.length) {j : ℕ} {τ : TermView} (e : ((A.view (r.gplay A k)).term j).val = some τ) (h : ∃ ls, τ.body = .high ls) :
    (laysT ℓ τ.box (layersOf (some τ))).cost + (2 * L W.n + 1) ≤ recC W.n ω * (τ.size + τ.points / ℓ) := by
  obtain ⟨ls, hb⟩ := h
  obtain ⟨κ, cφ, cρ, V⟩ := H.view hk
  rw [layers_high hb]
  exact (rec_new H.hW H.place H.hω H.hℓ ((V.term j).2.2 τ e) hb).2

/-- All names, at most `N` pivots. -/
theorem Sight.base (hk : k ≤ r.cs.length) (hN : ((names (A.view (r.gplay A k))).map (sizeIn (A.view (r.gplay A k)))).sum ≤ N) :
    (names (A.view (r.gplay A k))).length ≤ N ∧ (A.view (r.gplay A k)).all.cost ≤ ω * (1 + N) ∧ ∀ c, ((names (A.view (r.gplay A k))).map fun _ => c).sum ≤ c * N := by
  obtain ⟨κ, cφ, cρ, V⟩ := H.view hk
  have h1 : (names (A.view (r.gplay A k))).length ≤ N := by
    refine le_trans ?_ hN
    have := List.sum_le_sum (l := names (A.view (r.gplay A k))) (f := fun _ => 1) (g := sizeIn (A.view (r.gplay A k))) (H.size_pos hk)
    simpa using this
  refine ⟨h1, V.all.2.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left h1 1)), fun c => ?_⟩
  rw [List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_comm]
  exact Nat.mul_le_mul_left _ h1

/-- **All records.** -/
theorem Sight.scan_all (hk : k ≤ r.cs.length) (hN : ((names (A.view (r.gplay A k))).map (sizeIn (A.view (r.gplay A k)))).sum ≤ N) {V : GView} (hV : ∀ j, (V.term j).cost ≤ ω) (born : ℕ) (T : Dic Rec) :
    (scanT W.n ℓ born true V (A.view (r.gplay A k)) (A.view (r.gplay A k)).all.val T).cost ≤ (2 * ω + 1) * N + recC W.n ω * (N + paid A r k / ℓ) + 1 := by
  obtain ⟨κ, cφ, cρ, V'⟩ := H.view hk
  have c := scan_cost (n := W.n) (ℓ := ℓ) (born := born) (every := true) (ω := ω) (f := fun j => recC W.n ω * (sizeIn (A.view (r.gplay A k)) j + Life.weight (A.view (r.gplay A k)) j / ℓ)) hV (fun j => (V'.term j).1)
    (A.view (r.gplay A k)).all.val T fun j hj τ h1 h2 => by
      refine (H.term_cost hk h1 h2.1).trans (Nat.mul_le_mul_left _ (Nat.add_le_add ?_ (Nat.div_le_div_right ?_)))
      · unfold sizeIn; rw [h1]; exact le_rfl
      · unfold Life.weight; rw [h1]; exact Nat.le_add_left _ _
  refine c.trans (Nat.add_le_add_right ?_ 1)
  rw [List.sum_map_add]
  refine Nat.add_le_add ((H.base hk hN).2.2 _) ?_
  rw [List.sum_map_mul_left, List.sum_map_add]
  refine Nat.mul_le_mul_left _ (Nat.add_le_add hN ?_)
  refine le_trans ?_ (Nat.div_le_div_right (H.points_le hk))
  have sup : ∀ (l : List ℕ) (f : ℕ → ℕ), (l.map fun j => f j / ℓ).sum ≤ (l.map f).sum / ℓ := fun l f => by
    induction l with
    | nil => simp
    | cons a l ih => rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]; exact (Nat.add_le_add_left ih _).trans (Nat.add_div_le_add_div _ _ _)
  exact sup _ _

/-- **The records of the new terms.** -/
theorem Sight.scan_new {c : ℕ × Cmd} (hc : r.cs[k]? = some c) (hN : ((names (A.view (r.gplay A (k + 1)))).map (sizeIn (A.view (r.gplay A (k + 1))))).sum ≤ N) (born : ℕ) (T : Dic Rec) :
    (scanT W.n ℓ born false (A.view (r.gplay A k)) (A.view (r.gplay A (k + 1))) (A.view (r.gplay A (k + 1))).all.val T).cost ≤ (2 * ω + 1) * N + recC W.n ω * r.gprice A k + 1 := by
  classical
  have hk : k + 1 ≤ r.cs.length := (List.getElem?_eq_some_iff.1 hc).1
  obtain ⟨κ, cφ, cρ, V'⟩ := H.view hk
  obtain ⟨κ', cφ', cρ', V⟩ := H.view (k := k) (by omega)
  obtain ⟨new, hnew⟩ : ∃ new, new = (A.act (r.gplay A k) c.1 c.2).val.2 := ⟨_, rfl⟩
  have s := scan_cost (n := W.n) (ℓ := ℓ) (born := born) (every := false) (ω := ω) (f := fun j => if j ∈ new then recC W.n ω * Life.weight (A.view (r.gplay A (k + 1))) j else 0) (fun j => (V.term j).1) (fun j => (V'.term j).1)
    (A.view (r.gplay A (k + 1))).all.val T fun j hj τ h1 h2 => by
      have m : j ∈ new := by
        rcases H.next hc h1 with ⟨-, m⟩ | ⟨τ₀, h3, -⟩
        · rw [hnew]; exact m
        · rcases h2.2 with h | h
          · cases h
          · rw [h3] at h; cases h
      rw [if_pos m]
      refine (H.term_cost hk h1 h2.1).trans (Nat.mul_le_mul_left _ ?_)
      unfold Life.weight; rw [h1]; exact Nat.add_le_add_left (Nat.div_le_self _ _) _
  refine s.trans (Nat.add_le_add_right ?_ 1)
  rw [List.sum_map_add]
  refine Nat.add_le_add ((H.base hk hN).2.2 _) ?_
  have key := sum_new (f := fun j => if j ∈ new then recC W.n ω * Life.weight (A.view (r.gplay A (k + 1))) j else 0) (g := fun j => recC W.n ω * Life.weight (A.view (r.gplay A (k + 1))) j) (h := fun _ => 0)
    (new := new) (old := (A.view (r.gplay A (k + 1))).all.val) V'.all.1 fun j hj => by
      by_cases m : j ∈ new
      · exact Or.inl ⟨m, by rw [if_pos m]⟩
      · exact Or.inr ⟨hj, by rw [if_neg m]⟩
  refine key.trans ?_
  rw [List.sum_map_mul_left]
  have p : (new.map (Life.weight (A.view (r.gplay A (k + 1))))).sum ≤ r.gprice A k := by rw [Life.gprice, hc, hnew]; exact Nat.le_add_left _ _
  have z : ((A.view (r.gplay A (k + 1))).all.val.map fun _ => 0).sum = 0 := by simp
  rw [z]
  exact Nat.mul_le_mul_left _ p
end

end RangeLIS.Short.Query
