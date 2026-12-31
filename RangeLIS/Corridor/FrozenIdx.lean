module

public import RangeLIS.Corridor.Contracts
public import RangeLIS.Corridor.FrozenKer
public import RangeLIS.Corridor.FrozenTree

/-!
# Corridors, static structures: candidates, and the trees of all versions

`Cand`: the array of candidates is sorted, starts with `0` and contains all heights of the two words. The score of a candidate
is then `T u x t + T v t y` in candidate numbers (`scoreF_eq`), it has the exchange property (`mono_score`), and one step of the
end raises it by one on one interval (`rise`). So all trees that `swVersions` makes are right (`swVersions_ok`).
-/

@[expose] public section

namespace RangeLIS.Corridor

open Steps SqrtAlg

/-- `T` depends only on which heights of the word lie in the window. -/
theorem T_congr {w : Word} {x x' z z' : ℕ} (hx : ∀ h ∈ w, h ≤ x ↔ h ≤ x') (hz : ∀ h ∈ w, h ≤ z ↔ h ≤ z') :
    T w x z = T w x' z' := by
  rw [T_unfold, T_unfold]
  congr 3
  refine List.filter_congr fun h hh => ?_
  have h1 := hx h hh
  have h2 := hz h hh
  rw [decide_eq_decide]
  omega

/-- The candidates `0, …, M` for the words `u`, `v`. -/
structure Cand (cs : Array ℕ) (M : ℕ) (u v : Word) : Prop where
  size : cs.size = M + 1
  zero : cs.getD 0 0 = 0
  mono : ∀ k k', k ≤ k' → k' ≤ M → cs.getD k 0 ≤ cs.getD k' 0
  left : ∀ h ∈ u, ∃ k ≤ M, cs.getD k 0 = h
  right : ∀ h ∈ v, ∃ k ≤ M, cs.getD k 0 = h

theorem cand_mk (u v : Word) :
    Cand (0 :: (msort (fun x y : ℕ => decide (x ≤ y)) (u ++ v).length (u ++ v)).1).toArray (u ++ v).length u v := by
  set L := (msort (fun x y : ℕ => decide (x ≤ y)) (u ++ v).length (u ++ v)).1 with hL
  have hp : L.Perm (u ++ v) := msort_perm _ _ _
  have hs : L.Pairwise (· ≤ ·) := msort_le_pairwise _ _ le_rfl
  have hs' : (0 :: L).Pairwise (· ≤ ·) := List.pairwise_cons.2 ⟨fun _ _ => Nat.zero_le _, hs⟩
  have hlen : (0 :: L).length = (u ++ v).length + 1 := by rw [List.length_cons, hp.length_eq]
  have hget : ∀ k (hk : k < (0 :: L).length), (0 :: L).toArray.getD k 0 = (0 :: L)[k] := fun k hk => by
    rw [getD_toList, List.getD_eq_getElem _ _ hk]
  have hmem : ∀ h ∈ u ++ v, ∃ k ≤ (u ++ v).length, (0 :: L).toArray.getD k 0 = h := fun h hh => by
    obtain ⟨k, hk, e⟩ := List.getElem_of_mem (List.mem_cons_of_mem 0 (hp.mem_iff.2 hh))
    exact ⟨k, by omega, by rw [hget k hk, e]⟩
  refine ⟨by simpa using hlen, rfl, fun k k' h1 h2 => ?_, fun h hh => hmem h (List.mem_append_left _ hh),
    fun h hh => hmem h (List.mem_append_right _ hh)⟩
  rw [hget k (by omega), hget k' (by omega)]
  rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.1 hs' k k' (by omega) (by omega) hlt

variable {cs : Array ℕ} {M : ℕ} {u v : Word}

theorem swRank_spec (h : Cand cs M u v) (x : ℕ) :
    (swRank cs x).val ≤ M ∧ ∀ k ≤ M, cs.getD k 0 ≤ x ↔ k ≤ (swRank cs x).val := by
  have hv : (swRank cs x).val = (bsearch (fun k => decide (x < cs.getD k 0)) 0 cs.size).1 - 1 := rfl
  have hsz := h.size
  obtain ⟨-, h2, h3, h4⟩ := bsearch_spec (fun k => decide (x < cs.getD k 0)) (Nat.zero_le cs.size)
    (fun k k' _ hk hk' hp => by
      simp only [decide_eq_true_eq] at hp ⊢
      exact lt_of_lt_of_le hp (h.mono k k' hk (by omega)))
  rw [hv]
  generalize (bsearch (fun k => decide (x < cs.getD k 0)) 0 cs.size).1 = b at *
  have hb : b ≠ 0 := fun h0 => by
    have := h3 (by omega)
    rw [h0, h.zero] at this
    simp at this
  refine ⟨by omega, fun k hk => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · by_contra hn
    have h5 := h3 (by omega)
    simp only [decide_eq_true_eq] at h5
    have := h.mono b k (by omega) hk
    omega
  · have := h4 k (Nat.zero_le _) (by omega)
    simpa using this

/-- No height lies strictly between two neighbouring candidates. -/
theorem Cand.rank_iff (h : Cand cs M u v) (x : ℕ) {a : ℕ} (ha : a ∈ u ∨ a ∈ v) :
    a ≤ x ↔ a ≤ cs.getD (swRank cs x).val 0 := by
  obtain ⟨h1, h2⟩ := swRank_spec h x
  obtain ⟨k, hk, rfl⟩ : ∃ k ≤ M, cs.getD k 0 = a := ha.elim (h.left a) (h.right a)
  constructor
  · exact fun hx => h.mono _ _ ((h2 k hk).1 hx) h1
  · exact fun hx => hx.trans ((h2 _ h1).2 le_rfl)

/-! ### The scores -/

theorem scoreF_eq (cs : Array ℕ) (u v : Word) (j i k : ℕ) :
    scoreF cs (kerBuild u).val (kerBuild v).val j i k =
      T u (cs.getD i 0) (cs.getD k 0) + T v (cs.getD k 0) (cs.getD j 0) := by
  simp only [scoreF, swScore, val_bind, val_pure, kerAt_val]

theorem mono_score (h : Cand cs M u v) (hu : IsTransfer (T u)) (j : ℕ) :
    Mono (scoreF cs (kerBuild u).val (kerBuild v).val j) M := by
  intro i i' k k' h1 h2 h3 h4
  simp only [scoreF_eq]
  have := hu.monge _ _ _ _ (h.mono i i' h1 (by omega)) (h.mono i' k h2 (by omega)) (h.mono k k' h3 h4)
  omega

theorem step_le_one (h : Cand cs M u v) (hv : IsTransfer (T v)) {j : ℕ} (hj : j + 1 ≤ M) (x : ℕ) :
    T v x (cs.getD (j + 1) 0) ≤ T v x (cs.getD j 0) + 1 := by
  rcases Nat.eq_or_lt_of_le (h.mono j (j + 1) (by omega) hj) with he | hlt
  · rw [he]; omega
  · have e : T v x (cs.getD j 0) = T v x (cs.getD (j + 1) 0 - 1) := by
      refine T_congr (fun _ _ => Iff.rfl) fun a ha => ⟨fun h1 => by omega, fun h1 => ?_⟩
      obtain ⟨k, hk, rfl⟩ := h.right a ha
      by_contra hn
      have h2 : ¬ k ≤ j := fun h3 => hn (h.mono k j h3 (by omega))
      have := h.mono (j + 1) k (by omega) hk
      omega
    have := (hv.right x (cs.getD (j + 1) 0 - 1)).2
    rw [Nat.sub_add_cancel (by omega)] at this
    rw [e]; exact this

theorem T_mono_end (hv : IsTransfer (T v)) (x : ℕ) {z z' : ℕ} (h : z ≤ z') : T v x z ≤ T v x z' :=
  monotone_nat_of_le_succ (f := fun z => T v x z) (fun z => (hv.right x z).1) h

/-- One step of the end raises the second part of the score by one, for the candidates from `s` to `j`. -/
theorem rise (h : Cand cs M u v) (hv : IsTransfer (T v)) {j : ℕ} (hj : j + 1 ≤ M) :
    (TreeAlg.searchS (swRise cs (kerBuild v).val j) 0 (j + 1)).val ≤ j + 1 ∧ ∀ k ≤ M,
      T v (cs.getD k 0) (cs.getD (j + 1) 0) = T v (cs.getD k 0) (cs.getD j 0) +
        if k < (TreeAlg.searchS (swRise cs (kerBuild v).val j) 0 (j + 1)).val then 0 else if k < j + 1 then 1 else 0 := by
  have hP : ∀ k, (swRise cs (kerBuild v).val j k).val =
      decide (T v (cs.getD k 0) (cs.getD j 0) < T v (cs.getD k 0) (cs.getD (j + 1) 0)) := fun k => by
    simp only [swRise, val_bind, val_pure, kerAt_val]
  rw [(TreeAlg.searchS_spec _ 0 (j + 1) ((Finset.range (j + 1)).sup fun i =>
      (swRise cs (kerBuild v).val j i).cost) (j + 1)
      (fun _ _ h => Finset.le_sup (f := fun i => (swRise cs (kerBuild v).val j i).cost)
        (Finset.mem_range.2 h)) (by omega)).1]
  have hmono : ∀ k k', 0 ≤ k → k ≤ k' → k' < j + 1 → (swRise cs (kerBuild v).val j k).val = true →
      (swRise cs (kerBuild v).val j k').val = true := fun k k' _ hk hk' hp => by
    simp only [hP, decide_eq_true_eq] at hp ⊢
    have := hv.monge _ _ _ _ (h.mono k k' hk (by omega)) (h.mono k' j (by omega) (by omega))
      (h.mono j (j + 1) (by omega) hj)
    omega
  obtain ⟨-, h2, h3, h4⟩ := bsearch_spec (fun k => (swRise cs (kerBuild v).val j k).val) (Nat.zero_le (j + 1)) hmono
  generalize (bsearch (fun k => (swRise cs (kerBuild v).val j k).val) 0 (j + 1)).1 = s at *
  refine ⟨h2, fun k hk => ?_⟩
  have hup := T_mono_end hv (cs.getD k 0) (h.mono j (j + 1) (by omega) hj)
  split_ifs with c1 c2
  · have := h4 k (Nat.zero_le _) c1
    simp only [hP, decide_eq_false_iff_not] at this
    omega
  · have := hmono s k (Nat.zero_le _) (by omega) c2 (h3 (by omega))
    simp only [hP, decide_eq_true_eq] at this
    have := step_le_one h hv hj (cs.getD k 0)
    omega
  · rw [hv.diag _ _ (h.mono (j + 1) k (by omega) hk), hv.diag _ _ (h.mono j k (by omega) hk)]
    rfl

/-! ### All versions -/

theorem swVersions_ok (h : Cand cs M u v) (hu : IsTransfer (T u)) (hv : IsTransfer (T v)) : ∀ (cnt j : ℕ) (t : SwTree),
    j + cnt ≤ M → SwOK (scoreF cs (kerBuild u).val (kerBuild v).val j) t 0 M →
    ∀ n < cnt, SwOK (scoreF cs (kerBuild u).val (kerBuild v).val (j + 1 + n))
      ((swVersions cs (kerBuild u).val (kerBuild v).val M cnt j t).val.getD n .leaf) 0 M
  | 0, _, _, _, _, n, hn => absurd hn (Nat.not_lt_zero n)
  | cnt + 1, j, t, hj, ht, n, hn => by
    obtain ⟨h1, h2⟩ := rise h hv (j := j) (by omega)
    have ht' := swRepair_ok (j' := j + 1) (s := (TreeAlg.searchS (swRise cs (kerBuild v).val j) 0 (j + 1)).val)
      (e := j + 1) (c₁ := 0) (c₂ := 1) (c₃ := 0) (mono_score h hu (j + 1))
      (fun i k hk => by rw [scoreF_eq, scoreF_eq, h2 k hk, add_assoc]) h1 t 0 M le_rfl ht
    simp only [swVersions, val_bind, val_pure]
    rcases n with _ | n
    · exact ht'
    · have := swVersions_ok h hu hv cnt (j + 1) _ (by omega) ht' n (by omega)
      rw [show j + 1 + (n + 1) = j + 1 + 1 + n by omega]
      exact this

end RangeLIS.Corridor
