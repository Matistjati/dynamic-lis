module

public import RangeLIS.CubeOuter.CutDefs
public import RangeLIS.CubeOuter.CutLink
public import RangeLIS.CubeBlock.StoreUnit
public import RangeLIS.SqrtAlgTree
public import RangeLIS.ProductIndex

/-!
# Tails and keys

`Tails t L`: the search tree `t` holds the tails of the list `L`. One patience step appends a number (`Tails.push`), the size is the length of the
longest increasing subsequence, and the number of tails `≤ u` is the one among the numbers `≤ u`. Steps: `O(lg N)` for lists of at most `N` numbers.

`Keyed K`: the points are sorted by `(value, −position)`. The longest chain of a set of points is the longest increasing subsequence of the values by
position, and also that of the positions by key (`lis_keys`); so heights of slices are read off the keys (`slice_keys`).
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter.O2

open WaveLIS DirectLIS RangeLIS RangeLIS.Steps RangeLIS.SqrtAlg
open CubeBlock.K3 (two_le_lg lg_mono lt_two_pow_lg)

variable {t : Ordnode ℤ} {L : List ℤ} {z : ℤ} {N : ℕ}

/-! ### Tails -/

structure Tails (t : Ordnode ℤ) (L : List ℤ) : Prop where
  valid : Ordnode.Valid t
  eq : tset t = patience L

theorem tails_nil : Tails .nil [] := ⟨Ordnode.valid_nil, rfl⟩

theorem push_val (h : Ordnode.Valid t) (z : ℤ) : Ordnode.Valid (push z t).val ∧ tset (push z t).val = phi z (tset t) := by
  have s : (succS z t ⊤).val = succ (tset t) z := by rw [succS_eq, val_ofPair, succC_eq h]
  have ins (t : Ordnode ℤ) : (insertS z t).val = Ordnode.insert z t := by rw [insertS_eq, val_ofPair, insertC_fst]
  unfold push
  simp only [val_bind]
  cases e : (succS z t ⊤).val with
  | top =>
    rw [s] at e
    dsimp only
    rw [ins]
    refine ⟨Ordnode.insert.valid z h, ?_⟩
    rw [tset_insert h, phi, e]
    congr 1
    exact (Finset.filter_true_of_mem fun x _ => WithTop.coe_ne_top).symm
  | coe x =>
    rw [s] at e
    have er : (eraseS x t).val = Ordnode.erase x t := by rw [(eraseS_spec x t).1, eraseC_fst]
    have hv := Ordnode.erase.valid x h
    simp only [val_bind, er, ins]
    refine ⟨Ordnode.insert.valid z hv, ?_⟩
    rw [tset_insert hv, tset_erase h, phi, e]
    congr 1
    ext y
    simp only [Finset.mem_erase, Finset.mem_filter, ne_eq, WithTop.coe_inj]
    tauto

theorem Tails.push (h : Tails t L) (z : ℤ) : Tails (O2.push z t).val (L ++ [z]) := by
  obtain ⟨a, b⟩ := push_val h.valid z
  exact ⟨a, by rw [b, h.eq, patience_append_singleton]⟩

theorem Tails.size (h : Tails t L) : Ordnode.size t = lis L := by rw [size_eq_card h.valid, h.eq, lis_eq_card_patience]

theorem Tails.rank (h : Tails t L) (u : ℤ) : (rankS u t).val = lis (L.filter (· ≤ u)) := by
  rw [rankS_eq, val_ofPair, rankC_fst h.valid, h.eq]
  exact (profile_eq_card_patience L u).symm

theorem hgt_le (h : Ordnode.Valid t) (s : Ordnode.size t ≤ N) : hgt t + 1 ≤ 6 * lg N := by
  have h1 := hgt_le_of_size h s
  have h2 : Nat.log 2 (N + 1) ≤ Nat.log 2 (N + 2) := Nat.log_mono_right (by omega)
  have h3 := two_le_lg N
  unfold lg at *
  omega

theorem Tails.push_cost (h : Tails t L) (le : L.length ≤ N) (z : ℤ) : (O2.push z t).cost ≤ 20 * lg N := by
  have s : Ordnode.size t ≤ N := by rw [h.size]; exact (lis_le_length L).trans le
  have h0 := two_le_lg N
  have h1 := hgt_le h.valid s
  have h2 := succC_cost z t ⊤
  unfold O2.push
  simp only [cost_bind, cost_tick]
  have e1 : (succS z t ⊤).cost ≤ 6 * lg N := by rw [succS_eq, cost_ofPair]; omega
  have ins (t : Ordnode ℤ) : (insertS z t).cost ≤ hgt t + 1 := by rw [insertS_eq, cost_ofPair]; exact insertC_cost z t
  cases (succS z t ⊤).val with
  | top =>
    have := ins t
    dsimp only
    omega
  | coe x =>
    have e2 := (eraseS_spec x t).2
    have e3 := eraseC_cost x t
    have hv := Ordnode.erase.valid x h.valid
    have er : (eraseS x t).val = Ordnode.erase x t := by rw [(eraseS_spec x t).1, eraseC_fst]
    have e4 := hgt_le (N := N) hv (by
      rw [size_eq_card hv, tset_erase h.valid]
      exact (Finset.card_erase_le).trans (by rw [← size_eq_card h.valid]; exact s))
    have e5 := ins (Ordnode.erase x t)
    simp only [cost_bind, er]
    omega

theorem Tails.rank_cost (h : Tails t L) (le : L.length ≤ N) (u : ℤ) : (rankS u t).cost ≤ 6 * lg N := by
  have s : Ordnode.size t ≤ N := by rw [h.size]; exact (lis_le_length L).trans le
  have h1 := hgt_le h.valid s
  have h2 := rankC_cost u t
  rw [rankS_eq, cost_ofPair]
  omega

/-! ### Keys -/

def KeyLt (p q : Point) : Prop := p.2 < q.2 ∨ p.2 = q.2 ∧ q.1 < p.1

abbrev Keyed (K : List Point) : Prop := K.Pairwise KeyLt

variable {K C X S : List Point}

theorem keyLt_asymm {p q : Point} (h : KeyLt p q) (h' : KeyLt q p) : False := by unfold KeyLt at *; omega

theorem keyed_nodup (h : Keyed K) : K.Nodup := h.imp fun h e => by subst e; exact keyLt_asymm h h

theorem sublist_of_keyed (hK : Keyed K) (hC : Keyed C) (sub : ∀ z ∈ C, z ∈ K) : C.Sublist K := by
  have : K.filter (fun z => decide (z ∈ C)) = C := by
    refine List.Perm.eq_of_pairwise (le := KeyLt) (fun a b _ _ h h' => (keyLt_asymm h h').elim) (hK.filter _) hC ?_
    refine (List.perm_ext_iff_of_nodup ((keyed_nodup hK).filter _) (keyed_nodup hC)).mpr fun z => ?_
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨sub z h, h⟩⟩
  rw [← this]
  exact List.filter_sublist

/-- **Chains by position and by key.** -/
theorem lis_keys (hK : Keyed K) (hX : Sorted X) (mem : ∀ z, z ∈ K ↔ z ∈ X) : lis (K.map Prod.fst) = lis (X.map Prod.snd) := by
  apply le_antisymm
  · obtain ⟨s, hs, hinc, hlen⟩ := exists_lis (K.map Prod.fst)
    obtain ⟨C, hC, rfl⟩ := List.sublist_map_iff.1 hs
    rw [← hlen, List.length_map]
    refine chain_le hX ?_ fun z m => (mem z).mp (hC.subset m)
    refine ((hK.sublist hC).and (List.pairwise_map.mp hinc)).imp fun {p q} h => ⟨h.2, ?_⟩
    have := h.1
    unfold KeyLt at this
    have := h.2
    omega
  · obtain ⟨C, hc, sub, e⟩ := chain_ex hX
    rw [← e]
    have s := sublist_of_keyed hK (hc.imp fun h => Or.inl h.2) fun z m => (mem z).mpr (sub z m)
    simpa using le_lis (s.map Prod.fst) (hc.map Prod.fst fun _ _ h => h.1)

/-- The height of a slice, from the keys of the strip. -/
theorem slice_keys {l r : ℤ} (hK : Keyed K) (hS : Sorted S) (mem : ∀ z, z ∈ K ↔ z ∈ S) (inside : ∀ z ∈ S, l < z.1 ∧ z.1 ≤ r) (a b : ℤ) :
    slice S l r a b = lis ((K.filter fun z => decide (a < z.2 ∧ z.2 ≤ b)).map Prod.fst) := by
  unfold slice height score
  rw [Int.toNat_natCast]
  refine (lis_keys (hK.filter _) (hS.filter _) fun z => ?_).symm
  simp only [List.mem_filter, WaveLIS.interior, decide_eq_true_eq, mem z]
  constructor
  · rintro ⟨m, h⟩; have := inside z m; exact ⟨m, this.1, h.1, this.2, h.2⟩
  · rintro ⟨m, h⟩; exact ⟨m, h.2.1, h.2.2.2⟩

theorem keyed_of (h : K.Pairwise fun p q => byKey p q = true) (nd : K.Nodup) : Keyed K := by
  refine (h.and nd).imp fun {p q} h => ?_
  have h1 := of_decide_eq_true h.1
  have h2 : ¬ (p.1 = q.1 ∧ p.2 = q.2) := fun e => h.2 (Prod.ext e.1 e.2)
  unfold KeyLt
  omega

theorem byKey_trans (a b c : Point) : byKey a b = true → byKey b c = true → byKey a c = true := by simp only [byKey, decide_eq_true_eq]; omega

theorem byKey_total (a b : Point) : (byKey a b || byKey b a) = true := by simp only [byKey, Bool.or_eq_true, decide_eq_true_eq]; omega

/-- Sorting by key. -/
theorem sort_keyed {n : ℕ} (hS : S.Nodup) (fuel : S.length ≤ n) : Keyed (msort byKey n S).1 :=
  keyed_of (KP.msort_pairwise byKey byKey_trans byKey_total n S fuel) ((msort_perm byKey n S).nodup_iff.mpr hS)

theorem msort_steps {α : Type} (le : α → α → Bool) (n : ℕ) (l : List α) (h : l.length ≤ N) : (msort le n l).2 ≤ 4 * lg N * l.length + 1 := by
  have := msort_cost le n (lg N) l (h.trans (by have := lt_two_pow_lg N; omega))
  calc _ ≤ _ := this
    _ = _ := by ring

end DynLIS.CubeOuter.O2
