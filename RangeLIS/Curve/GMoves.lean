import RangeLIS.Curve.GMasks
import RangeLIS.Curve.GLow

/-!
# One group: sums over ordered questions

**Paper:** `lem:group-points`.

`vary_ordered`, `moves_le`: ordered questions see each part of a correction once.  `icc_sum`: the allowances of all terms.  `list_short`: a list of different ordered requests is as short as names and exits together.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.One

open RangeLIS.BelowHalf.Meet (Shape Mat Rising)
open RangeLIS.Curve.High (Legs sumL sumL_nil sumL_cons sumL_le sumL_const sumL_add sumL_congr sumL_map sumL_names sumL_filter)
open RangeLIS.Curve.Pass (Probe)

variable {σ τ α : Type}

/-- The parts of one variation. -/
theorem vary_ordered (g : ℤ → ℤ) (s t : α → ℤ) {hi : ℤ} : ∀ (Q : List α) (lo : ℤ), Q.Pairwise (fun q q' => t q ≤ s q') → (∀ q ∈ Q, lo ≤ s q ∧ s q ≤ t q ∧ t q ≤ hi) → (sumL Q fun q => vary g (s q) (t q)) ≤ vary g lo hi
  | [], _, _, _ => Nat.zero_le _
  | q :: Q, lo, h, b => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    obtain ⟨b1, b2, b3⟩ := b q List.mem_cons_self
    have i := vary_ordered g s t Q (t q) h2 fun q' h' => ⟨h1 q' h', (b q' (List.mem_cons_of_mem _ h')).2⟩
    rw [sumL_cons]
    calc _ ≤ vary g (s q) (t q) + vary g (t q) hi := Nat.add_le_add_left i _
      _ = vary g (s q) hi := vary_add b2 b3
      _ ≤ vary g lo hi := vary_mono b1 le_rfl

/-- **Ordered questions of many requests**, each in the interval `lo i … hi i` of its request. -/
theorem moves_le (g : ℤ → ℤ → ℤ) (lo hi : ℤ → ℤ) (i s t : α → ℤ) {b : ℕ} {Q : List α} (ord : Q.Pairwise fun q q' => i q = i q' → t q ≤ s q') (h : ∀ q ∈ Q, (0 ≤ i q ∧ i q < b) ∧ lo (i q) ≤ s q ∧ s q ≤ t q ∧ t q ≤ hi (i q)) :
    (sumL Q fun q => vary (g (i q)) (s q) (t q)) ≤ sumL (List.range b) fun m => vary (g m) (lo m) (hi m) := by
  rw [sumL_names (c := fun q => (i q).toNat) (v := List.range b) List.nodup_range fun q hq => List.mem_range.2 (by have := (h q hq).1; omega)]
  refine sumL_le fun m _ => ?_
  rw [← sumL_filter]
  have e : ∀ q ∈ Q.filter fun q => decide ((i q).toNat = m), q ∈ Q ∧ i q = m := fun q hq => by
    obtain ⟨a, b⟩ := List.mem_filter.1 hq
    have b := of_decide_eq_true b
    have := (h q a).1
    exact ⟨a, by omega⟩
  rw [sumL_congr (g := fun q => vary (g m) (s q) (t q)) fun q hq => by rw [(e q hq).2]]
  refine vary_ordered (g m) s t _ (lo m) ?_ fun q hq => ?_
  · exact ((List.Pairwise.and_mem.1 (ord.sublist List.filter_sublist)).imp fun {q q'} ⟨a, b, c⟩ => c (by rw [(e q a).2, (e q' b).2]))
  · have := (h q (e q hq).1).2
    rw [(e q hq).2] at this; exact this

/-- The sum over all numbers of terms. -/
theorem icc_sum (A : Array α) (f : α → ℕ) : (∑ c ∈ Finset.Icc 0 (A.size - 1), (A[c]?).elim 0 f) ≤ sumL A.toList f := by
  have key : ∀ l : List α, (∑ c ∈ Finset.range (l.length + 1), (l[c]?).elim 0 f) = sumL l f := fun l => by
    induction l with
    | nil => simp only [List.length_nil, List.getElem?_nil, Option.elim, Finset.sum_const_zero]; rfl
    | cons a l ih =>
      rw [List.length_cons, Finset.sum_range_succ', sumL_cons, Nat.add_comm]
      congr 1
  have e : ∀ c : ℕ, A[c]? = A.toList[c]? := fun c => by simp
  rw [← key A.toList]
  simp only [e]
  refine Finset.sum_le_sum_of_subset fun c hc => ?_
  rw [Finset.mem_Icc] at hc
  rw [Finset.mem_range, Array.length_toList]; omega

/-- A list on which `f` grows is short. -/
theorem chain_short (f : α → ℤ) {hi : ℤ} : ∀ (L : List α), L.IsChain (fun p p' => f p < f p') → (∀ p ∈ L, f p ≤ hi) → ∀ p ∈ L.head?, (L.length : ℤ) ≤ hi - f p + 1
  | [], _, _, _, h => by simp at h
  | [p], _, h, _, h' => by
    obtain rfl := Option.some.inj h'
    have := h p List.mem_cons_self
    simp; omega
  | p :: p' :: L, h, h1, _, h' => by
    obtain rfl := Option.some.inj h'
    obtain ⟨a, b⟩ := List.isChain_cons_cons.1 h
    have := chain_short f (p' :: L) b (fun q hq => h1 q (List.mem_cons_of_mem _ hq)) p' rfl
    rw [List.length_cons]; push_cast; omega

theorem chain_and {R T : α → α → Prop} : ∀ {L : List α}, L.IsChain R → L.IsChain T → L.IsChain fun a b => R a b ∧ T a b
  | [], _, _ => .nil
  | [_], _, _ => .singleton _
  | _ :: _ :: _, h, h' => by
    obtain ⟨a, b⟩ := List.isChain_cons_cons.1 h
    obtain ⟨a', b'⟩ := List.isChain_cons_cons.1 h'
    exact List.isChain_cons_cons.2 ⟨⟨a, a'⟩, chain_and b b'⟩

theorem list_short {Φ : Family} {M : Mat} {n k : ℕ} {L : List Probe} (hΦ : Φ.Good n k) (hL : Listed Φ M L) (ne : L.IsChain fun p p' => (p.i, p.j) ≠ (p'.i, p'.j)) : L.length ≤ 2 * n + 1 := by
  have rng : ∀ p ∈ L, (Φ.a ≤ p.i ∧ p.i ≤ Φ.n₁) ∧ Φ.d ≤ p.j ∧ p.j ≤ Φ.e := fun p hp => by
    have a := hL.asked p hp
    have b := hΦ.clip _ _ a.name.1 le_rfl a.name.2
    have := a.pair
    exact ⟨a.name, by omega, this.2⟩
  have up : L.IsChain fun p p' => p.i + p.j < p'.i + p'.j := by
    have o : L.IsChain fun p p' : Probe => p.i ≤ p'.i ∧ p.j ≤ p'.j := hL.order.isChain
    exact (chain_and o ne).imp fun p p' ⟨⟨h1, h2⟩, h3⟩ => by
      by_contra c
      exact h3 (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
  have small := hΦ.small
  cases L with
  | nil => simp
  | cons p L =>
    have := chain_short (fun p => p.i + p.j) (hi := Φ.n₁ + Φ.e) _ up (fun q hq => by have := rng q hq; omega) p rfl
    have := rng p List.mem_cons_self
    omega

end RangeLIS.Curve.One
