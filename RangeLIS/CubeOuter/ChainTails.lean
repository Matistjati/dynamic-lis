module

public import RangeLIS.CubeOuter.ChainFront

/-!
# The chain of blocks: trees of tails, keys, cells

Proofs about the small programs of `ChainDefs.lean`, value and steps. `TailOk a y t`: the tree `t` holds the tails of the cells up to position `y`.
`readS_ok`: it reads the profile there. `moveS_ok`: after a change on an interval that is not empty, one insertion and one deletion make it right
again. `findS_ok`: binary search finds keys among all integers of `-B … B`. `pointsS_ok`: the points of a block, read from its cells.
`replay_ok'`: the tails after a block from those before it. One bound `10 * lg n` serves for reading and for finding.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter.O7

open WaveLIS DirectLIS CubeBlock RangeLIS RangeLIS.Steps
open RangeLIS.SqrtAlg (rankS replayS changeS rankS_eq)

/-! ### Boundaries -/

section Boundary

variable {N M k x : ℕ}

theorem bd_zero (N M : ℕ) : bd N M 0 = -1 := by unfold bd; push_cast; omega

theorem bd_step (N M k : ℕ) : bd N M k ≤ bd N M (k + 1) ∧ bd N M (k + 1) - bd N M k ≤ M := by
  unfold bd; push_cast; rw [add_one_mul]; generalize (k : ℤ) * M = y; omega

theorem bd_range (hM : 1 ≤ M) : -1 ≤ bd N M k ∧ bd N M k ≤ N := by
  unfold bd
  have : 0 ≤ (k : ℤ) * M := by positivity
  omega

theorem bd_last (hM : 1 ≤ M) : bd N M (N / M + 1) = N := by
  unfold bd
  have h := Nat.lt_mul_div_succ N (show 0 < M by omega)
  have : (N : ℤ) + 1 ≤ ((N / M + 1 : ℕ) : ℤ) * M := by rw [mul_comm]; exact_mod_cast h
  omega

theorem bd_mono {j : ℕ} (h : j ≤ k) : bd N M j ≤ bd N M k := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (bd_step N M _).1

/-- The block of a cell. -/
theorem bd_cell (hM : 1 ≤ M) (hx : x < N) : bd N M (x / M) < x ∧ (x : ℤ) ≤ bd N M (x / M + 1) := by
  unfold bd
  have h1 := Nat.div_mul_le_self x M
  have h2 := Nat.lt_mul_div_succ x (show 0 < M by omega)
  have h3 : ((x / M : ℕ) : ℤ) * M ≤ x := by exact_mod_cast h1
  have h4 : (x : ℤ) + 1 ≤ ((x / M + 1 : ℕ) : ℤ) * M := by rw [mul_comm]; exact_mod_cast h2
  omega

end Boundary

/-! ### Trees of tails -/

structure TailOk (a : Arr) (y : ℤ) (t : Ordnode ℤ) : Prop where
  valid : Ordnode.Valid t
  eq : tset t = tailsAt a y

variable {a a' : Arr} {y : ℤ} {t : Ordnode ℤ} {n : ℕ}

theorem TailOk.size (h : TailOk a y t) : Ordnode.size t ≤ a.length :=
  (SqrtIndel.size_le_of h.valid h.eq).trans (tailsAt_card a y)

theorem TailOk.congr (h : TailOk a y t) (e : front a y = front a' y) : TailOk a' y t := ⟨h.valid, h.eq.trans (tailsAt_eq e)⟩

theorem tailOk_nil (h : y < 0) : TailOk a y .nil := ⟨Ordnode.valid_nil, by rw [tset_nil, tailsAt, before_neg h]; rfl⟩

/-- The logarithm of `CostC.lean` in the unit of this file. -/
theorem log_le_lg {m : ℕ} (h : m ≤ n) : Nat.log 2 (m + 1) + 1 ≤ lg n :=
  Nat.succ_le_succ (Nat.log_mono_right (by omega))

theorem readS_ok (h : TailOk a y t) (hn : a.length ≤ n) : Reads (front a y) (readS t) (10 * lg n) := by
  intro i
  have h1 := rankC_cost i t
  have h2 := hgt_le_of_size h.valid h.size
  have h3 := log_le_lg hn
  simp only [readS, rankS_eq, val_bind, val_ofPair, val_pure, cost_bind, cost_tick, cost_ofPair, cost_pure, rankC_fst h.valid, h.eq, front_eq]
  exact ⟨trivial, by omega⟩

/-- The profile changes from `D` to `D'`, up if `add`, down otherwise. -/
def Change (add : Bool) (D D' : ℤ → ℤ) (o : Option Jump) : Prop := if add then Raised D D' o else Raised D' D o

theorem Change.moves {add : Bool} {x : ℤ} {I : Jump} (h : Change add (front a x) (front a' x) (some I)) :
    Moves (front a x) (front a' x) (if add then front a' x else front a x) I := by
  refine ⟨frontStmt a x, frontStmt a' x, ?_⟩
  cases add
  · exact Or.inr ⟨h, rfl⟩
  · exact Or.inl ⟨h, rfl⟩

theorem Change.same {add : Bool} {D D' : ℤ → ℤ} {o : Option Jump} (h : Change add D D' o) (e : ∀ I ∈ o, Jump.real I = false) : D = D' := by
  have hz : ∀ i, bump o i = 0 := by
    intro i
    unfold bump
    rw [ite_eq_right]
    rintro ⟨I, hI, h1, h2⟩
    have := e I hI
    unfold Jump.real at this
    split at this
    · exact absurd this (by simp)
    · rename_i b hb
      have := of_decide_eq_false this
      have := h2 b hb
      omega
  funext i
  cases add
  · have := h i; rw [hz] at this; omega
  · have := h i; rw [hz] at this; omega

theorem relPair_of_raised {lo hi : Arr} {I : Jump} (hr : Jump.real I = true) (h : Raised (front lo y) (front hi y) (some I)) :
    RelPair (tailsAt hi y) (tailsAt lo y) I.first (topOf I.stop) := by
  have top : ∀ i : ℤ, (i : WithTop ℤ) < topOf I.stop ↔ ∀ b ∈ I.stop, i < b := by
    intro i
    cases hs : I.stop with
    | none => simp [topOf]
    | some b => simp [topOf]
  refine relPair_of_card_filter ((top _).2 fun b hb => ?_) fun v => ?_
  · unfold Jump.real at hr
    rw [Option.mem_def] at hb
    rw [hb] at hr
    exact of_decide_eq_true hr
  · have := h v
    rw [front_eq, front_eq] at this
    have e : bump (some I) v = ((if I.first ≤ v ∧ (v : WithTop ℤ) < topOf I.stop then 1 else 0 : ℕ) : ℤ) := by
      have q : (∃ J ∈ some I, Jump.At J v) ↔ (I.first ≤ v ∧ (v : WithTop ℤ) < topOf I.stop) := by
        rw [top]; simp [Jump.At]
      unfold bump
      by_cases w : I.first ≤ v ∧ (v : WithTop ℤ) < topOf I.stop
      · rw [ite_eq_left w, ite_eq_left (q.2 w)]; rfl
      · rw [ite_eq_right w, ite_eq_right fun u => w (q.1 u)]; rfl
    rw [e] at this
    exact_mod_cast this

theorem moveS_ok {add : Bool} {I : Jump} (h : TailOk a y t) (hr : Jump.real I = true) (hc : Change add (front a y) (front a' y) (some I))
    (hn : a.length ≤ n) : TailOk a' y (moveS add I t).val ∧ (moveS add I t).cost ≤ 54 * lg n := by
  have h3 := log_le_lg hn
  have hE : SqrtIndel.changeE a.length ≤ 54 * lg n := by unfold SqrtIndel.changeE; omega
  cases add
  · obtain ⟨a1, a2, a3⟩ := SqrtIndel.changeS_spec (relPair_of_raised hr hc) true h.valid h.eq h.size
    exact ⟨⟨a1, a2⟩, a3.trans hE⟩
  · obtain ⟨a1, a2, a3⟩ := SqrtIndel.changeS_spec (relPair_of_raised hr hc) false h.valid h.eq h.size
    exact ⟨⟨a1, a2⟩, a3.trans hE⟩

/-! ### Keys -/

theorem findS_ok {B : ℕ} (hB : B ≤ n) : Finds (Finset.Icc (-(B : ℤ)) B) (findS B) (10 * lg n) := by
  intro p d q hd hp
  have mem : ∀ i : ℤ, -(B : ℤ) ≤ i → i ≤ B → i ∈ Finset.Icc (-(B : ℤ)) B := fun i h1 h2 => Finset.mem_Icc.2 ⟨h1, h2⟩
  have up : K3.Up (-(B : ℤ)) B d := fun i j h1 h2 h3 h4 =>
    (hd j (mem j (by omega) h3)).1.2 (hp i (mem i h1 (by omega)) j (mem j (by omega) h3) h2 ((hd i (mem i h1 (by omega))).1.1 h4))
  obtain ⟨r1, r2⟩ := K3.first_range d (show -(B : ℤ) ≤ (B : ℤ) + 1 by omega)
  have iff : ∀ i, -(B : ℤ) ≤ i → i ≤ B → (p i ↔ (K3.first (-(B : ℤ)) B d).val ≤ i) := fun i h1 h2 =>
    (hd i (mem i h1 h2)).1.symm.trans (K3.first_iff up h1 h2)
  constructor
  · have h1 := K3.first_cost_le (lo := -(B : ℤ)) (hi := B) (N := 2 * B) (by push_cast; omega) fun i h1 h2 => (hd i (mem i h1 h2)).2
    have h2 : lg (2 * B) ≤ lg 2 + lg n := (K3.lg_affine_le 2 0 B).trans (Nat.add_le_add_left (K3.lg_mono hB) _)
    have h3 : lg 2 = 3 := by decide
    have h4 := K3.two_le_lg n
    have h5 : (findS B d).cost = (K3.first (-(B : ℤ)) B d).cost := by simp [findS]
    rw [h5]
    calc _ ≤ lg (2 * B) * (q + 1) + 1 := h1
      _ ≤ (lg (2 * B) + 1) * (q + 1) := by rw [add_one_mul]; omega
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  · simp only [findS, val_bind, val_pure]
    by_cases h : (K3.first (-(B : ℤ)) B d).val ≤ B
    · rw [ite_eq_left h]
      refine ⟨mem _ r1 h, (iff _ r1 h).2 le_rfl, fun s hs hps => ?_⟩
      obtain ⟨s1, s2⟩ := Finset.mem_Icc.1 hs
      exact (iff s s1 s2).1 hps
    · rw [ite_eq_right h]
      intro s hs hps
      obtain ⟨s1, s2⟩ := Finset.mem_Icc.1 hs
      exact h (((iff s s1 s2).1 hps).trans s2)

/-! ### Cells -/

theorem pointsS_mem (A : Array (Option ℤ)) : ∀ (len lo : ℕ), Sorted (pointsS A lo len).val ∧ (pointsS A lo len).cost = len + 1 ∧
    ∀ z : Point, z ∈ (pointsS A lo len).val ↔ ∃ i : ℕ, lo ≤ i ∧ i < lo + len ∧ A.getD i none = some z.2 ∧ z.1 = i
  | 0, lo => ⟨.nil, rfl, fun z => ⟨fun h => absurd h (by simp [pointsS]), fun ⟨i, h1, h2, _⟩ => by omega⟩⟩
  | len + 1, lo => by
    obtain ⟨h1, h2, h3⟩ := pointsS_mem A len (lo + 1)
    have hc : (pointsS A lo (len + 1)).cost = len + 1 + 1 := by simp [pointsS, h2]; omega
    have key : ∀ z : Point, (∃ i : ℕ, lo ≤ i ∧ i < lo + (len + 1) ∧ A.getD i none = some z.2 ∧ z.1 = i) ↔
        (A.getD lo none = some z.2 ∧ z.1 = lo) ∨ z ∈ (pointsS A (lo + 1) len).val := by
      intro z
      rw [h3]
      constructor
      · rintro ⟨i, i1, i2, i3, i4⟩
        rcases i1.eq_or_lt with rfl | i1
        · exact Or.inl ⟨i3, i4⟩
        · exact Or.inr ⟨i, i1, by omega, i3, i4⟩
      · rintro (⟨i3, i4⟩ | ⟨i, i1, i2, i3, i4⟩)
        · exact ⟨lo, le_rfl, by omega, i3, i4⟩
        · exact ⟨i, by omega, by omega, i3, i4⟩
    cases hA : A.getD lo none with
    | none =>
      have e : (pointsS A lo (len + 1)).val = (pointsS A (lo + 1) len).val := by simp only [pointsS, val_bind, val_pure, hA]
      exact ⟨e ▸ h1, hc, fun z => by rw [key, e, hA]; simp⟩
    | some v =>
      have e : (pointsS A lo (len + 1)).val = ((lo : ℤ), v) :: (pointsS A (lo + 1) len).val := by simp only [pointsS, val_bind, val_pure, hA]
      refine ⟨e ▸ List.pairwise_cons.2 ⟨fun z hz => ?_, h1⟩, hc, fun z => ?_⟩
      · obtain ⟨i, i1, -, -, i4⟩ := (h3 z).1 hz
        change (lo : ℤ) < z.1
        omega
      · rw [key, e, hA, List.mem_cons]
        refine or_congr ⟨fun h => by subst h; exact ⟨rfl, rfl⟩, fun h => Prod.ext h.2 (Option.some_inj.1 h.1).symm⟩ Iff.rfl

/-- The points of block `k`. -/
theorem pointsS_ok (a : Arr) (M k : ℕ) : (pointsS a.toArray (k * M) M).val = strip a (bd a.length M k) (bd a.length M (k + 1)) ∧
    (pointsS a.toArray (k * M) M).cost = M + 1 := by
  obtain ⟨h1, h2, h3⟩ := pointsS_mem a.toArray M (k * M)
  refine ⟨sorted_ext h1 ((point_sorted a 0).filter _) fun z => ?_, h2⟩
  unfold strip
  rw [h3, List.mem_filter, mem_points, decide_eq_true_eq]
  unfold bd
  have e : ((k * M : ℕ) : ℤ) = (k : ℤ) * M := by push_cast; rfl
  have e' : ((k + 1 : ℕ) : ℤ) * M = (k : ℤ) * M + M := by push_cast; ring
  rw [e', ← e]
  generalize k * M = K
  constructor
  · rintro ⟨i, i1, i2, i3, i4⟩
    have hi : a[i]? = some (some z.2) := by
      rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray] at i3
      cases hq : a[i]? with
      | none => rw [hq] at i3; exact absurd i3 (by simp)
      | some u => rw [hq] at i3; exact congrArg some i3
    have := (List.getElem?_eq_some_iff.1 hi).1
    exact ⟨⟨i, hi, i4⟩, by omega⟩
  · rintro ⟨⟨i, hi, i4⟩, h⟩
    exact ⟨i, by omega, by omega, by simp [Array.getD_eq_getD_getElem?, hi], i4⟩

theorem strip_length {M k : ℕ} : (strip a (bd a.length M k) (bd a.length M (k + 1))).length ≤ M := by
  rw [← (pointsS_ok a M k).1]
  have : ∀ (len lo : ℕ), (pointsS a.toArray lo len).val.length ≤ len := by
    intro len
    induction len with
    | zero => intro lo; simp [pointsS]
    | succ len ih =>
      intro lo
      have := ih (lo + 1)
      simp only [pointsS, val_bind, val_pure]
      split
      · rw [List.length_cons]; omega
      · omega
  exact this _ _

/-- The tails after a block. -/
theorem replay_ok' {l r : ℤ} {M : ℕ} (h : TailOk a l t) (hlr : l ≤ r) (hM : (strip a l r).length ≤ M) (hn : a.length ≤ n) :
    TailOk a r (replayS ((strip a l r).map Prod.snd) t []).val.1 ∧
      (replayS ((strip a l r).map Prod.snd) t []).cost ≤ 84 * lg n * M + 1 := by
  have e := before_next a hlr
  obtain ⟨h1, h2, h3⟩ := SqrtIndel.replay_ok h.valid h.eq [] (vs := (strip a l r).map Prod.snd) (b := M) (N := a.length)
    (by rw [List.length_map]; exact hM) (by rw [← e]; exact tailsAt_card a r)
  refine ⟨⟨h1, by rw [h2, ← e]; rfl⟩, h3.trans ?_⟩
  have h4 := log_le_lg hn
  have h5 : 3 * (M + M * (3 * (3 * Nat.log 2 (a.length + 1) + 9))) = (27 * Nat.log 2 (a.length + 1) + 84) * M := by ring
  rw [h5]
  exact Nat.succ_le_succ (Nat.mul_le_mul_right _ (by omega))

end DynLIS.CubeOuter.O7
