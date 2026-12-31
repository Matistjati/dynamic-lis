module

public import RangeLIS.Corridor.AlgSpec
public import RangeLIS.TreeAlgNodeSide

/-!
# Lists of runs, the binary search, and `monoRuns`

* `Covers.*`: the runs of a cover are nonempty, ordered and inside; `runAt` inside a run; two covers one behind the other.
* `Part rs f lo hi`: `rs` are the runs of `f` on `lo ≤ x < hi`; no run if `lo = hi`. Parts can be joined (`Part.append`).
* `searchS_cut`: a binary search for a test that stays true once it is true splits the interval.
* `length_le_breaks`: runs with different neighbours are at most one more than the breaks. `monoRuns_part`: the runs of a
  monotone function, and how many (`monoRuns_chain`: neighbours differ).
-/

@[expose] public section

namespace RangeLIS.Corridor.Alg.V9

open Steps

/-! ### Covers -/

theorem runAt_le {r : Run} {l : List Run} {x : ℕ} (h : x ≤ r.hi) : runAt (r :: l) x = r.val := by simp [runAt, h]

theorem runAt_gt {r : Run} {l : List Run} {x : ℕ} (h : r.hi < x) : runAt (r :: l) x = runAt l x := by
  rw [runAt, ite_eq_right (by omega)]

theorem covers_le : ∀ {rs : List Run} {lo hi : ℕ}, Covers rs lo hi → lo ≤ hi
  | [], _, _, h => h.elim
  | [_], _, _, h => h.2.2
  | _ :: s :: l, _, _, h => by
    have := covers_le (rs := s :: l) h.2.2
    have := h.2.1
    omega

theorem covers_cons {r : Run} {l : List Run} {lo hi : ℕ} (h : Covers (r :: l) lo hi) :
    r.lo = lo ∧ lo ≤ r.hi ∧ r.hi ≤ hi ∧ ((l = [] ∧ r.hi = hi) ∨ (l ≠ [] ∧ Covers l (r.hi + 1) hi)) := by
  cases l with
  | nil => exact ⟨h.1, h.2.1 ▸ h.2.2, h.2.1.le, Or.inl ⟨rfl, h.2.1⟩⟩
  | cons s l =>
    have := covers_le (rs := s :: l) h.2.2
    exact ⟨h.1, h.2.1, by omega, Or.inr ⟨by simp, h.2.2⟩⟩

theorem covers_mem : ∀ {rs : List Run} {lo hi : ℕ}, Covers rs lo hi → ∀ r ∈ rs, lo ≤ r.lo ∧ r.lo ≤ r.hi ∧ r.hi ≤ hi
  | [], _, _, h => h.elim
  | s :: l, _, _, h => fun r hr => by
    obtain ⟨h1, h2, h3, h4⟩ := covers_cons h
    rcases List.mem_cons.1 hr with rfl | hr
    · omega
    · rcases h4 with ⟨rfl, -⟩ | ⟨-, h4⟩
      · simp at hr
      · have := covers_mem h4 r hr
        omega

theorem covers_pairwise : ∀ {rs : List Run} {lo hi : ℕ}, Covers rs lo hi → rs.Pairwise fun r s => r.hi < s.lo
  | [], _, _, _ => List.Pairwise.nil
  | _ :: _, _, _, h => by
    obtain ⟨-, -, -, h4⟩ := covers_cons h
    rcases h4 with ⟨rfl, -⟩ | ⟨-, h4⟩
    · simp
    · exact List.pairwise_cons.2 ⟨fun s hs => (covers_mem h4 s hs).1, covers_pairwise h4⟩

/-- Of two runs of a cover, the one that starts first ends before the other starts. -/
theorem covers_lt : ∀ {rs : List Run} {lo hi : ℕ}, Covers rs lo hi → ∀ r ∈ rs, ∀ s ∈ rs, r.lo < s.lo → r.hi < s.lo
  | [], _, _, h => h.elim
  | t :: _, _, _, h => fun r hr s hs hrs => by
    obtain ⟨h1, h2, -, h4⟩ := covers_cons h
    rcases h4 with ⟨rfl, -⟩ | ⟨-, h4⟩
    · rw [List.mem_singleton] at hr hs; subst hr hs; omega
    · rcases List.mem_cons.1 hr with rfl | hr' <;> rcases List.mem_cons.1 hs with rfl | hs'
      · omega
      · exact (covers_mem h4 s hs').1
      · have := (covers_mem h4 r hr').1; omega
      · exact covers_lt h4 r hr' s hs' hrs

theorem runAt_mem : ∀ {rs : List Run} {lo hi : ℕ}, Covers rs lo hi → ∀ r ∈ rs, ∀ z, r.lo ≤ z → z ≤ r.hi → runAt rs z = r.val
  | [], _, _, h => h.elim
  | s :: _, _, _, h => fun r hr z h1 h2 => by
    obtain ⟨-, -, -, h4⟩ := covers_cons h
    rcases List.mem_cons.1 hr with rfl | hr
    · simp [runAt, h2]
    · rcases h4 with ⟨rfl, -⟩ | ⟨-, h4⟩
      · simp at hr
      · have := (covers_mem h4 r hr).1
        rw [runAt_gt (by omega)]
        exact runAt_mem h4 r hr z h1 h2

/-- One cover behind the other. -/
theorem covers_append : ∀ {rs rs' : List Run} {lo m hi : ℕ}, Covers rs lo m → Covers rs' (m + 1) hi → Covers (rs ++ rs') lo hi
  | [], _, _, _, _, h, _ => h.elim
  | [_], [], _, _, _, _, h' => h'.elim
  | [_], _ :: _, _, _, _, h, h' => ⟨h.1, h.2.1 ▸ h.2.2, h.2.1 ▸ h'⟩
  | _ :: s :: l, _, _, _, _, h, h' => ⟨h.1, h.2.1, covers_append (rs := s :: l) h.2.2 h'⟩

theorem runAt_append : ∀ {rs rs' : List Run} {lo m : ℕ}, Covers rs lo m → ∀ x,
    runAt (rs ++ rs') x = if x ≤ m then runAt rs x else runAt rs' x
  | [], _, _, _, h => h.elim
  | r :: _, _, _, _, h => fun x => by
    obtain ⟨-, -, h3, h4⟩ := covers_cons h
    simp only [List.cons_append, runAt]
    rcases h4 with ⟨rfl, h4⟩ | ⟨-, h4⟩
    · subst h4; split_ifs <;> simp
    · rw [runAt_append h4]
      by_cases hx : x ≤ r.hi
      · rw [ite_eq_left hx, ite_eq_left hx, ite_eq_left (by omega)]
      · rw [ite_eq_right hx, ite_eq_right hx]

/-! ### Parts -/

/-- `rs` are the runs of `f` on `lo ≤ x < hi`, and there is no run if this is empty. -/
def Part (rs : List Run) (f : ℕ → ℤ) (lo hi : ℕ) : Prop := (lo = hi ∧ rs = []) ∨ (lo < hi ∧ Shows rs f lo (hi - 1))

theorem Part.append {rs rs' : List Run} {f : ℕ → ℤ} {lo m hi : ℕ} (h : Part rs f lo m) (h' : Part rs' f m hi) :
    Part (rs ++ rs') f lo hi := by
  rcases h with ⟨rfl, rfl⟩ | ⟨h1, h2, h3⟩
  · exact h'
  · rcases h' with ⟨rfl, rfl⟩ | ⟨h1', h2', h3'⟩
    · rw [List.append_nil]; exact Or.inr ⟨h1, h2, h3⟩
    · refine Or.inr ⟨h1.trans h1', covers_append h2 (by rwa [show m - 1 + 1 = m by omega]), fun x a b => ?_⟩
      rw [runAt_append h2]
      split_ifs with hx
      · exact h3 x a hx
      · exact h3' x (by omega) b

theorem Part.congr {rs : List Run} {f g : ℕ → ℤ} {lo hi : ℕ} (h : Part rs f lo hi) (e : ∀ x, lo ≤ x → x < hi → f x = g x) :
    Part rs g lo hi := by
  rcases h with h | ⟨h1, h2, h3⟩
  · exact Or.inl h
  · exact Or.inr ⟨h1, h2, fun x a b => (h3 x a b).trans (e x a (by omega))⟩

/-! ### Breaks -/

theorem breaks_congr {f g : ℕ → ℤ} {lo hi : ℕ} (e : ∀ x, lo ≤ x → x ≤ hi → f x = g x) : breaks f lo hi = breaks g lo hi := by
  unfold breaks
  congr 1
  refine Finset.filter_congr fun x hx => ?_
  rw [Finset.mem_Ico] at hx
  rw [e x hx.1 hx.2.le, e (x + 1) (by omega) (by omega)]

/-- Breaks of two intervals, one behind the other. -/
theorem breaks_add_le (f : ℕ → ℤ) {a b c d : ℕ} (h1 : a ≤ c) (h2 : b ≤ c) (h3 : b ≤ d) :
    breaks f a b + breaks f c d ≤ breaks f a d := by
  unfold breaks
  rw [← Finset.card_union_of_disjoint]
  · refine Finset.card_le_card fun x hx => ?_
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ico] at hx ⊢
    rcases hx with ⟨hx, e⟩ | ⟨hx, e⟩
    · exact ⟨by omega, e⟩
    · exact ⟨by omega, e⟩
  · rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_filter, Finset.mem_Ico] at hx hx'
    omega

theorem one_le_breaks {f : ℕ → ℤ} {x : ℕ} (h : f x ≠ f (x + 1)) : 1 ≤ breaks f x (x + 1) := by
  unfold breaks
  exact Finset.card_pos.2 ⟨x, by simp [h]⟩

/-- Runs with different neighbours: at most one more than the breaks. -/
theorem length_le_breaks : ∀ {rs : List Run} {f : ℕ → ℤ} {lo hi : ℕ}, Shows rs f lo hi →
    (rs.IsChain fun r s => r.val ≠ s.val) → rs.length ≤ breaks f lo hi + 1
  | [], _, _, _, h, _ => h.1.elim
  | [_], _, _, _, _, _ => by simp
  | r :: s :: l, f, lo, hi, ⟨h1, h2⟩, hc => by
    obtain ⟨a1, a2, a3⟩ := h1
    obtain ⟨b1, b2, b3, -⟩ := covers_cons a3
    have ih := length_le_breaks (rs := s :: l) (f := f) (lo := r.hi + 1) (hi := hi)
      ⟨a3, fun x hx hx' => (runAt_gt (by omega)).symm.trans (h2 x (by omega) hx')⟩ hc.tail
    have e1 : f r.hi = r.val := by rw [← h2 r.hi a2 (by omega), runAt_le le_rfl]
    have e2 : f (r.hi + 1) = s.val := by
      rw [← h2 (r.hi + 1) (by omega) (by omega), runAt_gt (by omega), runAt_le b2]
    have hne : r.val ≠ s.val := (List.isChain_cons_cons.1 hc).1
    have c1 := one_le_breaks (f := f) (x := r.hi) (by rw [e1, e2]; exact hne)
    have c2 := breaks_add_le f (a := r.hi) (b := r.hi + 1) (c := r.hi + 1) (d := hi) (by omega) le_rfl (by omega)
    have c3 := breaks_add_le f (a := lo) (b := r.hi) (c := r.hi) (d := hi) a2 le_rfl (by omega)
    simp only [List.length_cons] at ih ⊢
    omega

/-! ### Binary search -/

/-- The search splits `[lo, hi)` where the test becomes true. -/
theorem searchS_cut (P : ℕ → Steps Bool) {lo hi : ℕ} (h : lo ≤ hi)
    (hm : ∀ x y, lo ≤ x → x ≤ y → y < hi → (P x).val = true → (P y).val = true) :
    (lo ≤ (TreeAlg.searchS P lo hi).val ∧ (TreeAlg.searchS P lo hi).val ≤ hi) ∧
      (∀ x, lo ≤ x → x < (TreeAlg.searchS P lo hi).val → (P x).val = false) ∧
      ∀ x, (TreeAlg.searchS P lo hi).val ≤ x → x < hi → (P x).val = true := by
  rw [TreeAlg.Node.searchS_val]
  obtain ⟨h1, h2, h3, h4⟩ := bsearch_spec (fun i => (P i).val) h hm
  exact ⟨⟨h1, h2⟩, h4, fun x a b => hm _ x h1 a b (h3 (by omega))⟩

/-! ### The runs of a monotone function -/

/-- `f` is monotone on `[lo, hi)`, in one of the two senses. -/
def Mon (f : ℕ → ℤ) (lo hi : ℕ) : Prop :=
  (∀ x y, lo ≤ x → x ≤ y → y < hi → f x ≤ f y) ∨ ∀ x y, lo ≤ x → x ≤ y → y < hi → f y ≤ f x

theorem Mon.sub {f : ℕ → ℤ} {lo hi lo' : ℕ} (h : Mon f lo hi) (h' : lo ≤ lo') : Mon f lo' hi :=
  h.imp (fun h x y a => h x y (h'.trans a)) fun h x y a => h x y (h'.trans a)

theorem monoRuns_chain (f : ℕ → Steps ℤ) (hi : ℕ) : ∀ fuel lo, hi - lo ≤ fuel → Mon (fun x => (f x).val) lo hi →
    ((monoRuns f fuel lo hi).val.IsChain fun r s => r.val ≠ s.val) ∧
      ∀ r l, (monoRuns f fuel lo hi).val = r :: l → lo < hi ∧ r.val = (f lo).val := by
  intro fuel
  induction fuel with
  | zero => intro lo _ _; simp [monoRuns]
  | succ fuel ih =>
    intro lo hf hm
    by_cases hlt : hi ≤ lo
    · simp [monoRuns, hlt]
    · simp only [monoRuns, val_bind, val_pure, ite_eq_right hlt]
      obtain ⟨⟨a1, a2⟩, -, a4⟩ := searchS_cut (fun t => do let u ← f t; return decide (u ≠ (f lo).val)) (lo := lo + 1) (hi := hi)
        (by omega) fun x y h1 h2 h3 h4 => by
          simp only [val_bind, val_pure, decide_eq_true_eq] at h4 ⊢
          rcases hm with hm | hm
          · have := hm lo x le_rfl (by omega) (by omega)
            have := hm x y (by omega) h2 h3
            simp only at *; omega
          · have := hm lo x le_rfl (by omega) (by omega)
            have := hm x y (by omega) h2 h3
            simp only at *; omega
      generalize (TreeAlg.searchS (fun t => do let u ← f t; return decide (u ≠ (f lo).val)) (lo + 1) hi).val = e at *
      obtain ⟨b1, b2⟩ := ih e (by omega) (hm.sub (by omega))
      refine ⟨?_, fun r l h => ?_⟩
      · cases hr : (monoRuns f fuel e hi).val with
        | nil => simp
        | cons s l =>
          rw [hr] at b1
          obtain ⟨c1, c2⟩ := b2 s l hr
          refine List.isChain_cons_cons.2 ⟨?_, b1⟩
          have := a4 e le_rfl c1
          simp only [val_bind, val_pure, decide_eq_true_eq] at this
          rw [c2]; exact fun h => this h.symm
      · obtain ⟨rfl, -⟩ := List.cons_eq_cons.1 h
        exact ⟨by omega, rfl⟩

/-- `monoRuns` on an interval that may be empty: the runs, and how many. -/
theorem monoRuns_part (h1 : RunsAlgStmt) (f : ℕ → Steps ℤ) {lo hi : ℕ} (h : lo ≤ hi) (hm : Mon (fun x => (f x).val) lo hi) :
    Part (monoRuns f (hi - lo) lo hi).val (fun x => (f x).val) lo hi ∧
      (monoRuns f (hi - lo) lo hi).val.length ≤ breaks (fun x => (f x).val) lo (hi - 1) + 1 := by
  rcases h.eq_or_lt with rfl | hlt
  · simp [monoRuns, Part]
  · have hs := h1.2.2 f lo hi (hi - lo) hlt le_rfl hm
    exact ⟨Or.inr ⟨hlt, hs⟩, length_le_breaks hs (monoRuns_chain f hi _ lo le_rfl hm).1⟩

end RangeLIS.Corridor.Alg.V9
