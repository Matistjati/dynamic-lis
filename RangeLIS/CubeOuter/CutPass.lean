module

public import RangeLIS.CubeOuter.CutTails

/-!
# The two passes over the keys find the greedy cuts

`suf ks` is the pure description of `tops`: each key with the longest chain among the keys from it to the end. `cuts_val`: the pass `cuts` over
these pairs gives the list of cuts of the reference program (`Cuts`, `CutGreedy.lean`). Invariant: the keys are `low ++ pre ++ ks`; `low` are
those up to the last cut `a`, `pre` those of the current chunk that were read, and the tree has the tails of `pre`, fewer than the cap. Closing at
the first key that brings the cap is right although further keys may have the same value: they cannot raise the height above the cap (`slice_step`).
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter.O2

open WaveLIS DirectLIS RangeLIS RangeLIS.Steps RangeLIS.SqrtAlg
open CubeBlock.K3 (two_le_lg)

variable {K S low pre ks : List Point} {t : Ordnode ℤ} {d : Option ℤ} {a b l r : ℤ} {cap N : ℕ}

/-- Each key with the longest chain among the keys from there on. -/
def suf : List Point → List (Point × ℕ)
  | [] => []
  | p :: ks => (p, lis ((p :: ks).map Prod.fst)) :: suf ks

theorem suf_length (ks : List Point) : (suf ks).length = ks.length := by
  induction ks with
  | nil => rfl
  | cons p ks ih => simp [suf, ih]

theorem tops_val (ks : List Point) : Tails (tops ks).val.2 ((ks.map fun p => -p.1).reverse) ∧ (tops ks).val.1 = suf ks := by
  induction ks with
  | nil => exact ⟨tails_nil, rfl⟩
  | cons p ks ih =>
    obtain ⟨h, e⟩ := ih
    have h' := h.push (-p.1)
    simp only [tops, val_bind, val_pure]
    refine ⟨by simpa using h', ?_⟩
    rw [e, suf, h'.size]
    congr 2
    have := lis_revNeg ((p :: ks).map Prod.fst)
    rw [← this]
    congr 1
    simp [List.map_reverse, Function.comp_def]

theorem tops_cost (ks : List Point) (le : ks.length ≤ N) : (tops ks).cost ≤ 21 * lg N * ks.length + 1 := by
  induction ks with
  | nil => simp [tops]
  | cons p ks ih =>
    rw [List.length_cons] at le
    have h1 := ih (by omega)
    have h2 := (tops_val ks).1.push_cost (N := N) (by simp; omega) (-p.1)
    have h3 := two_le_lg N
    simp only [tops, cost_bind, cost_tick, cost_pure, List.length_cons, Nat.mul_succ]
    omega

theorem filter_none {f : Point → Bool} (h : ∀ z ∈ ks, f z = false) : ks.filter f = [] :=
  List.filter_eq_nil_iff.mpr fun z m => by simp [h z m]

theorem cuts_val (hS : Sorted S) (inside : ∀ z ∈ S, l < z.1 ∧ z.1 ≤ r) (mem : ∀ z, z ∈ K ↔ z ∈ S) (hK : Keyed K) (hc : 0 < cap)
    (hb : ∀ z ∈ S, z.2 ≤ b) : ∀ (ks low pre : List Point) (t : Ordnode ℤ) (d : Option ℤ) (a : ℤ), K = low ++ (pre ++ ks) → (∀ z ∈ low, z.2 ≤ a) →
      (∀ z ∈ pre, a < z.2) → Tails t (pre.map Prod.fst) → lis (pre.map Prod.fst) < cap → (pre ≠ [] → cap < slice S l r a b) →
      (∀ z ∈ ks, isCut d z.2 = true ↔ z.2 ≤ a) → Cuts (slice S l r) cap b a (cuts cap t d (suf ks)).val := by
  have H := slice_keys hK hS mem inside
  intro ks
  induction ks with
  | nil =>
    intro low pre t d a e hl hp ht lt _ _
    refine .last (le_of_eq_of_le ?_ lt.le)
    rw [H, e, List.filter_append, List.append_nil, filter_none fun z m => by have := hl z m; simp; omega, List.nil_append]
    congr 2
    refine List.filter_eq_self.mpr fun z m => ?_
    have := hb z ((mem z).mp (by rw [e]; simp [m]))
    have := hp z m
    simp; omega
  | cons p ks ih =>
    intro low pre t d a e hl hp ht lt big hd
    have kp : Keyed (p :: ks) := by rw [e] at hK; exact (List.pairwise_append.mp (List.pairwise_append.mp hK).2.1).2.1
    have cross : ∀ z ∈ pre, KeyLt z p := by
      rw [e] at hK; intro z m; exact (List.pairwise_append.mp (List.pairwise_append.mp hK).2.1).2.2 z m p (by simp)
    have after : ∀ z ∈ ks, p.2 ≤ z.2 := fun z m => by have := (List.pairwise_cons.mp kp).1 z m; unfold KeyLt at this; omega
    have before : ∀ z ∈ pre, z.2 ≤ p.2 := fun z m => by have := cross z m; unfold KeyLt at this; omega
    have hd' : ∀ z ∈ ks, isCut d z.2 = true ↔ z.2 ≤ a := fun z m => hd z (List.mem_cons_of_mem _ m)
    have hpd := hd p (by simp)
    simp only [suf, cuts, val_bind, val_ite]
    by_cases c1 : isCut d p.2 = true
    · rw [ite_eq_left c1]
      have pa := hpd.mp c1
      obtain rfl : pre = [] := List.eq_nil_iff_forall_not_mem.mpr fun z m => by have := before z m; have := hp z m; omega
      refine ih (low ++ [p]) [] t d a (by simpa using e) (fun z m => ?_) (by simp) ht lt (by simp) hd'
      rcases List.mem_append.mp m with m | m
      · exact hl z m
      · rw [List.mem_singleton.mp m]; exact pa
    rw [ite_eq_right c1]
    have ap : a < p.2 := not_le.mp fun h => c1 (hpd.mpr h)
    -- the height up to the top when the chunk starts here
    have whole : pre = [] → slice S l r a b = lis ((p :: ks).map Prod.fst) := by
      rintro rfl
      rw [H, e, List.filter_append, filter_none fun z m => by have := hl z m; simp; omega]
      simp only [List.nil_append]
      congr 2
      refine List.filter_eq_self.mpr fun z m => ?_
      have := hb z ((mem z).mp (by rw [e]; simp only [List.nil_append, List.mem_append, m, or_true]))
      have : p.2 ≤ z.2 := by
        rcases List.mem_cons.mp m with rfl | m
        · exact le_rfl
        · exact after z m
      simp; omega
    have empty : Ordnode.size t = 0 ↔ pre = [] := by
      rw [ht.size]
      constructor
      · intro h
        cases pre with
        | nil => rfl
        | cons q pre =>
          have := le_lis (l := (q :: pre).map Prod.fst) (s := [q.1]) (by simp) (by simp)
          rw [h] at this; simp at this
      · rintro rfl; rfl
    by_cases c2 : Ordnode.size t = 0 ∧ lis ((p :: ks).map Prod.fst) ≤ cap
    · rw [ite_eq_left c2]
      exact .last (by rw [whole (empty.mp c2.1)]; exact c2.2)
    rw [ite_eq_right c2]
    have big' : cap < slice S l r a b := by
      by_cases h : pre = []
      · rw [whole h]; exact not_le.mp fun h' => c2 ⟨empty.mpr h, h'⟩
      · exact big h
    have ht' : Tails (push p.1 t).val ((pre ++ [p]).map Prod.fst) := by simpa using ht.push p.1
    have ps : ∀ z ∈ pre ++ [p], a < z.2 ∧ z.2 ≤ p.2 := fun z m => by
      rcases List.mem_append.mp m with m | m
      · exact ⟨hp z m, before z m⟩
      · rw [List.mem_singleton.mp m]; exact ⟨ap, le_rfl⟩
    simp only [val_pure]
    split_ifs with c3
    · have prev : ∀ y, a ≤ y → y < p.2 → slice S l r a y < cap := by
        intro y _ yp
        rw [H, e, List.filter_append, List.filter_append, filter_none fun z m => by have := hl z m; simp; omega,
          filter_none (ks := p :: ks) fun z m => by
            have : p.2 ≤ z.2 := by
              rcases List.mem_cons.mp m with rfl | m
              · exact le_rfl
              · exact after z m
            simp; omega]
        rw [List.nil_append, List.append_nil]
        exact (lis_mono (List.filter_sublist.map _)).trans_lt lt
      have full : slice S l r a p.2 = cap := by
        apply le_antisymm
        · have := slice_step hS l r a p.2
          have := prev (p.2 - 1) (by omega) (by omega)
          omega
        · rw [ht'.size] at c3
          refine c3.trans ?_
          rw [H, e]
          refine lis_mono (List.Sublist.map _ ?_)
          have : (pre ++ [p]).filter (fun z => decide (a < z.2 ∧ z.2 ≤ p.2)) = pre ++ [p] := List.filter_eq_self.mpr fun z m => by simpa using ps z m
          rw [← this]
          refine List.Sublist.filter _ ?_
          rw [show low ++ (pre ++ p :: ks) = low ++ ((pre ++ [p]) ++ ks) by simp]
          exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)
      refine .next big' ap full prev (ih (low ++ (pre ++ [p])) [] .nil (some p.2) p.2 (by simpa using e) (fun z m => ?_) (by simp) tails_nil
        (by simpa [lis_nil] using hc) (by simp) fun z m => ?_)
      · rcases List.mem_append.mp m with m | m
        · exact (hl z m).trans ap.le
        · exact (ps z m).2
      · have := after z m
        simp only [isCut, decide_eq_true_eq]; omega
    · exact ih low (pre ++ [p]) _ d a (by simpa using e) hl (fun z m => (ps z m).1) ht' (by rw [← ht'.size]; omega) (fun _ => big') hd'

theorem cuts_cost : ∀ (ks pre : List Point) (t : Ordnode ℤ) (d : Option ℤ), Tails t (pre.map Prod.fst) → pre.length + ks.length ≤ N →
    (cuts cap t d (suf ks)).cost ≤ 21 * lg N * ks.length + 1 := by
  intro ks
  induction ks with
  | nil => intro pre t d _ _; simp [suf, cuts]
  | cons p ks ih =>
    intro pre t d ht le
    rw [List.length_cons] at le
    have h0 := two_le_lg N
    have h1 := ht.push_cost (N := N) (by simp; omega) p.1
    have h2 := ih pre t d ht (by omega)
    have h3 := ih [] .nil (some p.2) tails_nil (by simp; omega)
    have h4 := ih (pre ++ [p]) _ d (by simpa using ht.push p.1) (by simp; omega)
    simp only [suf, cuts, cost_bind, cost_tick, cost_ite, cost_pure, List.length_cons, Nat.mul_succ]
    split_ifs <;> omega

theorem cuts_length : ∀ (hs : List (Point × ℕ)) (t : Ordnode ℤ) (d : Option ℤ), (cuts cap t d hs).val.length ≤ hs.length := by
  intro hs
  induction hs with
  | nil => intro t d; simp [cuts]
  | cons p hs ih =>
    intro t d
    have h1 := ih t d
    have h2 := ih .nil (some p.1.2)
    have h3 := ih (push p.1.1 t).val d
    simp only [cuts, val_bind, val_ite, val_pure, List.length_cons]
    split_ifs <;> (try simp only [List.length_cons, List.length_nil]) <;> omega

end DynLIS.CubeOuter.O2
