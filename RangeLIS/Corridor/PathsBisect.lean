module

public import RangeLIS.Corridor.PathsNeighbour

/-!
# The rows of one bisection depth are ordered

`rows_ordered`: the rows of two spans of the same depth are ordered at every boundary. The rest is the bookkeeping of the spans: two
of the same depth have a solved request between them, their neighbours are solved, and a request of a span is its midpoint or in a
span of the next depth.
-/

@[expose] public section

namespace RangeLIS.Corridor

/-- `N` requests, ordered by box and by start: request `i` asks for the start `x i` in the box `b i` with the weights `β i`. -/
structure OrderedReqs (N n : ℕ) (b : ℕ → Box) (β : ℕ → ℕ → ℤ) (x : ℕ → ℕ) : Prop where
  good : ∀ i < N, (b i).Good ∧ (b i).x0 ≤ x i ∧ x i ≤ (b i).x1 ∧ (b i).z1 ≤ n
  order : ∀ i j, i < j → j < N → LeftOf (b i) (β i) (b j) (β j) ∧ x i ≤ x j

/-- The left neighbour of the span that begins with request `l`. -/
def nbBefore (res : ℕ → ℕ → ℕ) (l t : ℕ) : ℕ := if l = 0 then 0 else res (l - 1) t

/-- The right neighbour of the span that ends with request `r`. -/
def nbAfter (N n : ℕ) (res : ℕ → ℕ → ℕ) (r t : ℕ) : ℕ := if r + 1 < N then res (r + 1) t else n

section
variable {A P : ℕ → ℕ → ℕ → ℤ} {k N n : ℕ} {b : ℕ → Box} {β : ℕ → ℕ → ℤ} {x : ℕ → ℕ} {res : ℕ → ℕ → ℕ}

/-- Canonical paths of the requests of one list are ordered. -/
theorem OrderedReqs.canon_mono (R : OrderedReqs N n b β x) (hk : 1 ≤ k) (hA : ∀ t < k, IsTransfer (A t))
    (hP : ∀ t, 1 ≤ t → t ≤ k → IsTransfer (P t) ∧ Joins A t (P t)) {i j : ℕ} (hij : i ≤ j) (hj : j < N) {p p' : ℕ → ℕ}
    (hp : Canon A k P (β i) (b i) p (x i)) (hp' : Canon A k P (β j) (b j) p' (x j)) : ∀ t ≤ k, p t ≤ p' t := by
  have hi := R.good i (by omega)
  have hj' := R.good j hj
  have h : LeftOf (b i) (β i) (b j) (β j) ∧ x i ≤ x j := by
    rcases Nat.lt_or_ge i j with h | h
    · exact R.order i j h hj
    · rw [le_antisymm hij h]; exact ⟨Or.inl ⟨rfl, rfl⟩, le_rfl⟩
  exact canonMonoStmt k A P _ _ _ _ p p' _ _ hk hA hP hi.1 hj'.1 h.1 hi.2.1 hi.2.2.1 hj'.2.1 hj'.2.2.1 h.2 hp hp'

/-- **Lemma (b).** Request `i` in a span that ends with `r`, request `j` in a span that begins with `l > r + 1`: at every boundary
the last height of the row of `i` is at most the first height of the row of `j`. -/
theorem rows_ordered (R : OrderedReqs N n b β x) (hk : 1 ≤ k) (hA : ∀ t < k, IsTransfer (A t))
    (hP : ∀ t, 1 ≤ t → t ≤ k → IsTransfer (P t) ∧ Joins A t (P t)) {i r l j : ℕ} (hi : i ≤ r) (hrl : r + 1 < l) (hl : l ≤ j)
    (hj : j < N) (hr : Canon A k P (β (r + 1)) (b (r + 1)) (res (r + 1)) (x (r + 1)))
    (hl' : Canon A k P (β (l - 1)) (b (l - 1)) (res (l - 1)) (x (l - 1))) :
    ∀ t ≤ k, rowHi (nbAfter N n res r) (b i) (x i) t ≤ rowLo k (nbBefore res l) (b j) (x j) t := by
  intro t ht
  rcases Nat.eq_zero_or_pos t with rfl | h0
  · simpa [rowHi, rowLo] using (R.order i j (by omega) hj).2
  have h1 := R.canon_mono hk hA hP (show r + 1 ≤ l - 1 by omega) (by omega) hr hl' t ht
  have h2 : t ≠ 0 := by omega
  have h3 : nbAfter N n res r t = res (r + 1) t := by simp [nbAfter, show r + 1 < N by omega]
  have h4 : nbBefore res l t = res (l - 1) t := by simp [nbBefore, show l ≠ 0 by omega]
  simp only [rowHi, rowLo, h2, ite_false, h3, h4]
  split_ifs <;> omega

end

/-! ### The spans of a depth -/

/-- The midpoint of a span. -/
def spanMid (s : ℕ × ℕ) : ℕ := (s.1 + s.2) / 2

/-- What is left of a span when its midpoint is solved. -/
def spanNext (s : ℕ × ℕ) : List (ℕ × ℕ) :=
  (if s.1 < spanMid s then [(s.1, spanMid s - 1)] else []) ++ if spanMid s < s.2 then [(spanMid s + 1, s.2)] else []

/-- The spans of one depth: nonempty, inside the list, and with a gap between any two. -/
def GapSpans (N : ℕ) (L : List (ℕ × ℕ)) : Prop :=
  (∀ s ∈ L, s.1 ≤ s.2 ∧ s.2 < N) ∧ L.Pairwise fun s s' => s.2 + 1 < s'.1

theorem mem_spanNext {s s' : ℕ × ℕ} : s' ∈ spanNext s ↔
    (s.1 < spanMid s ∧ s' = (s.1, spanMid s - 1)) ∨ (spanMid s < s.2 ∧ s' = (spanMid s + 1, s.2)) := by
  unfold spanNext
  split_ifs with h1 h2 h2 <;> simp [h1, h2]

theorem spanMid_mem {s : ℕ × ℕ} (h : s.1 ≤ s.2) : s.1 ≤ spanMid s ∧ spanMid s ≤ s.2 := by unfold spanMid; omega

/-- A new span lies in its parent, is nonempty and at most half as long. -/
theorem spanNext_sub {s s' : ℕ × ℕ} (h : s.1 ≤ s.2) (h' : s' ∈ spanNext s) :
    s.1 ≤ s'.1 ∧ s'.1 ≤ s'.2 ∧ s'.2 ≤ s.2 ∧ 2 * (s'.2 + 1 - s'.1) ≤ s.2 + 1 - s.1 := by
  have hm : spanMid s = (s.1 + s.2) / 2 := rfl
  rcases mem_spanNext.mp h' with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> simp only <;> omega

theorem GapSpans.next {N : ℕ} {L : List (ℕ × ℕ)} (h : GapSpans N L) : GapSpans N (L.flatMap spanNext) := by
  refine ⟨fun s' hs' => ?_, ?_⟩
  · obtain ⟨s, hs, h1⟩ := List.mem_flatMap.mp hs'
    have h2 := h.1 s hs
    have h3 := spanNext_sub h2.1 h1
    omega
  · refine List.pairwise_flatMap.mpr ⟨fun s hs => ?_, h.2.imp_of_mem fun {s s'} hs hs' h1 u hu u' hu' => ?_⟩
    · have h2 := (h.1 s hs).1
      have hm : spanMid s = (s.1 + s.2) / 2 := rfl
      unfold spanNext
      split_ifs <;> simp
      omega
    · have h2 := spanNext_sub (h.1 s hs).1 hu
      have h3 := spanNext_sub (h.1 s' hs').1 hu'
      omega

/-- The neighbours of every span are solved, or there is none. -/
def NbSolved (N : ℕ) (solved : ℕ → Prop) (L : List (ℕ × ℕ)) : Prop :=
  ∀ s ∈ L, (1 ≤ s.1 → solved (s.1 - 1)) ∧ (s.2 + 1 < N → solved (s.2 + 1))

theorem NbSolved.next {N : ℕ} {solved : ℕ → Prop} {L : List (ℕ × ℕ)} (h : NbSolved N solved L) :
    NbSolved N (fun i => solved i ∨ ∃ s ∈ L, i = spanMid s) (L.flatMap spanNext) := by
  intro s' hs'
  obtain ⟨s, hs, h1⟩ := List.mem_flatMap.mp hs'
  have h2 := h s hs
  rcases mem_spanNext.mp h1 with ⟨h3, rfl⟩ | ⟨h3, rfl⟩
  · exact ⟨fun h4 => Or.inl (h2.1 h4), fun _ => Or.inr ⟨s, hs, by simp only; omega⟩⟩
  · exact ⟨fun _ => Or.inr ⟨s, hs, by simp⟩, fun h4 => Or.inl (h2.2 h4)⟩

/-- A request of a span is its midpoint or in one of the new spans. -/
theorem spanNext_cover {s : ℕ × ℕ} {i : ℕ} (h1 : s.1 ≤ i) (h2 : i ≤ s.2) :
    i = spanMid s ∨ ∃ s' ∈ spanNext s, s'.1 ≤ i ∧ i ≤ s'.2 := by
  rcases Nat.lt_trichotomy i (spanMid s) with h | h | h
  · exact Or.inr ⟨_, mem_spanNext.mpr (Or.inl ⟨by omega, rfl⟩), h1, by simp only; omega⟩
  · exact Or.inl h
  · exact Or.inr ⟨_, mem_spanNext.mpr (Or.inr ⟨by omega, rfl⟩), h, h2⟩

/-! ### One depth -/

section
variable {A P : ℕ → ℕ → ℕ → ℤ} {k N n : ℕ} {b : ℕ → Box} {β : ℕ → ℕ → ℤ} {x : ℕ → ℕ} {res : ℕ → ℕ → ℕ} {solved : ℕ → Prop}
  {L : List (ℕ × ℕ)}

/-- (b) for the midpoints of all spans: their rows are ordered at every boundary. -/
theorem depth_ordered (R : OrderedReqs N n b β x) (hk : 1 ≤ k) (hA : ∀ t < k, IsTransfer (A t))
    (hP : ∀ t, 1 ≤ t → t ≤ k → IsTransfer (P t) ∧ Joins A t (P t)) (hL : GapSpans N L) (hn : NbSolved N solved L)
    (hres : ∀ i, solved i → Canon A k P (β i) (b i) (res i) (x i)) :
    L.Pairwise fun s s' => ∀ t ≤ k, rowHi (nbAfter N n res s.2) (b (spanMid s)) (x (spanMid s)) t ≤
      rowLo k (nbBefore res s'.1) (b (spanMid s')) (x (spanMid s')) t := by
  refine hL.2.imp_of_mem fun {s s'} hs hs' h => ?_
  have h1 := hL.1 s hs
  have h2 := hL.1 s' hs'
  have h3 := spanMid_mem h1.1
  have h4 := spanMid_mem h2.1
  exact rows_ordered R hk hA hP h3.2 h h4.1 (by omega) (hres _ ((hn s hs).2 (by omega))) (hres _ ((hn s' hs').1 (by omega)))

end

end RangeLIS.Corridor
