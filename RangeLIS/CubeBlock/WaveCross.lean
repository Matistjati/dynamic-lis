module

public import RangeLIS.CubeBlock.Programs

/-!
# A best chain passes a cut at a vertex

**Proved here:** for a source `p` below the cut `C` and a target `q` above it, `score Z p q` is the largest `score Z p u + score Z u q` over the
vertices `u` of `C` between them (`score_cut`, `score_cut_le`). There is always such a vertex (`cut_hit`).

*How.* Walk from `a` below the cut to `b` above it by unit steps, right or up. The distance to the cut along the position axis grows by 0 or 1
in each step, so it is 0 somewhere (`cut_hit`). For a chain, `a` is its last point below the cut (or `p`) and `b` is the point
diagonally before the next one (or `q`); the vertex found splits the chain (`chain_hit`).
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock

open WaveLIS DirectLIS CubeOuter

namespace K7

variable {X Y : ℤ} {C : ℤ → ℤ} {Z : Grid} {p q : Point}

/-- Along a cut positions fall and keys grow. -/
theorem cut_mono (h : IsCut X Y C) {s t : ℤ} (hs : -X ≤ s) (st : s ≤ t) (ht : t ≤ Y) : C t ≤ C s ∧ C s + s ≤ C t + t := by
  induction t, st using Int.leInduction with
  | base => exact ⟨le_rfl, le_rfl⟩
  | succ t st ih =>
    have := ih (by omega)
    have := h.step t (by omega) (by omega)
    omega

/-- The box that holds the cuts. -/
def InBox (X Y : ℤ) (p : Point) : Prop := 0 ≤ p.1 ∧ p.1 ≤ X ∧ 0 ≤ p.2 ∧ p.2 ≤ Y

/-- On the near side of the cut, or on it; and the same for the far side. -/
def Below (C : ℤ → ℤ) (p : Point) : Prop := p.1 ≤ C (p.2 - p.1)
def Beyond (C : ℤ → ℤ) (p : Point) : Prop := C (p.2 - p.1) ≤ p.1

theorem vertex_box (h : IsCut X Y C) {s : ℤ} (hs : IsV X Y s) : InBox X Y (vertex C s) := by
  obtain ⟨h1, h2⟩ := hs
  have a := cut_mono h le_rfl h1 h2
  have b := cut_mono h h1 h2 le_rfl
  have e := h.first
  have f := h.last
  simp only [InBox, vertex]
  omega

theorem below_of_le (h : IsCut X Y C) (hp : InBox X Y p) {s : ℤ} (hs : IsV X Y s) (le : p ≤ vertex C s) : Below C p := by
  obtain ⟨a, b, c, d⟩ := hp
  obtain ⟨h1, h2⟩ := hs
  obtain ⟨l1, l2⟩ := le
  simp only [vertex] at l1 l2
  unfold Below
  rcases le_total s (p.2 - p.1) with k | k
  · have := cut_mono h h1 k (by omega)
    omega
  · have := cut_mono h (show -X ≤ p.2 - p.1 by omega) k h2
    omega

theorem cut_hit_aux (h : IsCut X Y C) (b : Point) (hb : InBox X Y b) (yb : Beyond C b) : ∀ (n : ℕ) (a : Point), InBox X Y a → a ≤ b →
    Below C a → (b.1 - a.1) + (b.2 - a.2) = n → ∃ s, IsV X Y s ∧ a ≤ vertex C s ∧ vertex C s ≤ b := by
  intro n
  induction n with
  | zero =>
    intro a ha ab ya e
    obtain ⟨l1, l2⟩ := ab
    obtain ⟨a1, a2⟩ := a
    obtain ⟨b1, b2⟩ := b
    simp only [InBox, Below, Beyond] at *
    obtain rfl : a1 = b1 := by push_cast at e; omega
    obtain rfl : a2 = b2 := by push_cast at e; omega
    exact ⟨a2 - a1, ⟨by omega, by omega⟩, ⟨by simp only [vertex]; omega, by simp only [vertex]; omega⟩,
      ⟨by simp only [vertex]; omega, by simp only [vertex]; omega⟩⟩
  | succ n ih =>
    intro a ha ab ya e
    obtain ⟨l1, l2⟩ := ab
    obtain ⟨a1, a2⟩ := a
    obtain ⟨b1, b2⟩ := b
    simp only [InBox, Below, Beyond] at *
    push_cast at e
    by_cases on : C (a2 - a1) = a1
    · exact ⟨a2 - a1, ⟨by omega, by omega⟩, ⟨by simp only [vertex]; omega, by simp only [vertex]; omega⟩,
        ⟨by simp only [vertex]; omega, by simp only [vertex]; omega⟩⟩
    · by_cases r : a1 < b1
      · have st := h.step (a2 - (a1 + 1)) (by omega) (by omega)
        rw [show a2 - (a1 + 1) + 1 = a2 - a1 by ring] at st
        obtain ⟨s, hs, u, v⟩ := ih (a1 + 1, a2) (by simp only; omega) ⟨by simp only; omega, l2⟩ (by simp only; omega) (by simp only; omega)
        exact ⟨s, hs, ⟨by have := u.1; simp only at this ⊢; omega, u.2⟩, v⟩
      · have st := h.step (a2 - a1) (by omega) (by omega)
        rw [show a2 - a1 + 1 = a2 + 1 - a1 by ring] at st
        obtain ⟨s, hs, u, v⟩ := ih (a1, a2 + 1) (by simp only; omega) ⟨l1, by simp only; omega⟩ (by simp only; omega) (by simp only; omega)
        exact ⟨s, hs, ⟨u.1, by have := u.2; simp only at this ⊢; omega⟩, v⟩

/-- Between a point below the cut and one above it there is a vertex of the cut. -/
theorem cut_hit (h : IsCut X Y C) {a b : Point} (ha : InBox X Y a) (hb : InBox X Y b) (ab : a ≤ b) (ya : Below C a) (yb : Beyond C b) :
    ∃ s, IsV X Y s ∧ a ≤ vertex C s ∧ vertex C s ≤ b :=
  cut_hit_aux h b hb yb ((b.1 - a.1) + (b.2 - a.2)).toNat a ha ab ya (by have := ab.1; have := ab.2; omega)

theorem chain_hit (h : IsCut X Y C) (hZ : InGrid X Y Z) (hq : InBox X Y q) (yq : Beyond C q) : ∀ (K : List Point) (p : Point), InBox X Y p →
    p ≤ q → Below C p → Fits Z p q K → ∃ s, IsV X Y s ∧ p ≤ vertex C s ∧ vertex C s ≤ q ∧ Split K (vertex C s) := by
  intro K
  induction K with
  | nil =>
    intro p hp pq yp _
    obtain ⟨s, hs, a, b⟩ := cut_hit h hp hq pq yp yq
    exact ⟨s, hs, a, b, fun r hr => by simp at hr⟩
  | cons c K ih =>
    intro p hp pq yp fit
    obtain ⟨hc, rest⟩ := List.pairwise_cons.mp fit.1
    obtain ⟨cz, pc, cq⟩ := fit.2 c List.mem_cons_self
    obtain ⟨c1, c2, c3, c4⟩ := hZ.box c cz
    obtain ⟨p1, p2, p3, p4⟩ := hp
    obtain ⟨pc1, pc2⟩ := pc
    by_cases far : Past C c
    · have e : (c.2 - 1) - (c.1 - 1) = c.2 - c.1 := by ring
      obtain ⟨s, hs, a, b⟩ := cut_hit (b := (c.1 - 1, c.2 - 1)) h ⟨p1, p2, p3, p4⟩
        ⟨by simp only; omega, by simp only; omega, by simp only; omega, by simp only; omega⟩
        ⟨by simp only; omega, by simp only; omega⟩ yp (by unfold Beyond; simp only [e]; unfold Past at far; omega)
      obtain ⟨b1, b2⟩ := b
      simp only at b1 b2
      have uc : Dom (vertex C s) c := ⟨by omega, by omega⟩
      refine ⟨s, hs, a, le_trans (show vertex C s ≤ c from ⟨uc.1.le, uc.2.le⟩) cq, fun r hr => Or.inr ?_⟩
      rcases List.mem_cons.mp hr with rfl | hr
      · exact uc
      · have := hc r hr
        exact ⟨uc.1.trans this.1, uc.2.trans this.2⟩
    · obtain ⟨s, hs, a, b, sp⟩ := ih c ⟨by omega, by omega, by omega, by omega⟩ cq (not_lt.mp far)
        ⟨rest, fun r hr => ⟨(fit.2 r (List.mem_cons_of_mem _ hr)).1, hc r hr, (fit.2 r (List.mem_cons_of_mem _ hr)).2.2⟩⟩
      refine ⟨s, hs, le_trans (show p ≤ c from ⟨pc1.le, pc2.le⟩) a, b, fun r hr => ?_⟩
      rcases List.mem_cons.mp hr with rfl | hr
      · exact Or.inl a
      · exact sp r hr

theorem score_cut_le (hZ : InGrid X Y Z) {u : Point} (a : p ≤ u) (b : u ≤ q) : score Z p u + score Z u q ≤ score Z p q :=
  score_join hZ.sorted a b

/-- The score is reached at a vertex of the cut. -/
theorem score_cut (h : IsCut X Y C) (hZ : InGrid X Y Z) (hp : InBox X Y p) (hq : InBox X Y q) (pq : p ≤ q) (yp : Below C p) (yq : Beyond C q) :
    ∃ s, IsV X Y s ∧ p ≤ vertex C s ∧ vertex C s ≤ q ∧ score Z p (vertex C s) + score Z (vertex C s) q = score Z p q := by
  obtain ⟨K, fit, e⟩ := realize hZ.sorted p q
  obtain ⟨s, hs, a, b, sp⟩ := chain_hit h hZ hq yq K p hp pq yp fit
  exact ⟨s, hs, a, b, le_antisymm (score_cut_le hZ a b) (e ▸ score_split hZ.sorted fit sp)⟩

theorem erase_grid (hZ : InGrid X Y Z) (z : Point) : InGrid X Y (Z.erase z) :=
  ⟨sorted_erase hZ.sorted z, hZ.keys.sublist (List.erase_sublist.map _), fun r hr => hZ.box r (List.mem_of_mem_erase hr)⟩

end K7

end DynLIS.CubeBlock
