module

public import RangeLIS.Corridor.Contracts
public import RangeLIS.Corridor.TransferOpt

/-!
# Canonical paths are ordered, neighbours lose no optimum, and the change of weights (4, 5)

Everything rests on one exchange (`IsTransfer.swap`): extending the end from `z` to `z' ≥ z` gains at least as much from the later
start. Both extreme maximisers therefore move with the start, and the extreme best predecessors with both ends of the pair.
-/

@[expose] public section

namespace RangeLIS.Corridor

/-! ### Extreme maximisers -/

/-- A least maximiser survives when the interval shrinks around it and the function changes outside only. -/
theorem IsLeast.restrict {f g : ℕ → ℤ} {lo hi lo' hi' z : ℕ} (h : IsLeast f lo hi z) (h1 : lo ≤ lo') (h2 : hi' ≤ hi)
    (h3 : lo' ≤ z) (h4 : z ≤ hi') (hg : ∀ t, lo' ≤ t → t ≤ hi' → g t = f t) : IsLeast g lo' hi' z := by
  refine ⟨⟨h3, h4⟩, fun t t1 t2 => ?_, fun t t1 t2 => ?_⟩
  · rw [hg t t1 t2, hg z h3 h4]; exact h.2.1 t (h1.trans t1) (t2.trans h2)
  · rw [hg t t1 (t2.le.trans h4), hg z h3 h4]; exact h.2.2 t (h1.trans t1) t2

theorem IsGreatest.restrict {f g : ℕ → ℤ} {lo hi lo' hi' z : ℕ} (h : IsGreatest f lo hi z) (h1 : lo ≤ lo') (h2 : hi' ≤ hi)
    (h3 : lo' ≤ z) (h4 : z ≤ hi') (hg : ∀ t, lo' ≤ t → t ≤ hi' → g t = f t) : IsGreatest g lo' hi' z := by
  refine ⟨⟨h3, h4⟩, fun t t1 t2 => ?_, fun t t1 t2 => ?_⟩
  · rw [hg t t1 t2, hg z h3 h4]; exact h.2.1 t (h1.trans t1) (t2.trans h2)
  · rw [hg t (h3.trans t1.le) t2, hg z h3 h4]; exact h.2.2 t t1 (t2.trans h2)

/-! ### The exchange -/

/-- Moving the end from `z` to `z'` gains at least as much from the later start. -/
theorem IsTransfer.swap {A : ℕ → ℕ → ℤ} (hA : IsTransfer A) {x x' z z' : ℕ} (h1 : x ≤ x') (h2 : x' ≤ z) (h3 : z ≤ z') :
    A x z' - A x z ≤ A x' z' - A x' z := by
  have := hA.monge x x' z z' h1 h2 h3
  linarith

/-- The least best end is nondecreasing in the start; the interval of ends may move up as well. -/
theorem IsLeast.mono_start {A : ℕ → ℕ → ℤ} (hA : IsTransfer A) {w : ℕ → ℤ} {x x' l l' h h' z z' : ℕ} (hx : x ≤ x')
    (hl : l ≤ l') (hh : h ≤ h') (hxl : x' ≤ l') (hz : IsLeast (fun z => A x z + w z) l h z)
    (hz' : IsLeast (fun z => A x' z + w z) l' h' z') : z ≤ z' := by
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hz
  obtain ⟨⟨b1, b2⟩, b3, b4⟩ := hz'
  by_contra hc
  have hc : z' < z := not_le.mp hc
  have c1 := a4 z' (by omega) hc
  have c2 := b3 z (by omega) (by omega)
  have c3 := hA.swap hx (show x' ≤ z' by omega) hc.le
  simp only at c1 c2
  linarith

/-- The same for the greatest best end. -/
theorem IsGreatest.mono_start {A : ℕ → ℕ → ℤ} (hA : IsTransfer A) {w : ℕ → ℤ} {x x' l l' h h' z z' : ℕ} (hx : x ≤ x')
    (hl : l ≤ l') (hh : h ≤ h') (hxl : x' ≤ l') (hz : IsGreatest (fun z => A x z + w z) l h z)
    (hz' : IsGreatest (fun z => A x' z + w z) l' h' z') : z ≤ z' := by
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hz
  obtain ⟨⟨b1, b2⟩, b3, b4⟩ := hz'
  by_contra hc
  have hc : z' < z := not_le.mp hc
  have c1 := a3 z' (by omega) (by omega)
  have c2 := b4 z hc (by omega)
  have c3 := hA.swap hx (show x' ≤ z' by omega) hc.le
  simp only at c1 c2
  linarith

/-- The greatest best split of a pair is nondecreasing in the start and in the end of the pair. -/
theorem split_mono {P A : ℕ → ℕ → ℤ} (hP : IsTransfer P) (hA : IsTransfer A) {x x' z z' s s' : ℕ} (hx : x ≤ x') (hz : z ≤ z')
    (hs : IsGreatest (fun s => P x s + A s z) x z s) (hs' : IsGreatest (fun s => P x' s + A s z') x' z' s') : s ≤ s' := by
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hs
  obtain ⟨⟨b1, b2⟩, b3, b4⟩ := hs'
  by_contra hc
  have hc : s' < s := not_le.mp hc
  have c1 := a3 s' (by omega) (by omega)
  have c2 := b4 s hc (by omega)
  have c3 := hP.swap hx b1 hc.le
  have c4 := hA.swap hc.le a2 hz
  simp only at c1 c2
  linarith

/-! ### Canonical paths -/

/-- The order of two requests: the same box with the same weights, or one box before the other. -/
def LeftOf (b : Box) (β : ℕ → ℤ) (b' : Box) (β' : ℕ → ℤ) : Prop := (b = b' ∧ β = β') ∨ b.Before b'

/-- The least best ends of two ordered requests are ordered. -/
theorem last_mono {C : ℕ → ℕ → ℤ} (hC : IsTransfer C) {b b' : Box} {β β' : ℕ → ℤ} (h : LeftOf b β b' β') {x x' z z' : ℕ}
    (hx : x ≤ x') (hz : IsLeast (fun z => C x z + β z) (max x b.z0) b.z1 z)
    (hz' : IsLeast (fun z => C x' z + β' z) (max x' b'.z0) b'.z1 z') : z ≤ z' := by
  rcases h with ⟨rfl, rfl⟩ | h
  · exact hz.mono_start hC hx (by omega) le_rfl (le_max_left _ _) hz'
  · have := hz.1.2
    have := hz'.1.1
    have := h.2
    omega

theorem canonMonoStmt : CanonMonoStmt := by
  intro k A P β β' b b' p p' x x' hk hA hP _ _ hb _ _ _ _ hx hp hp' t ht
  induction ht using Nat.decreasingInduction with
  | self => exact last_mono (hP k hk le_rfl).1 hb hx hp.2.1 hp'.2.1
  | of_succ t ht ih =>
    rcases Nat.eq_zero_or_pos t with rfl | h0
    · rw [hp.1, hp'.1]; exact hx
    · exact split_mono (hP t h0 ht.le).1 (hA t ht) hx ih (hp.2.2 t h0 ht) (hp'.2.2 t h0 ht)

/-! ### The change of weights -/

theorem convertStmt : ConvertStmt := by
  intro A B lo hi y x x' m m' hA _ hlo hhi hx hx' hm hm' r
  have hmm : m ≤ m' := hm.mono_start hA hx hx le_rfl le_rfl hm'
  obtain ⟨c, hc⟩ := exists_isLeast (fun z => A x z + B z y) (show max x lo ≤ hi by omega)
  obtain ⟨c', hc'⟩ := exists_isLeast (fun z => A x' z + B z y) (show max x' lo ≤ hi by omega)
  have r1 : r x = (A x c + B c y) - (A x m + B m y) := by simp only [r]; rw [hc.opt_eq, hm.opt_eq]
  have r2 : r x' = (A x' c' + B c' y) - (A x' m' + B m' y) := by simp only [r]; rw [hc'.opt_eq, hm'.opt_eq]
  obtain ⟨⟨m1, m2⟩, m3, -⟩ := hm
  obtain ⟨⟨n1, n2⟩, n3, -⟩ := hm'
  obtain ⟨⟨c1, c2⟩, c3, -⟩ := hc
  obtain ⟨⟨d1, d2⟩, d3, -⟩ := hc'
  simp only at m3 n3 c3 d3
  refine ⟨hmm, fun h => ?_, fun h => ?_⟩
  · -- the unrestricted winner is left of the interval at both starts
    have e1 := d3 c (by omega) c2
    have e2 := m3 m' (by omega) n2
    have e3 := hA.swap hx n1 (show m' ≤ c by omega)
    rw [r1, r2]; linarith
  · rcases Nat.lt_or_ge hi m with h1 | h1
    · -- it is right of the interval at both starts
      have e1 := c3 c' (by omega) d2
      have e2 := n3 m (by omega) m2
      have e3 := hA.swap hx (show x' ≤ c' by omega) (show c' ≤ m by omega)
      rw [r1, r2]; linarith
    · -- it is inside at the first start, so the restriction costs nothing there
      have e1 := c3 m (by omega) h1
      have e2 := n3 c' (by omega) (by omega)
      rw [r1, r2]; linarith

end RangeLIS.Corridor
