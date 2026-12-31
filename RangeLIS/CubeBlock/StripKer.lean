module

public import RangeLIS.CubeBlock.StripNode

/-!
# One kernel of a node after a point came or went: the theorem (`newKer_node`, `newKer_leaf`)

The comment in `StripNode.lean` explains the argument.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock.K6

open DynLIS.CubeOuter RangeLIS RangeLIS.Steps WaveLIS DirectLIS
open K3 (first)

variable {X Y : ℤ} {P Q : ℤ → ℤ} {κ n h : ℕ} {z : Point} {r₀ r₁ s₀ s₁ l r d : ℤ} {p q : Eye} {Z Z' : Grid}
variable {δ : Type} {O : DomOps δ} {invD : ℕ → δ → (ℤ → ℤ → ℤ) → Prop} {D : Price}

/-- What a node knows of its children: their kernels for the points after the change. -/
structure KidHyp (invD : ℕ → δ → (ℤ → ℤ → ℤ) → Prop) (n : ℕ) (X Y l r d : ℤ) (P Q : ℤ → ℤ) (Z' : Grid) (L R LT RB : Option δ) : Prop where
  hl : l ≤ d
  hr : d ≤ r
  hL : KInv invD n X Y P Q (pts l d Z') L
  hR : KInv invD n X Y P Q (pts d r Z') R
  hLT : KInv invD n X Y P (K1.top X Y) (pts l d Z') LT
  hRB : KInv invD n X Y K1.bot Q (pts d r Z') RB

/-- **The new entry of a node, read from its children.** -/
theorem nodeE_spec (H : NodeHyp n κ h X Y l r P Q p q Z Z' z) (hO : DomGood O invD D) {L R LT RB : Option δ}
    (T : KidHyp invD n X Y l r d P Q Z' L R LT RB) (B : IsRange X Y P Q z r₀ r₁ s₀ s₁) {a c : ℤ}
    (ha : r₀ ≤ a ∧ a ≤ r₁ + 1 ∧ ∀ s, r₀ ≤ s → s ≤ r₁ → (P s < d ↔ a ≤ s)) (hc : s₀ ≤ c ∧ c ≤ s₁ + 1 ∧ ∀ t, s₀ ≤ t → t ≤ s₁ → (Q t ≤ d ↔ c ≤ t))
    {r' lam E r'' lam' E' : ℕ → ℤ}
    (hi : a ≤ r₁ → Side (fun s k => mat P (K1.top X Y) (pts l d Z') s (k - X)) (fun k t => mat K1.bot Q (pts d r Z') k t) (fun k t => k ≤ Q t + t)
      (z.2 - 1) Y a r₁ s₀ (c - 1) (mat P (K1.top X Y) (pts l d Z') r₁ (Y - X) - mat P (K1.top X Y) (pts l d Z') r₁ (z.2 - 1 - X)).toNat r' lam E)
    (lo : -(c - 1) ≤ -s₀ → Side (fun t k => mat K1.bot Q (pts d r Z') (-k) (-t)) (fun k s => mat P (K1.top X Y) (pts l d Z') (-s) (-k - X))
      (fun k s => P (-s) + -s ≤ -k) (-(z.2 - 1)) 0 (-(c - 1)) (-s₀) (-r₁) (-a)
      (mat K1.bot Q (pts d r Z') (-0) (- -s₀) - mat K1.bot Q (pts d r Z') (- -(z.2 - 1)) (- -s₀)).toNat r'' lam' E')
    (hh : h ≤ n + 2) {s t : ℤ} (h1 : r₀ ≤ s) (h2 : s ≤ r₁) (h3 : s₀ ≤ t) (h4 : t ≤ s₁) :
    Sees (nodeE O n p q L R (leftE O X Y p LT) (rightE O q RB) (z.2 - 1) a c
      (idxOf n (mat P (K1.top X Y) (pts l d Z') r₁ (Y - X) - mat P (K1.top X Y) (pts l d Z') r₁ (z.2 - 1 - X)).toNat lam E)
      (idxOf n (mat K1.bot Q (pts d r Z') (-0) (- -s₀) - mat K1.bot Q (pts d r Z') (- -(z.2 - 1)) (- -s₀)).toNat lam' E'))
      (mat P Q (pts l r Z')) (cNode D n κ) s t := by
  have hz := H.box
  have br := B.r; have bs := B.s
  have vs : IsV X Y s := ⟨by omega, by omega⟩
  have vt : IsV X Y t := ⟨by omega, by omega⟩
  have see_s := (B.src s vs).2 ⟨h1, h2⟩
  have see_t := (B.tgt t vt).2 ⟨h3, h4⟩
  have uv : vertex P s ≤ vertex Q t := ⟨(see_s.1.trans_le see_t.1).le, (see_s.2.trans_le see_t.2).le⟩
  have gA := inGrid_pts (l := l) (r := d) H.hZ'
  have gB := inGrid_pts (l := d) (r := r) H.hZ'
  have gN := inGrid_pts (l := l) (r := r) H.hZ'
  have ec : cRead D n κ ≤ cNode D n κ := by unfold cNode; omega
  unfold nodeE Sees
  by_cases c1 : c ≤ t
  · simp only [c1, ↓reduceIte]
    have g := kread_spec hO H.hn H.hX H.hY H.hp H.hq T.hL vs vt
    refine ⟨g.1.trans ?_, g.2.trans ec⟩
    rw [K1.mat_score gA H.hP H.hQ vs vt uv, K1.mat_score gN H.hP H.hQ vs vt uv]
    exact (score_left T.hr ((hc.2.2 t h3 h4).2 c1)).symm
  · by_cases c2 : s < a
    · simp only [c1, c2, ↓reduceIte]
      have g := kread_spec hO H.hn H.hX H.hY H.hp H.hq T.hR vs vt
      refine ⟨g.1.trans ?_, g.2.trans ec⟩
      rw [K1.mat_score gB H.hP H.hQ vs vt uv, K1.mat_score gN H.hP H.hQ vs vt uv]
      have : ¬ P s < d := fun g => by have := (ha.2.2 s h1 h2).1 g; omega
      exact (score_right T.hl (by change d ≤ P s; omega)).symm
    · simp only [c1, c2, ↓reduceIte]
      obtain ⟨S1, S2⟩ := sides_in H hO gA gB B T.hLT T.hRB ha.1 ha.2.1 (c := c - 1) (by omega) (by omega)
      have low := H.low'
      obtain ⟨q1, q2⟩ := steps_le H.hX H.hY H.hP H.hQ gA gB hz.2.2 B ((lis_half (l := l) (r := r) l d le_rfl T.hr).trans low)
        ((lis_half (l := l) (r := r) d r T.hl le_rfl).trans low)
      obtain ⟨m1, m2⟩ := sideQ_spec S1 (q1.trans hh) (hi (by omega)) (s := s) (t := t) (by omega) h2 h3 (by omega)
      obtain ⟨m3, m4⟩ := sideQ_spec S2 (q2.trans hh) (lo (by omega)) (s := -t) (t := -s) (by omega) (by omega) (by omega) (by omega)
      have F := halves_of H.hX H.hY H.hP H.hQ gA gB hz.2.2 B
      have Pd := (ha.2.2 s h1 h2).2 (by omega)
      have Qd : d ≤ Q t := by
        by_contra g
        exact c1 ((hc.2.2 t h3 h4).1 (by omega))
      obtain ⟨x1, x2⟩ := split_line H.hZ' T.hl T.hr uv Pd.le Qd
      have ks : ∀ k, P s + s ≤ k → k ≤ Q t + t → mat P (K1.top X Y) (pts l d Z') s (k - X) + mat K1.bot Q (pts d r Z') k t =
          score (pts l d Z') (vertex P s) (X, k) + score (pts d r Z') (0, k) (vertex Q t) := fun k g1 g2 => by
        have b1 := K1.IsCut.box H.hP vs; have b2 := K1.IsCut.box H.hQ vt
        rw [left_score gA H.hX H.hP vs g1 (by omega), right_score gB H.hX H.hQ vt (by omega) g2]
      have key := node_max F h1 h2 h3 h4 m1 m3 (m := mat P Q (pts l r Z') s t)
        (fun k g1 g2 => by rw [ks k g1 g2, K1.mat_score gN H.hP H.hQ vs vt uv]; exact x1 k g1 g2)
        (by
          obtain ⟨k, g1, g2, g3⟩ := x2
          exact ⟨k, g1, g2, by rw [ks k g1 g2, K1.mat_score gN H.hP H.hQ vs vt uv]; exact g3⟩)
      refine ⟨?_, ?_⟩
      · simp only [val_bind, val_pure]; exact key
      · simp only [cost_bind, cost_pure]; unfold cNode; omega

/-- **One kernel of a node with two children.** -/
theorem newKer_node (H : NodeHyp n κ h X Y l r P Q p q Z Z' z) (hO : DomGood O invD D) (tog : ToggleStmt) (hh : h ≤ n + 2) {w : δ}
    {L R LT RB : Option δ} (T : KidHyp invD n X Y l r d P Q Z' L R LT RB) (hw : Holds invD n X Y (mat P Q (pts l r Z)) (mat P Q []) w) :
    KerOK invD n X Y P Q (pts l r Z) (pts l r Z') z (cKer D n κ * (h + 1)) (newKer O n X Y z false d p q w L R LT RB) := by
  have hz := H.box
  obtain ⟨a1, a2, a3, a4⟩ := first_pos H.hP H.hX H.hY H.hn H.hp hz.1 hz.2.1
  obtain ⟨b1, b2, b3, b4⟩ := first_key H.hP H.hX H.hY H.hn H.hp hz.2.2.1 hz.2.2.2
  obtain ⟨c1, c2, c3, c4⟩ := first_key H.hQ H.hX H.hY H.hn H.hq hz.2.2.1 hz.2.2.2
  obtain ⟨d1, d2, d3, d4⟩ := first_pos H.hQ H.hX H.hY H.hn H.hq hz.1 hz.2.1
  have B := isRange_of hz H.past H.npast ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ ⟨c1, c2, c3⟩ ⟨d1, d2, d3⟩
  set r₀ := (first (-X) Y fun s => do let x ← p s; return decide (x < z.1)).val with er₀
  set r₁ := (first (-X) Y fun s => do let x ← p s; return decide (z.2 ≤ x + s)).val with er₁
  set s₀ := (first (-X) Y fun s => do let x ← q s; return decide (z.2 ≤ x + s)).val with es₀
  set s₁ := (first (-X) Y fun s => do let x ← q s; return decide (x < z.1)).val with es₁
  have br := B.r; have bs := B.s; have hn := H.hn
  let tp : ℤ → Run Bool := fun s => do let x ← p s; return decide (x < d)
  let tq : ℤ → Run Bool := fun s => do let x ← q s; return decide (x ≤ d)
  have tpv : ∀ s, (tp s).val = true ↔ P s < d := fun s => by simp [tp, (H.hp s).1]
  have tqv : ∀ s, (tq s).val = true ↔ Q s ≤ d := fun s => by simp [tq, (H.hq s).1]
  have upp : K3.Up r₀ (r₁ - 1) tp := fun i j g1 g2 g3 g => by
    rw [tpv] at g ⊢; exact (K1.IsCut.anti H.hP (by omega) g2 (by omega)).trans_lt g
  have upq : K3.Up s₀ (s₁ - 1) tq := fun i j g1 g2 g3 g => by
    rw [tqv] at g ⊢; exact (K1.IsCut.anti H.hQ (by omega) g2 (by omega)).trans g
  have ra := K3.first_range tp (show r₀ ≤ r₁ - 1 + 1 by omega)
  have rc := K3.first_range tq (show s₀ ≤ s₁ - 1 + 1 by omega)
  have ca := K3.first_cost_le (p := tp) (κ := κ) (N := n) (lo := r₀) (hi := r₁ - 1) (by omega) fun i _ _ => by simpa [tp] using (H.hp i).2
  have cc := K3.first_cost_le (p := tq) (κ := κ) (N := n) (lo := s₀) (hi := s₁ - 1) (by omega) fun i _ _ => by simpa [tq] using (H.hq i).2
  have ia := fun s (g1 : r₀ ≤ s) (g2 : s ≤ r₁ - 1) => (tpv s).symm.trans (K3.first_iff upp g1 g2)
  have ic := fun s (g1 : s₀ ≤ s) (g2 : s ≤ s₁ - 1) => (tqv s).symm.trans (K3.first_iff upq g1 g2)
  set a := (first r₀ (r₁ - 1) tp).val with ea
  set c := (first s₀ (s₁ - 1) tq).val with ec
  have gA := inGrid_pts (l := l) (r := d) H.hZ'
  have gB := inGrid_pts (l := d) (r := r) H.hZ'
  obtain ⟨S1, S2⟩ := sides_in H hO gA gB B T.hLT T.hRB ra.1 ra.2 (c := c - 1) (by omega) (by omega)
  obtain ⟨q1, q2⟩ := steps_le H.hX H.hY H.hP H.hQ gA gB hz.2.2 B ((lis_half (l := l) (r := r) l d le_rfl T.hr).trans H.low')
    ((lis_half (l := l) (r := r) d r T.hl le_rfl).trans H.low')
  obtain ⟨r', lam, E, v1, sd1, k1⟩ := sideB_spec hO S1
  obtain ⟨r'', lam', E', v2, sd2, k2⟩ := sideB_spec hO S2
  have new := fun s t (g1 : r₀ ≤ s) (g2 : s ≤ r₁ - 1) (g3 : s₀ ≤ t) (g4 : t ≤ s₁ - 1) =>
    nodeE_spec H hO T B ⟨ra.1, ra.2, ia⟩ ⟨rc.1, rc.2, ic⟩ sd1 sd2 hh g1 g2 g3 g4
  rw [← v1, ← v2] at new
  have ec' : cRead D n κ ≤ cNode D n κ := by unfold cNode; omega
  obtain ⟨o1, o2, o3, o4⟩ := patch_ker (O := O) hO tog H.hX H.hY hn H.hP H.hQ H.PQ (inGrid_pts H.hZ) (inGrid_pts H.hZ') H.flip H.past H.npast B
    H.low H.low' (old := kread O p q (some w)) (w := w)
    (fun s t g1 g2 => (kread_spec (w := some w) hO hn H.hX H.hY H.hp H.hq hw g1 g2).mono ec') new hw
  refine ⟨o1, o2, o3, ?_⟩
  have cost : (newKer O n X Y z false d p q w L R LT RB).cost = _ + (_ + (_ + (_ + (_ + (_ + (_ + (_ + _))))))) := rfl
  rw [cost]
  refine (Nat.add_le_add a4 (Nat.add_le_add b4 (Nat.add_le_add c4 (Nat.add_le_add d4 (Nat.add_le_add ca (Nat.add_le_add cc
    (Nat.add_le_add k1 (Nat.add_le_add k2 o4)))))))).trans ?_
  have w1 := Nat.mul_le_mul_left (cSide D n (cRead D n κ)) (Nat.add_le_add_right q1 1)
  have w2 := Nat.mul_le_mul_left (cSide D n (cRead D n κ)) (Nat.add_le_add_right q2 1)
  have w3 := Nat.mul_le_mul_left (cPatch D n (cNode D n κ)) (show 2 * h + 5 ≤ 5 * (h + 1) by omega)
  have w4 := Nat.le_mul_of_pos_right (lg n * (κ + 1) + 1) (Nat.succ_pos h)
  unfold cKer
  calc _ ≤ 6 * ((lg n * (κ + 1) + 1) * (h + 1)) + 2 * (cSide D n (cRead D n κ) * (h + 1)) + cPatch D n (cNode D n κ) * (5 * (h + 1)) := by
        simp only [Nat.succ_eq_add_one] at w4; omega
    _ = _ := by ring

/-- **One kernel of a leaf**: its entries in the box flip. -/
theorem newKer_leaf (H : NodeHyp n κ h X Y l r P Q p q Z Z' z) (hO : DomGood O invD D) (tog : ToggleStmt) {w : δ} {L R LT RB : Option δ}
    (one : ∀ u v : Point, u.1 < z.1 → u.2 < z.2 → z.1 ≤ v.1 → z.2 ≤ v.2 → score (pts l r Z') u v = 1 - score (pts l r Z) u v)
    (hw : Holds invD n X Y (mat P Q (pts l r Z)) (mat P Q []) w) :
    KerOK invD n X Y P Q (pts l r Z) (pts l r Z') z (cKer D n κ * (h + 1)) (newKer O n X Y z true d p q w L R LT RB) := by
  have hz := H.box
  obtain ⟨a1, a2, a3, a4⟩ := first_pos H.hP H.hX H.hY H.hn H.hp hz.1 hz.2.1
  obtain ⟨b1, b2, b3, b4⟩ := first_key H.hP H.hX H.hY H.hn H.hp hz.2.2.1 hz.2.2.2
  obtain ⟨c1, c2, c3, c4⟩ := first_key H.hQ H.hX H.hY H.hn H.hq hz.2.2.1 hz.2.2.2
  obtain ⟨d1, d2, d3, d4⟩ := first_pos H.hQ H.hX H.hY H.hn H.hq hz.1 hz.2.1
  have B := isRange_of hz H.past H.npast ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ ⟨c1, c2, c3⟩ ⟨d1, d2, d3⟩
  have br := B.r; have bs := B.s
  have ec' : cRead D n κ ≤ cNode D n κ := by unfold cNode; omega
  have old := fun s t g1 g2 => (kread_spec (w := some w) hO H.hn H.hX H.hY H.hp H.hq hw (s := s) (t := t) g1 g2).mono ec'
  have gN := inGrid_pts (l := l) (r := r) H.hZ
  have gN' := inGrid_pts (l := l) (r := r) H.hZ'
  obtain ⟨o1, o2, o3, o4⟩ := patch_ker (O := O) hO tog H.hX H.hY H.hn H.hP H.hQ H.PQ gN gN' H.flip H.past H.npast B
    H.low H.low' (old := kread O p q (some w)) (w := w) (new := fun s t => do let x ← kread O p q (some w) s t; return 1 - x) old
    (fun s t g1 g2 g3 g4 => by
      have vs : IsV X Y s := ⟨by omega, by omega⟩
      have vt : IsV X Y t := ⟨by omega, by omega⟩
      have e1 := (B.src s vs).2 ⟨g1, g2⟩
      have e2 := (B.tgt t vt).2 ⟨g3, g4⟩
      have uv : vertex P s ≤ vertex Q t := ⟨(e1.1.trans_le e2.1).le, (e1.2.trans_le e2.2).le⟩
      have g := old s t vs vt
      refine ⟨?_, by simpa using g.2⟩
      simp only [val_bind, val_pure, g.1]
      rw [K1.mat_score gN H.hP H.hQ vs vt uv, K1.mat_score gN' H.hP H.hQ vs vt uv]
      exact (one _ _ e1.1 e1.2 e2.1 e2.2).symm) hw
  refine ⟨o1, o2, o3, ?_⟩
  have cost : (newKer O n X Y z true d p q w L R LT RB).cost = _ + (_ + (_ + (_ + _))) := rfl
  rw [cost]
  refine (Nat.add_le_add a4 (Nat.add_le_add b4 (Nat.add_le_add c4 (Nat.add_le_add d4 o4)))).trans ?_
  have w3 := Nat.mul_le_mul_left (cPatch D n (cNode D n κ)) (show 2 * h + 5 ≤ 5 * (h + 1) by omega)
  have w4 := Nat.le_mul_of_pos_right (lg n * (κ + 1) + 1) (Nat.succ_pos h)
  unfold cKer
  calc _ ≤ 6 * ((lg n * (κ + 1) + 1) * (h + 1)) + 2 * (cSide D n (cRead D n κ) * (h + 1)) + cPatch D n (cNode D n κ) * (5 * (h + 1)) := by
        simp only [Nat.succ_eq_add_one] at w4; omega
    _ = _ := by ring

end DynLIS.CubeBlock.K6
