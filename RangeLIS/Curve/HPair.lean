import RangeLIS.Curve.HChild

/-!
# Letter H, proofs 9: both children of one layer, after the middle request is solved

**Paper:** `thm:ordered-maxima`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.High

open RangeLIS.Steps
open RangeLIS.BelowHalf.Meet (Rising Mat)

variable {ι σ : Type} {G : Group ι} {E : Reads ι σ} {I : ι → σ → (ℤ → ℤ) → Prop} {F : ℕ} {pr t L : ℕ} {c : ι}

/-- `P` and `Q'` for the two separators. -/
def loP (B : LayerBox) (l : Option Sep) : ℤ := l.elim B.p0 Sep.p
def hiP (B : LayerBox) (r : Option Sep) : ℤ := r.elim B.p1 Sep.p
def loQ (B : LayerBox) (l : Option Sep) : ℤ := l.elim B.p0 Sep.q
def hiQ (B : LayerBox) (r : Option Sep) : ℤ := r.elim B.p1 Sep.q
/-- The hull of `P ∪ Q'`. -/
def loH (B : LayerBox) (l : Option Sep) : ℤ := min (loP B l) (loQ B l)
def hiH (B : LayerBox) (r : Option Sep) : ℤ := max (hiP B r) (hiQ B r)

/-- **The charge** of a block at its middle request `i`: oscillations only. -/
def chOf (G : Group ι) (c : ι) (i : ℤ) (l r : Option Sep) (k : Option (Kept σ)) : ℕ :=
  if (G.box c).a ≤ i ∧ i < (G.box c).e then
    match k with
    | some _ => oscN (loP (G.box c) l) (hiP (G.box c) r) (G.g c i)
    | none => 2 * oscN (loH (G.box c) l) (hiH (G.box c) r) (G.g c i) + (l.elim 0 fun l' => oscN (loH (G.box c) l) (hiH (G.box c) r) (G.g c l'.i)) + (r.elim 0 fun r' => oscN (loH (G.box c) l) (hiH (G.box c) r) (G.g c r'.i))
  else 0

/-- The load of a block: potential and charge.  All costs of the block are at most a multiple of it. -/
def loadOf (G : Group ι) (c : ι) (i : ℤ) (l r : Option Sep) (k : Option (Kept σ)) : ℕ := potOf G c l r k + chOf G c i l r k

theorem oscN_eq {lo hi : ℤ} {f : ℤ → ℤ} (h : lo ≤ hi) : (oscN lo hi f : ℤ) = osc lo hi f := Int.toNat_of_nonneg (osc_nonneg h)

section

variable (h : G.Ok t) (hc : c ∈ G.vis) (hE : E.Good G I F pr)
include h hc hE

/-- **A child of a block of the meeting case.** -/
theorem child_none {l r : Sep} (hl : SepOk G c l) (hr : SepOk G c r) (lr : l.i < r.i) {u v : ℤ} (u0 : (G.box c).p0 ≤ u) (v0 : v ≤ (G.box c).p1) (a1 : u ≤ l.p) (a2 : u ≤ l.q) (a3 : r.p ≤ v) (a4 : r.q ≤ v)
    (hL : oscN u v (G.g c l.i) + oscN u v (G.g c r.i) + 2 ≤ 2 ^ L) :
    let k := child E G.box G.j L c none (some l) (some r)
    KeepOk G I c (some l) (some r) k.val ∧ potOf G c (some l) (some r) k.val ≤ oscN u v (G.g c l.i) + oscN u v (G.g c r.i) ∧ k.cost ≤ pr + (oscN u v (G.g c l.i) + oscN u v (G.g c r.i) + 2) * (4 * pr + 1) := by
  have m := h.sep_mono hc hl hr lr.le
  have uv : u ≤ v := by omega
  have dl := h.dfc_hull hc hl u0 v0 a1 (by omega) a2 (by omega)
  have dr := h.dfc_hull hc hr u0 v0 (by omega) a3 (by omega) a4
  have nl := G.dfc_nonneg (i := l.i) hl.p.1 hl.p.2
  have nr := G.dfc_nonneg (i := r.i) hr.p.1 hr.p.2
  have ol := osc_sub (f := G.g c l.i) a1 a3 m.1
  have or := osc_sub (f := G.g c r.i) a1 a3 m.1
  have el := oscN_eq (f := G.g c l.i) uv
  have er := oscN_eq (f := G.g c r.i) uv
  have main : ∀ b s, Orient b s l r → Side b s l.p r.p → let k := child E G.box G.j L c none (some l) (some r)
      KeepOk G I c (some l) (some r) k.val ∧ potOf G c (some l) (some r) k.val ≤ oscN u v (G.g c l.i) + oscN u v (G.g c r.i) ∧ k.cost ≤ pr + (oscN u v (G.g c l.i) + oscN u v (G.g c r.i) + 2) * (4 * pr + 1) := fun b s O S => by
    have hX : G.dfc c b.i b.p + G.dfc c s.i s.p ≤ (oscN u v (G.g c l.i) + oscN u v (G.g c r.i) : ℕ) := by
      rcases O with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> push_cast <;> omega
    have hp : G.phi c b s l.p r.p ≤ (oscN u v (G.g c l.i) + oscN u v (G.g c r.i) : ℕ) := by
      unfold Group.phi
      rcases O with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> push_cast <;> omega
    obtain ⟨g1, g2⟩ := renew_none (L := L) h hc hl hr lr O S hE hX hL
    have pt := Orient.pot h hc hl hr lr O S (renew E G.box G.j L c b.i l r none).val
    dsimp only
    rw [Orient.child h hc hl hr lr O S none]
    simp only [val_bind, cost_bind, val_pure, cost_pure]
    exact ⟨⟨b, s, O, S, g1⟩, by omega, by omega⟩
  by_cases k1 : r.q < l.p
  · exact main r l (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl, lr.le, k1⟩)
  · by_cases k2 : r.p < l.q
    · exact main l r (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl, lr.le, k2⟩)
    · have e : child E G.box G.j L c none (some l) (some r) = pure none := by
        unfold child
        dsimp only
        rw [if_neg k1, if_neg k2]
      dsimp only
      rw [e]
      exact ⟨⟨not_lt.1 k1, not_lt.1 k2⟩, Nat.zero_le _, Nat.zero_le _⟩

/-- **Both children of a layer.** -/
theorem child_pair {l r : Option Sep} {m : Sep} {k : Option (Kept σ)} (hl : ∀ s, l = some s → SepOk G c s ∧ s.i < m.i) (hr : ∀ s, r = some s → SepOk G c s ∧ m.i < s.i) (hm : SepOk G c m) (hk : KeepOk G I c l r k)
    (hP : (G.box c).p1 - (G.box c).p0 + 2 ≤ 2 ^ L) (hL : 2 * loadOf G c m.i l r k + 2 ≤ 2 ^ L) :
    let kl := child E G.box G.j L c k l (some m)
    let kr := child E G.box G.j L c k (some m) r
    KeepOk G I c l (some m) kl.val ∧ KeepOk G I c (some m) r kr.val ∧ potOf G c l (some m) kl.val + potOf G c (some m) r kr.val ≤ loadOf G c m.i l r k ∧ kl.cost + kr.cost ≤ (loadOf G c m.i l r k + 1) * childK L pr := by
  have req : (G.box c).a ≤ m.i ∧ m.i < (G.box c).e := hm.req
  unfold loadOf at hL ⊢
  rcases k with - | k
  · -- the meeting case
    have ch : chOf G c m.i l r (none : Option (Kept σ)) = 2 * oscN (loH (G.box c) l) (hiH (G.box c) r) (G.g c m.i) + (l.elim 0 fun l' => oscN (loH (G.box c) l) (hiH (G.box c) r) (G.g c l'.i)) + (r.elim 0 fun r' => oscN (loH (G.box c) l) (hiH (G.box c) r) (G.g c r'.i)) := by
      unfold chOf; rw [if_pos req]
    have mp := hm.p
    have mq := hm.win.1.1
    have a : (G.box c).p0 ≤ loH (G.box c) l ∧ loH (G.box c) l ≤ m.p ∧ loH (G.box c) l ≤ m.q ∧ ∀ s, l = some s → loH (G.box c) l ≤ s.p ∧ loH (G.box c) l ≤ s.q := by
      unfold loH loP loQ
      rcases l with - | l
      · simp only [Option.elim_none, min_self]
        exact ⟨le_rfl, mp.1, mq.1, fun s e => by simp at e⟩
      · obtain ⟨g1, g2⟩ := hl l rfl
        have := h.sep_mono hc g1 hm g2.le
        have := g1.p; have := g1.win.1.1
        simp only [Option.elim_some]
        exact ⟨by omega, by omega, by omega, fun s e => by cases e; omega⟩
    have z : hiH (G.box c) r ≤ (G.box c).p1 ∧ m.p ≤ hiH (G.box c) r ∧ m.q ≤ hiH (G.box c) r ∧ ∀ s, r = some s → s.p ≤ hiH (G.box c) r ∧ s.q ≤ hiH (G.box c) r := by
      unfold hiH hiP hiQ
      rcases r with - | r
      · simp only [Option.elim_none, max_self]
        exact ⟨le_rfl, mp.2, mq.2, fun s e => by simp at e⟩
      · obtain ⟨g1, g2⟩ := hr r rfl
        have := h.sep_mono hc hm g1 g2.le
        have := g1.p; have := g1.win.1.1
        simp only [Option.elim_some]
        exact ⟨by omega, by omega, by omega, fun s e => by cases e; omega⟩
    rw [ch] at hL ⊢
    set u := loH (G.box c) l
    set v := hiH (G.box c) r
    have left : KeepOk G I c l (some m) (child E G.box G.j L c none l (some m)).val ∧ potOf G c l (some m) (child E G.box G.j L c none l (some m)).val ≤ (l.elim 0 fun l' => oscN u v (G.g c l'.i)) + oscN u v (G.g c m.i) ∧
        (child E G.box G.j L c none l (some m)).cost ≤ pr + ((l.elim 0 fun l' => oscN u v (G.g c l'.i)) + oscN u v (G.g c m.i) + 2) * (4 * pr + 1) := by
      rcases l with - | l
      · exact ⟨trivial, Nat.zero_le _, Nat.zero_le _⟩
      · obtain ⟨g1, g2⟩ := hl l rfl
        have := a.2.2.2 l rfl
        exact child_none h hc hE g1 hm g2 a.1 z.1 this.1 this.2 z.2.1 z.2.2.1 (by simp only [Option.elim_some] at hL; omega)
    have right : KeepOk G I c (some m) r (child E G.box G.j L c none (some m) r).val ∧ potOf G c (some m) r (child E G.box G.j L c none (some m) r).val ≤ oscN u v (G.g c m.i) + (r.elim 0 fun r' => oscN u v (G.g c r'.i)) ∧
        (child E G.box G.j L c none (some m) r).cost ≤ pr + (oscN u v (G.g c m.i) + (r.elim 0 fun r' => oscN u v (G.g c r'.i)) + 2) * (4 * pr + 1) := by
      rcases r with - | r
      · exact ⟨trivial, Nat.zero_le _, Nat.zero_le _⟩
      · obtain ⟨g1, g2⟩ := hr r rfl
        have := z.2.2.2 r rfl
        exact child_none h hc hE hm g1 g2 a.1 z.1 a.2.1 a.2.2.1 this.1 this.2 (by simp only [Option.elim_some] at hL; omega)
    refine ⟨left.1, right.1, by omega, ?_⟩
    have c1 := left.2.2
    have c2 := right.2.2
    generalize (l.elim 0 fun l' => oscN u v (G.g c l'.i)) = x at *
    generalize (r.elim 0 fun r' => oscN u v (G.g c r'.i)) = y at *
    generalize oscN u v (G.g c m.i) = z at *
    have e : (x + z + 2) * (4 * pr + 1) + (z + y + 2) * (4 * pr + 1) = (2 * z + x + y + 4) * (4 * pr + 1) := by ring
    have : (potOf G c l r (none : Option (Kept σ)) + (2 * z + x + y) + 1) * childK L pr = (potOf G c l r (none : Option (Kept σ)) + (2 * z + x + y) + 1) * (unitK L pr + 28 * pr + 15) + (potOf G c l r (none : Option (Kept σ)) + (2 * z + x + y) + 1) * (4 * pr + 1) := by unfold childK; ring
    have m1 : (2 * z + x + y + 1) * (4 * pr + 1) ≤ (potOf G c l r (none : Option (Kept σ)) + (2 * z + x + y) + 1) * (4 * pr + 1) := Nat.mul_le_mul_right _ (by omega)
    have m2 : 1 * (unitK L pr + 28 * pr + 15) ≤ (potOf G c l r (none : Option (Kept σ)) + (2 * z + x + y) + 1) * (unitK L pr + 28 * pr + 15) := Nat.mul_le_mul_right _ (by omega)
    have e3 : (2 * z + x + y + 4) * (4 * pr + 1) = (2 * z + x + y + 1) * (4 * pr + 1) + 3 * (4 * pr + 1) := by ring
    omega
  · -- the disjoint case
    rcases l with - | l
    · exact hk.elim
    rcases r with - | r
    · exact hk.elim
    obtain ⟨b, s, O, S, hk⟩ := hk
    obtain ⟨hl, l1⟩ := hl l rfl
    obtain ⟨hr, r1⟩ := hr r rfl
    have lr := l1.trans r1
    obtain ⟨⟨hb, hs⟩, n1, n2, n3, n4, lp, -⟩ := Orient.ok h hc hl hr lr O
    have pt := Orient.pot h hc hl hr lr O S k
    have ch : chOf G c m.i (some l) (some r) (some k) = oscN l.p r.p (G.g c m.i) := by unfold chOf; rw [if_pos req]; rfl
    have eo := oscN_eq (f := G.g c m.i) lp
    have ps := h.phi_nonneg hc hb hs S
    rw [ch] at hL ⊢
    obtain ⟨d, q1, q2⟩ := h.sides hc hb hs S hm (by omega) (by omega)
    set X := potOf G c (some l) (some r) (some k) + oscN l.p r.p (G.g c m.i) with hX
    have cost : ∀ x y : ℕ, x ≤ 1 + 4 * pr + X * unitK L pr + (2 * X + 2) * (4 * pr + 1) → y ≤ (X + 2) * (4 * pr + 1) → x + y ≤ (X + 1) * childK L pr := fun x y hx hy => by
      have e : (X + 1) * childK L pr = X * unitK L pr + unitK L pr + 3 * (X * (4 * pr + 1)) + X * (20 * pr + 13) + 32 * pr + 16 := by unfold childK; ring
      have e1 : (2 * X + 2) * (4 * pr + 1) = 2 * (X * (4 * pr + 1)) + 2 * (4 * pr + 1) := by ring
      have e2 : (X + 2) * (4 * pr + 1) = X * (4 * pr + 1) + 2 * (4 * pr + 1) := by ring
      omega
    rcases O with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨-, -, d1, d2, -⟩ | ⟨-, -, -, -, x, -⟩ := d
      swap; · omega
      have O1 : Orient m s s m := Or.inl ⟨rfl, rfl⟩
      have O2 : Orient b m m b := Or.inl ⟨rfl, rfl⟩
      obtain ⟨g1, g2⟩ := renew_new (L := L) h hc hl hr lr (Or.inl ⟨rfl, rfl⟩) S hm l1 r1 hk hE O1 l1 (X := X) (by omega) hL hP
      obtain ⟨g3, g4⟩ := renew_keep (L := L) h hc hl hr lr (Or.inl ⟨rfl, rfl⟩) S hm l1 r1 hk hE O2 r1 (X := X) (by omega) (by omega)
      have p1 := Orient.pot h hc hl hm l1 O1 d1 (renew E G.box G.j L c m.i s m (some k)).val
      have p2 := Orient.pot h hc hm hr r1 O2 d2 (renew E G.box G.j L c b.i m b (some k)).val
      have sp := h.phi_split hc hb hs S hm (by omega) (by omega) (le_refl s.p) q1 q2 q1 q2 (le_refl b.p)
      dsimp only
      rw [Orient.child h hc hl hm l1 O1 d1 (some k), Orient.child h hc hm hr r1 O2 d2 (some k)]
      simp only [val_bind, cost_bind, val_pure, cost_pure]
      exact ⟨⟨m, s, O1, d1, g1⟩, ⟨b, m, O2, d2, g3⟩, by omega, cost _ _ g2 g4⟩
    · obtain ⟨-, -, -, -, x, -⟩ | ⟨-, -, d1, d2, -⟩ := d
      · omega
      have O1 : Orient m s m s := Or.inr ⟨rfl, rfl⟩
      have O2 : Orient b m b m := Or.inr ⟨rfl, rfl⟩
      obtain ⟨g1, g2⟩ := renew_new (L := L) h hc hl hr lr (Or.inr ⟨rfl, rfl⟩) S hm l1 r1 hk hE O1 r1 (X := X) (by omega) hL hP
      obtain ⟨g3, g4⟩ := renew_keep (L := L) h hc hl hr lr (Or.inr ⟨rfl, rfl⟩) S hm l1 r1 hk hE O2 l1 (X := X) (by omega) (by omega)
      have p1 := Orient.pot h hc hm hr r1 O1 d1 (renew E G.box G.j L c m.i m s (some k)).val
      have p2 := Orient.pot h hc hl hm l1 O2 d2 (renew E G.box G.j L c b.i b m (some k)).val
      have sp := h.phi_split hc hb hs S hm (by omega) (by omega) q1 q2 (le_refl s.p) (le_refl b.p) q1 q2
      dsimp only
      rw [Orient.child h hc hm hr r1 O1 d1 (some k), Orient.child h hc hl hm l1 O2 d2 (some k)]
      simp only [val_bind, cost_bind, val_pure, cost_pure]
      exact ⟨⟨b, m, O2, d2, g3⟩, ⟨m, s, O1, d1, g1⟩, by omega, by have := cost _ _ g2 g4; omega⟩

end

end RangeLIS.Curve.High
