import RangeLIS.Curve.RPlaces
import RangeLIS.Curve.RStripe
import RangeLIS.BelowHalf.StoreArr

/-!
# R1, a sum of comparisons: the walks in the tree

**Paper:** `lem:signed`, `lem:history`.

`descend_spec`: one comparison.  At the places whose box is constant the lazy sum gets the constant, at the others the flag is set; the price is one visit of the root and two for every failure.
`all_spec`: all comparisons, one after the other.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat)
open RangeLIS.BelowHalf.Store (Cold Vec Table VecGood TableGood)
open DynLIS.CubeOuter (Price lg)

open Classical in
/-- The lazy sums after a comparison with `D` on the places `x … y`. -/
noncomputable def vOut (D : Mat) (B : ℤ → Box) (x y : ℤ) (v : ℤ → ℤ) (z : ℤ) : ℤ := if (x ≤ z ∧ z ≤ y) ∧ Flat D (B z) then v z + D (B z).r₁ (B z).c₁ else v z

open Classical in
/-- The flags. -/
noncomputable def fOut (D : Mat) (B : ℤ → Box) (x y : ℤ) (f : ℤ → ℤ) (z : ℤ) : ℤ := if (x ≤ z ∧ z ≤ y) ∧ ¬ Flat D (B z) then 1 else f z

variable {P₁ : Price} {N κ g : ℕ} {r₀ r₁ c₀ c₁ M : ℤ} {B : ℤ → Box} {T : Table Box} {t : BoxTest} {D : Mat}

/-- The stores are for `v` and `f`. -/
def Sums.Is (s : Sums) (M : ℤ) (v f : ℤ → ℤ) : Prop := Vec.Is False (fun _ => 0) 0 M s.V v ∧ Vec.Is False (fun _ => 0) 0 M s.F f

theorem descend_spec (h₁ : VecGood Vec.Is P₁) (h0 : 0 ≤ M) (hN : M ≤ N) (hT : ∀ z, 0 ≤ z → z ≤ M → (T.get z).val = some (B z) ∧ (T.get z).cost ≤ g)
    (hB : Laid (full r₀ r₁ c₀ c₁) M B) (ht : Exact t (full r₀ r₁ c₀ c₁) D κ) :
    ∀ (d : ℕ) (x y : ℤ) (s : Sums) (v f : ℤ → ℤ), 0 ≤ x → x ≤ y → y ≤ M → y - x + 1 ≤ 2 ^ d → s.Is M v f →
      (descendT T t (d + 1) x y s).val.Is M (vOut D B x y v) (fOut D B x y f) ∧ (descendT T t (d + 1) x y s).cost ≤ (1 + 2 * g + κ + P₁.unit N 0) * (1 + 2 * fails D B (d + 1) x y) := by
  classical
  intro d
  induction d with
  | zero =>
    intro x y s v f hx hxy hy hd hs
    obtain rfl : x = y := by simp only [pow_zero] at hd; omega
    exact one x x s v f hx le_rfl hy hs (Or.inl rfl)
  | succ d ih =>
    intro x y s v f hx hxy hy hd hs
    by_cases e : x = y ∨ Flat D (hull B x y)
    · exact one x y s v f hx hxy hy hs e
    · obtain ⟨e1, e2⟩ := not_or.1 e
      obtain ⟨a1, a2⟩ := hT x hx (by omega)
      obtain ⟨b1, b2⟩ := hT y (by omega) hy
      obtain ⟨t1, t2⟩ := ht _ (hull_in hB hx hxy hy).1
      have o : (t (hull B x y)).val = none := by
        cases h : (t (hull B x y)).val with
        | none => rfl
        | some c => exact absurd ⟨c, (t1 c).1 h⟩ e2
      rw [pow_succ] at hd
      obtain ⟨l1, l2⟩ := ih x ((x + y) / 2) s v f hx (by omega) (by omega) (by omega) hs
      obtain ⟨u1, u2⟩ := ih ((x + y) / 2 + 1) y _ _ _ (by omega) (by omega) hy (by omega) l1
      rw [descendT]
      simp only [val_bind, cost_bind, cost_tick, a1, b1]
      rw [show (⟨(B x).r₁, (B y).r₂, (B x).c₁, (B y).c₂⟩ : Box) = hull B x y from rfl]
      simp only [o, if_neg e1, val_bind, cost_bind]
      constructor
      · refine ⟨u1.1.congr fun z _ _ => ?_, u1.2.congr fun z _ _ => ?_⟩
        · unfold vOut
          by_cases c : Flat D (B z) <;> simp only [c, and_true, and_false, if_false]
          split_ifs <;> first | rfl | (exfalso; omega)
        · unfold fOut
          by_cases c : Flat D (B z) <;> simp only [c, not_true, not_false_eq_true, and_true, and_false, if_false]
          split_ifs <;> first | rfl | (exfalso; omega)
      · have ef : fails D B (d + 1 + 1) x y = 1 + fails D B (d + 1) x ((x + y) / 2) + fails D B (d + 1) ((x + y) / 2 + 1) y := by rw [fails, if_neg e2, if_neg e1]
        rw [ef]
        set C := 1 + 2 * g + κ + P₁.unit N 0
        have : C * (1 + 2 * (1 + fails D B (d + 1) x ((x + y) / 2) + fails D B (d + 1) ((x + y) / 2 + 1) y)) =
            C + C * (1 + 2 * fails D B (d + 1) x ((x + y) / 2)) + C * (1 + 2 * fails D B (d + 1) ((x + y) / 2 + 1) y) := by ring
        rw [this]; omega
where
  /-- a node where the walk ends -/
  one {d : ℕ} (x y : ℤ) (s : Sums) (v f : ℤ → ℤ) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ M) (hs : s.Is M v f) (e : x = y ∨ Flat D (hull B x y)) :
      (descendT T t (d + 1) x y s).val.Is M (vOut D B x y v) (fOut D B x y f) ∧ (descendT T t (d + 1) x y s).cost ≤ (1 + 2 * g + κ + P₁.unit N 0) * (1 + 2 * fails D B (d + 1) x y) := by
    classical
    obtain ⟨a1, a2⟩ := hT x hx (by omega)
    obtain ⟨b1, b2⟩ := hT y (by omega) hy
    obtain ⟨hh, hz⟩ := hull_in hB hx hxy hy
    obtain ⟨t1, t2⟩ := ht _ hh
    have gV := (h₁ N 0 0 M zeroCold _ h0 (by omega) zero_reads).2 False s.V v (fun h => h.elim) hs.1
    have gF := (h₁ N 0 0 M zeroCold _ h0 (by omega) zero_reads).2 False s.F f (fun h => h.elim) hs.2
    rw [descendT]
    simp only [val_bind, cost_bind, cost_tick, a1, b1]
    rw [show (⟨(B x).r₁, (B y).r₂, (B x).c₁, (B y).c₂⟩ : Box) = hull B x y from rfl]
    have le : (1 + 2 * g + κ + P₁.unit N 0) * 1 ≤ (1 + 2 * g + κ + P₁.unit N 0) * (1 + 2 * fails D B (d + 1) x y) := Nat.mul_le_mul_left _ (by omega)
    cases h : (t (hull B x y)).val with
    | some c =>
      have hc := (t1 c).1 h
      obtain ⟨p1, p2⟩ := gV.2.1 x y c
      have val : ∀ z, x ≤ z → z ≤ y → Flat D (B z) ∧ D (B z).r₁ (B z).c₁ = c := fun z z1 z2 =>
        ⟨⟨c, fun p j q => hc p j (hz z z1 z2 p j q)⟩, hc _ _ (hz z z1 z2 _ _ ⟨⟨le_rfl, (hB.box z (by omega) (by omega)).1.1⟩, le_rfl, (hB.box z (by omega) (by omega)).1.2⟩)⟩
      simp only [val_bind, val_pure, cost_bind, cost_pure]
      refine ⟨⟨p1.congr fun z _ _ => ?_, hs.2.congr fun z _ _ => ?_⟩, by omega⟩
      · unfold vOut
        by_cases i : x ≤ z ∧ z ≤ y
        · rw [if_pos i, if_pos ⟨i, (val z i.1 i.2).1⟩, (val z i.1 i.2).2]
        · rw [if_neg i, if_neg fun q => i q.1]
      · unfold fOut
        rw [if_neg fun q => q.2 (val z q.1.1 q.1.2).1]
    | none =>
      have nf : ¬ Flat D (hull B x y) := fun ⟨c, hc⟩ => by rw [(t1 c).2 hc] at h; exact absurd h (by simp)
      obtain rfl := e.resolve_right nf
      have eh : hull B x x = B x := rfl
      obtain ⟨p1, p2⟩ := gF.2.2.1 x x 1
      simp only [if_true, val_bind, val_pure, cost_bind, cost_pure]
      rw [eh] at nf
      refine ⟨⟨hs.1.congr fun z _ _ => ?_, p1.congr fun z _ _ => ?_⟩, by omega⟩
      · unfold vOut
        have : ¬ ((x ≤ z ∧ z ≤ x) ∧ Flat D (B z)) := fun ⟨q1, q2⟩ => by
          obtain rfl : z = x := by omega
          exact nf q2
        rw [if_neg this]
      · unfold fOut
        by_cases i : x ≤ z ∧ z ≤ x
        · obtain rfl : z = x := by omega
          rw [if_pos i, if_pos ⟨i, nf⟩]
        · rw [if_neg i, if_neg fun q => i q.1]

/-- All comparisons.  A place keeps its flag; it gets one if a comparison is not constant there; else the lazy sum has all constants. -/
theorem all_spec (h₁ : VecGood Vec.Is P₁) (h0 : 0 ≤ M) (hN : M ≤ N) (hT : ∀ z, 0 ≤ z → z ≤ M → (T.get z).val = some (B z) ∧ (T.get z).cost ≤ g)
    (hB : Laid (full r₀ r₁ c₀ c₁) M B) {d : ℕ} (hd : M + 1 ≤ 2 ^ d) :
    ∀ (ts : List BoxTest) (Ds : List (Mat × ℕ)) (s : Sums) (v f : ℤ → ℤ), List.Forall₂ (fun t D => Exact t (full r₀ r₁ c₀ c₁) D.1 κ ∧ Masks (full r₀ r₁ c₀ c₁) D.2 D.1 ∧ 1 ≤ D.2) ts Ds → s.Is M v f →
      (∃ v' f', (allT T (d + 1) M ts s).val.Is M v' f' ∧ ∀ z, 0 ≤ z → z ≤ M → ((∀ D ∈ Ds, Flat D.1 (B z)) → f' z = f z ∧ v' z = v z + matSum Ds (B z).r₁ (B z).c₁) ∧
        ((∃ D ∈ Ds, ¬ Flat D.1 (B z)) → f' z = 1) ∧ (f z = 1 → f' z = 1)) ∧
      (allT T (d + 1) M ts s).cost ≤ (1 + 2 * g + κ + P₁.unit N 0) * (4 * d + 6) * countSum Ds + 1
  | _, _, s, v, f, .nil, hs => ⟨⟨v, f, hs, fun z _ _ => ⟨fun _ => ⟨rfl, by simp [matSum]⟩, fun ⟨D, h, _⟩ => absurd h List.not_mem_nil, fun h => h⟩⟩, by simp [allT]⟩
  | _, _, s, v, f, .cons (a := t) (b := D) (l₁ := ts) (l₂ := Ds) ⟨ht, hD, hk⟩ hts, hs => by
    classical
    obtain ⟨p1, p2⟩ := descend_spec h₁ h0 hN hT hB ht d 0 M s v f le_rfl h0 le_rfl (by omega) hs
    obtain ⟨⟨v', f', q1, q2⟩, q3⟩ := all_spec h₁ h0 hN hT hB hd ts Ds _ _ _ hts p1
    simp only [allT, val_bind, cost_bind, cost_tick]
    refine ⟨⟨v', f', q1, fun z z1 z2 => ?_⟩, ?_⟩
    · obtain ⟨r1, r2, r3⟩ := q2 z z1 z2
      refine ⟨fun h => ?_, fun ⟨E, h1, h2⟩ => ?_, fun h => r3 ?_⟩
      · obtain ⟨u1, u2⟩ := r1 fun E hE => h E (List.mem_cons_of_mem _ hE)
        have fl := h D List.mem_cons_self
        rw [u1, u2]
        unfold fOut vOut
        rw [if_neg fun q => q.2 fl, if_pos ⟨⟨z1, z2⟩, fl⟩]
        refine ⟨rfl, ?_⟩
        simp only [matSum, List.map_cons, List.sum_cons]; ring
      · rcases List.mem_cons.1 h1 with rfl | h1
        · refine r3 ?_
          unfold fOut
          rw [if_pos ⟨⟨z1, z2⟩, h2⟩]
        · exact r2 ⟨E, h1, h2⟩
      · unfold fOut
        split_ifs
        · rfl
        · exact h
    · have w := fails_le hD hB (d + 1) le_rfl h0 le_rfl
      set C := 1 + 2 * g + κ + P₁.unit N 0
      have ec : countSum (D :: Ds) = D.2 + countSum Ds := by simp only [countSum, List.map_cons, List.sum_cons]
      have e1 : C * (4 * d + 6) * countSum (D :: Ds) = C * (4 * (d + 1) * D.2) + C * (2 * D.2) + C * (4 * d + 6) * countSum Ds := by rw [ec]; ring
      have e2 : C * (1 + 2 * fails D.1 B (d + 1) 0 M) ≤ C * (1 + 4 * (d + 1) * D.2) := Nat.mul_le_mul_left _ (by
        have : (d + 1) * (2 * D.2) * 2 = 4 * (d + 1) * D.2 := by ring
        omega)
      have e3 : C * (1 + 4 * (d + 1) * D.2) = C + C * (4 * (d + 1) * D.2) := by ring
      have e4 : C * 2 ≤ C * (2 * D.2) := Nat.mul_le_mul_left _ (by omega)
      have e5 : 1 ≤ C := by simp only [C]; omega
      omega

end RangeLIS.Curve
