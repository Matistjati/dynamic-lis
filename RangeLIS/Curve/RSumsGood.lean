import RangeLIS.Curve.RSums
import RangeLIS.Curve.RRect

/-!
# R1, a sum of comparisons: the whole program on a list of boxes, `sumT_spec`

**Paper:** `lem:signed`, `lem:history`.

The theorems `sumGood` and `comparisonGood` are in `RIndexGood.lean`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat)
open RangeLIS.BelowHalf.Store (Cold Vec Table VecGood TableGood vecGood tableGood)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (Cheap)

variable {P₁ P₂ : Price} {N κ : ℕ} {r₀ r₁ c₀ c₁ M : ℤ}

/-- The table of the boxes. -/
theorem rFill_spec (h₂ : TableGood Table.Is P₂) (h0 : 0 ≤ M) (hN : M ≤ N) : ∀ (I : List (ℤ × Box)) (T : Table Box) (F : ℤ → Option Box), Table.Is 0 M T F → (∀ x ∈ I, 0 ≤ x.1 ∧ x.1 ≤ M) →
    ∃ F', Table.Is 0 M (rFillT T I).val F' ∧ (∀ z o, (F z = o ∨ ∃ x ∈ I, x.1 = z) → (∀ x ∈ I, x.1 = z → some x.2 = o) → F' z = o) ∧ (rFillT T I).cost ≤ (P₂.unit N 0 + 1) * I.length + 1
  | [], T, F, h, _ => ⟨F, h, fun z o h1 _ => h1.resolve_right fun ⟨x, hx, _⟩ => absurd hx List.not_mem_nil, by simp [rFillT]⟩
  | x :: I, T, F, h, hI => by
    have p := ((h₂ Box N 0 M h0 (by omega)).2 T F h x.1 (hI x List.mem_cons_self).1 (hI x List.mem_cons_self).2).2 x.2
    obtain ⟨F', q1, q2, q3⟩ := rFill_spec h₂ h0 hN I _ _ p.1 fun y hy => hI y (List.mem_cons_of_mem _ hy)
    refine ⟨F', q1, fun z o h1 h2 => q2 z o ?_ fun y hy => h2 y (List.mem_cons_of_mem _ hy), ?_⟩
    · by_cases e : z = x.1
      · exact Or.inl ((if_pos e).trans (h2 x List.mem_cons_self e.symm))
      · rcases h1 with h1 | ⟨y, hy, e'⟩
        · exact Or.inl ((if_neg e).trans h1)
        · rcases List.mem_cons.1 hy with rfl | hy
          · exact absurd e'.symm e
          · exact Or.inr ⟨y, hy, e'⟩
    · simp only [rFillT, cost_bind, cost_tick, List.length_cons]
      have : (P₂.unit N 0 + 1) * (I.length + 1) = (P₂.unit N 0 + 1) * I.length + (P₂.unit N 0 + 1) := by ring
      have := p.2
      omega

/-- The answers. -/
theorem out_spec (h₁ : VecGood Vec.Is P₁) (h0 : 0 ≤ M) (hN : M ≤ N) {s : Sums} {v f : ℤ → ℤ} (hs : s.Is M v f) : ∀ I : List (ℤ × Box), (∀ x ∈ I, 0 ≤ x.1 ∧ x.1 ≤ M) →
    (outT s I).val = I.map (fun x => if f x.1 = 0 then some (v x.1) else none) ∧ (outT s I).cost ≤ (2 * P₁.unit N 0 + 1) * I.length + 1
  | [], _ => ⟨rfl, by simp [outT]⟩
  | x :: I, hI => by
    obtain ⟨x1, x2⟩ := hI x List.mem_cons_self
    have a := ((h₁ N 0 0 M zeroCold _ h0 (by omega) zero_reads).2 False s.F f (fun h => h.elim) hs.2).1 x.1 x1 x2
    have b := ((h₁ N 0 0 M zeroCold _ h0 (by omega) zero_reads).2 False s.V v (fun h => h.elim) hs.1).1 x.1 x1 x2
    obtain ⟨c1, c2⟩ := out_spec h₁ h0 hN hs I fun y hy => hI y (List.mem_cons_of_mem _ hy)
    refine ⟨by simp only [outT, val_bind, val_pure, a.1, b.1, c1, List.map_cons], ?_⟩
    simp only [outT, cost_bind, cost_tick, cost_pure, List.length_cons]
    have : (2 * P₁.unit N 0 + 1) * (I.length + 1) = (2 * P₁.unit N 0 + 1) * I.length + (2 * P₁.unit N 0 + 1) := by ring
    omega

open Classical in
/-- The answer that a box has to get. -/
noncomputable def verdict (Ds : List (Mat × ℕ)) (b : Box) : Option ℤ := if ∀ D ∈ Ds, Flat D.1 b then some (matSum Ds b.r₁ b.c₁) else none

/-- The price of a list, for each box and one, and for each event. -/
def sumC (P₁ P₂ : Price) (n κ : ℕ) : ℕ := (2 + 2 * P₂.unit (4 * n) 0 + κ + P₁.unit (4 * n) 0) * (4 * lg (4 * n) + 10) + 2 * P₂.unit (4 * n) 0 + 4 * P₁.unit (4 * n) 0 + lg (4 * n) + 12

variable {n : ℕ}

/-- **The program `sumT`.** -/
theorem sumT_spec (h₁ : VecGood Vec.Is P₁) (h₂ : TableGood Table.Is P₂) (hr : r₁ - r₀ ≤ n) (hc : c₁ - c₀ ≤ n) {ts : List BoxTest} {Ds : List (Mat × ℕ)}
    (hts : List.Forall₂ (fun t D => Exact t (full r₀ r₁ c₀ c₁) D.1 κ ∧ Masks (full r₀ r₁ c₀ c₁) D.2 D.1 ∧ 1 ≤ D.2) ts Ds) {L : List Box} (hL : Ordered L) (hin : ∀ b ∈ L, b.In (full r₀ r₁ c₀ c₁)) :
    (sumT ts L).val = L.map (verdict Ds) ∧ (sumT ts L).cost ≤ sumC P₁ P₂ n κ * (L.length + 1) + sumC P₁ P₂ n κ * countSum Ds := by
  classical
  match L with
  | [] => exact ⟨rfl, by simp only [sumT, cost_pure]; exact Nat.zero_le _⟩
  | b :: L =>
    obtain ⟨M, B, h⟩ := places_spec L b 0 hL fun x hx => (hin x hx).1
    have eI : (placesT b 0 (b :: L)).val = (0, b) :: (placesT b 0 L).val := by simp only [placesT, val_bind, val_pure, and_self, if_true]
    set I := (placesT b 0 (b :: L)).val with hI
    have eM : (rLastT 0 I).val = M := by rw [eI]; simp only [rLastT, val_bind]; exact h.last
    have mem : ∀ x ∈ I, (0 ≤ x.1 ∧ x.1 ≤ M) ∧ x.2 = B x.1 := by
      rw [eI]; intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨⟨le_rfl, h.range⟩, h.first.symm⟩
      · exact h.mem x hx
    have onto : ∀ z, 0 ≤ z → z ≤ M → ∃ x ∈ I, x.1 = z := by
      rw [eI]; intro z z1 z2
      rcases z1.eq_or_lt with rfl | z1
      · exact ⟨_, List.mem_cons_self, rfl⟩
      · obtain ⟨x, x1, x2⟩ := h.onto z z1 z2; exact ⟨x, List.mem_cons_of_mem _ x1, x2⟩
    have same : I.map Prod.snd = b :: L := by rw [eI, List.map_cons, h.same]
    have laid : Laid (full r₀ r₁ c₀ c₁) M B := ⟨h.ord, fun z z1 z2 => hin _ (h.box z z1 z2)⟩
    have small : M ≤ (4 * n : ℕ) := by
      have g := h.grow M h.range le_rfl
      have e1 := hin b List.mem_cons_self
      have e2 := laid.box M h.range le_rfl
      have f1 := e1.2 b.r₁ b.c₁ ⟨⟨le_rfl, e1.1.1⟩, le_rfl, e1.1.2⟩
      have f2 := e2.2 (B M).r₂ (B M).c₂ ⟨⟨e2.1.1, le_rfl⟩, e2.1.2, le_rfl⟩
      have := e1.1; have := e2.1
      simp only [full, Shape.Feas, Shape.Row] at f1 f2
      unfold Box.size at g
      push_cast; omega
    have t0 := (h₂ Box (4 * n) 0 M h.range (by omega)).1
    obtain ⟨F, T1, T2, T3⟩ := rFill_spec h₂ h.range small I _ _ t0.1 fun x hx => (mem x hx).1
    have look : ∀ z, 0 ≤ z → z ≤ M → ((rFillT (Table.start 0 M).val I).val.get z).val = some (B z) ∧ ((rFillT (Table.start 0 M).val I).val.get z).cost ≤ P₂.unit (4 * n) 0 := by
      intro z z1 z2
      have g := ((h₂ Box (4 * n) 0 M h.range (by omega)).2 _ F T1 z z1 z2).1
      refine ⟨g.1.trans (T2 z _ (Or.inr (onto z z1 z2)) fun x hx e => by rw [(mem x hx).2, e]), g.2⟩
    have v0 := (h₁ (4 * n) 0 0 M zeroCold _ h.range (by omega) zero_reads).1
    obtain ⟨w1, w2, w3, w4⟩ := DynLIS.CubeBlock.K3.wide_spec M.toNat
    have wl : (DynLIS.CubeBlock.K3.wide M.toNat).val.1 ≤ lg (4 * n) + 1 := w3.trans (Nat.succ_le_succ (DynLIS.CubeBlock.K3.lg_mono (by omega)))
    set q := DynLIS.CubeBlock.K3.wide M.toNat
    obtain ⟨⟨v', f', s1, s2⟩, s3⟩ := all_spec h₁ h.range small look laid (d := q.val.1) (by omega) ts Ds ⟨(Vec.start 0 M).val, (Vec.start 0 M).val⟩ _ _ hts ⟨v0.1 False, v0.1 False⟩
    obtain ⟨o1, o2⟩ := out_spec h₁ h.range small s1 I fun x hx => (mem x hx).1
    have li : I.length = L.length + 1 := (placesT_cost (b :: L) b 0).2
    have ev : (sumT ts (b :: L)).val = (outT (allT (rFillT (Table.start 0 M).val I).val (q.val.1 + 1) M ts ⟨(Vec.start 0 M).val, (Vec.start 0 M).val⟩).val I).val := by
      simp only [sumT, val_bind, ← hI, eM, q]
    have ec : (sumT ts (b :: L)).cost = (placesT b 0 (b :: L)).cost + ((rLastT 0 I).cost + ((Table.start (α := Box) 0 M).cost + ((rFillT (Table.start 0 M).val I).cost + ((Vec.start 0 M).cost + ((Vec.start 0 M).cost +
        (q.cost + ((allT (rFillT (Table.start 0 M).val I).val (q.val.1 + 1) M ts ⟨(Vec.start 0 M).val, (Vec.start 0 M).val⟩).cost +
          (outT (allT (rFillT (Table.start 0 M).val I).val (q.val.1 + 1) M ts ⟨(Vec.start 0 M).val, (Vec.start 0 M).val⟩).val I).cost))))))) := by
      simp only [sumT, val_bind, cost_bind, ← hI, eM, q]
    constructor
    · rw [ev, o1, ← same, List.map_map]
      refine List.map_congr_left fun x hx => ?_
      obtain ⟨⟨x1, x2⟩, x3⟩ := mem x hx
      obtain ⟨y1, y2, -⟩ := s2 x.1 x1 x2
      simp only [Function.comp, verdict, x3]
      by_cases a : ∀ D ∈ Ds, Flat D.1 (B x.1)
      · obtain ⟨z1, z2⟩ := y1 a
        rw [if_pos z1, if_pos a, z2, zero_add]
      · have := y2 (by push_neg at a; exact a)
        rw [this, if_neg (by norm_num), if_neg a]
    · rw [ec, (placesT_cost _ _ _).1, lastT_cost]
      have t1 := t0.2
      have v1 := v0.2
      have c1 : q.cost ≤ lg (4 * n) + 2 := by
        have l := DynLIS.CubeBlock.K3.lg_mono (show M.toNat ≤ 4 * n by omega)
        omega
      simp only [li, List.length_cons] at T3 o2 ⊢
      have e1 : (1 + 2 * P₂.unit (4 * n) 0 + κ + P₁.unit (4 * n) 0) * (4 * q.val.1 + 6) * countSum Ds ≤ sumC P₁ P₂ n κ * countSum Ds := by
        refine Nat.mul_le_mul_right _ ((Nat.mul_le_mul (by omega : _ ≤ 2 + 2 * P₂.unit (4 * n) 0 + κ + P₁.unit (4 * n) 0) (by omega : _ ≤ 4 * lg (4 * n) + 10)).trans ?_)
        unfold sumC; omega
      have e2 : (2 * P₂.unit (4 * n) 0 + 4 * P₁.unit (4 * n) 0 + lg (4 * n) + 12) * (L.length + 1 + 1) ≤ sumC P₁ P₂ n κ * (L.length + 1 + 1) := Nat.mul_le_mul_right _ (by unfold sumC; omega)
      have e3 : (2 * P₂.unit (4 * n) 0 + 4 * P₁.unit (4 * n) 0 + lg (4 * n) + 12) * (L.length + 1 + 1) = (P₂.unit (4 * n) 0 + 1) * (L.length + 1) + (2 * P₁.unit (4 * n) 0 + 1) * (L.length + 1) +
          (P₂.unit (4 * n) 0 + 2 * P₁.unit (4 * n) 0 + lg (4 * n)) * (L.length + 1) + 10 * (L.length + 1) + (2 * P₂.unit (4 * n) 0 + 4 * P₁.unit (4 * n) 0 + lg (4 * n) + 12) := by ring
      omega

end RangeLIS.Curve
