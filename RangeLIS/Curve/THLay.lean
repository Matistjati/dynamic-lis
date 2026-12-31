import RangeLIS.Curve.THBirth

/-!
# One layer of a large high cell: the pivots, and the solvers of T3

**Paper:** `lem:endpoints`.

* `layT_good`: at the birth: the eligible intervals of pivots, and T3 for the points of the span at this date.
* `closeT_good`: "T3 at retirement uses static scores with the old vertices": the same for the points at the closing date; `≲ m + r` for each layer.

The slab may be longer than `n` (`X ≤ 12 n`): `N` is the bound for its length, and only the price sees it.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Tall

open Steps
open WaveLIS (Point score)
open RangeLIS.Curve.Little (Log Lay)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (first last)
open DynLIS.CubeBlock.K5 (first_does last_does)

variable {A : Maker} {z : Box} {a b : ℤ} {n N : ℕ} {PF : Price}

/-- What B3 gives for the pivots `P` of a layer, by increasing height, in a box `z = X × Z` with `X ≤ Z`. -/
structure Drawn (P : List Point) (a b : ℤ) (z : Box) (n : ℕ) : Prop where
  some : 0 < P.length
  few : P.length ≤ n
  strict : P.Pairwise fun p r => r.1 < p.1 ∧ p.2 < r.2
  inside : ∀ p ∈ P, (a ≤ p.1 ∧ p.1 ≤ b) ∧ z.r₁ < p.2 ∧ p.2 ≤ z.c₂

/-- The sizes of a cell. -/
structure Sized (a b : ℤ) (z : Box) (n N : ℕ) : Prop where
  slab : a ≤ b ∧ b - a ≤ N
  box : (z.r₁ ≤ z.r₂ ∧ z.c₁ ≤ z.c₂) ∧ z.r₁ ≤ z.c₁ ∧ z.r₂ ≤ z.c₂
  span : z.c₂ - z.r₁ ≤ n
  le : n ≤ N

theorem Lay.pt_list (l : Lay) (p : ℤ) : l.pt p = l.ps.toList.getD p.toNat (0, 0) := by
  unfold Lay.pt; simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

/-- **The solver of T3 for the pivots of a layer and any points of the span.** -/
theorem stay_good (hF : FixedGood PF) (hs : Sized a b z n N) {Z : List Point} (hZ : Pts Z a b z.r₁ z.c₂) (hm : Z.length ≤ N) {l : Lay} (h : Drawn l.ps.toList a b z n) (Λ : ℤ) :
    let F := fixedT a b z.r₁ z.c₂ z.r₁ z.r₂ z.c₁ z.c₂ Z l.ps.toList
    StayGood F.val l a b z Λ Z (PF.unit N 0) n ∧ F.cost ≤ PF.unit N 0 * (Z.length + l.ps.size + 1) := by
  obtain ⟨⟨z1, z2⟩, z3, z4⟩ := hs.box
  obtain ⟨a1, a2, a3, a4⟩ := hF N Z l.ps.toList a b z.r₁ z.c₂ z.r₁ z.r₂ z.c₁ z.c₂ hZ h.some (fun p hp => ⟨(h.inside p hp).1, (h.inside p hp).2.1.le, (h.inside p hp).2.2⟩) h.strict hs.slab.1 le_rfl z1 z4 z2 le_rfl hs.slab.2
    (hs.span.trans (by exact_mod_cast hs.le)) hm
  have eh : l.ht = fun p => (l.ps.toList.getD p.toNat (0, 0)).2 := by funext p; exact congrArg Prod.snd (Lay.pt_list l p)
  have len : l.ps.toList.length = l.ps.size := Array.length_toList
  refine ⟨⟨⟨a1, by rw [a2, len]; rfl⟩, ?_⟩, by rw [← len]; exact a4⟩
  rw [eh]
  have small : ∀ {F : Fixed}, F.Good (fun p => (l.ps.toList.getD p.toNat (0, 0)).2) z.r₁ z.r₂ z.c₁ z.c₂ (fun x p => score Z (a, x) (l.ps.toList.getD p.toNat (0, 0))) (fun p j => score Z (l.ps.toList.getD p.toNat (0, 0)) (b, j)) (PF.unit N 0) N →
      F.p₁ - F.p₀ + 1 ≤ n → F.d = Nat.log 2 l.ps.toList.length + 1 → F.Good (fun p => (l.ps.toList.getD p.toNat (0, 0)).2) z.r₁ z.r₂ z.c₁ z.c₂ (fun x p => score Z (a, x) (l.ps.toList.getD p.toNat (0, 0))) (fun p j => score Z (l.ps.toList.getD p.toNat (0, 0)) (b, j)) (PF.unit N 0) n := fun g _ hd => { g with
      depth := by
        rw [hd]; refine Nat.succ_le_succ ?_
        refine (Nat.log_mono_right h.few).trans ?_
        unfold lg; exact (Nat.log_mono_right (by omega : n ≤ n + 2)).trans (Nat.le_succ _) }
  refine Little.fixed_congr (small a3 (by rw [a1, a2]; have := h.few; omega) (by simp only [fixedT, val_bind, val_pure, val_lenL])) le_rfl (fun x p h1 h2 h3 h4 h5 => ?_) fun p j h1 h2 h3 h4 h5 => ?_
  · unfold legA legFirst; rw [Lay.pt_list, if_pos h5]
  · unfold legC legSecond; rw [Lay.pt_list, if_pos h5]

/-- The price of the pivots and of one solver. -/
def layPrice (PF : Price) (N : ℕ) : ℕ := PF.unit N 0 + 4 * lg N + 10

/-- **The birth of a layer.** -/
theorem layT_good (hF : FixedGood PF) (hs : Sized a b z n N) {Z : List Point} (hZ : Pts Z a b z.r₁ z.c₂) (hm : Z.length ≤ N) {P : List Point} (h : Drawn P a b z n) (Λ : ℤ) : let r := layT a b z Z P
    (LayGood r.val a b z n ∧ r.val.ps = P.toArray) ∧ StayGood r.val.fix r.val a b z Λ Z (PF.unit N 0) n ∧ r.cost ≤ layPrice PF N * (Z.length + P.length + 1) := by
  let hh : ℤ → ℤ := fun p => (P.toArray.getD p.toNat (0, 0)).2
  have hsz : P.toArray.size = P.length := List.size_toArray
  have size : ((P.toArray.size : ℤ) - 1) - 0 ≤ (N : ℤ) := by have := h.few; have := hs.le; omega
  have low : (0 : ℤ) ≤ (P.toArray.size : ℤ) - 1 + 1 := by omega
  have mono : ∀ i j : ℤ, 0 ≤ i → i ≤ j → j ≤ (P.toArray.size : ℤ) - 1 → hh i ≤ hh j := fun i j h1 h2 h3 => by
    rcases h2.eq_or_lt with rfl | h2
    · exact le_rfl
    · have i1 : i.toNat < P.length := by omega
      have j1 : j.toNat < P.length := by omega
      have := (List.pairwise_iff_getElem.1 h.strict i.toNat j.toNat i1 j1 (by omega)).2
      show (P.toArray.getD i.toNat (0, 0)).2 ≤ (P.toArray.getD j.toNat (0, 0)).2
      simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_eq_getElem i1, List.getElem?_eq_getElem j1, Option.getD_some]
      exact this.le
  have up := fun y : ℤ => first_does (p := fun p => (return decide (y ≤ hh p) : Steps Bool)) (κ := 0) (N := N) (G := fun p => y ≤ hh p) size low (fun i _ _ => ⟨by simp, le_rfl⟩) fun i j a b c d => d.trans (mono i j a b c)
  have down := fun y : ℤ => last_does (p := fun p => (return decide (hh p ≤ y) : Steps Bool)) (κ := 0) (N := N) (G := fun p => hh p ≤ y) size low (fun i _ _ => ⟨by simp, le_rfl⟩) fun i j a b c d => (mono i j a b c).trans d
  obtain ⟨⟨u1, -, u3⟩, u4⟩ := up z.r₁
  obtain ⟨⟨v1, -, v3⟩, v4⟩ := up z.r₂
  obtain ⟨⟨-, x2, x3⟩, x4⟩ := down z.c₁
  obtain ⟨⟨-, y2, y3⟩, y4⟩ := down z.c₂
  intro r
  have eps : r.val.ps = P.toArray := rfl
  have h' : Drawn r.val.ps.toList a b z n := by rw [eps, List.toList_toArray]; exact h
  have st := stay_good hF hs hZ hm h' Λ
  have fixeq : r.val.fix = (fixedT a b z.r₁ z.c₂ z.r₁ z.r₂ z.c₁ z.c₂ Z P).val := rfl
  refine ⟨⟨⟨by rw [eps, hsz]; exact h.some, by rw [eps, hsz]; exact h.few, h'.strict, h'.inside, fun s p h1 h2 => ?_, fun s => ?_⟩, eps⟩, ?_, ?_⟩
  · cases s
    · exact ⟨(u3 p h1 h2).symm, (x3 p h1 h2).symm⟩
    · exact ⟨(v3 p h1 h2).symm, (y3 p h1 h2).symm⟩
  · cases s; exacts [⟨u1, x2⟩, ⟨v1, y2⟩]
  · rw [fixeq]; have := st.1; rwa [eps, List.toList_toArray] at this
  · have c5 := st.2
    rw [eps, List.toList_toArray, hsz] at c5
    have e : r.cost = (P.length + 1) + ((first 0 ((P.toArray.size : ℤ) - 1) fun p => return decide (z.r₁ ≤ hh p)).cost + ((first 0 ((P.toArray.size : ℤ) - 1) fun p => return decide (z.r₂ ≤ hh p)).cost +
        ((last 0 ((P.toArray.size : ℤ) - 1) fun p => return decide (hh p ≤ z.c₁)).cost + ((last 0 ((P.toArray.size : ℤ) - 1) fun p => return decide (hh p ≤ z.c₂)).cost + ((fixedT a b z.r₁ z.c₂ z.r₁ z.r₂ z.c₁ z.c₂ Z P).cost + 0))))) := rfl
    rw [e]
    have k : layPrice PF N * (Z.length + P.length + 1) = PF.unit N 0 * (Z.length + P.length + 1) + (4 * lg N + 10) * (Z.length + P.length + 1) := by unfold layPrice; ring
    rw [k]
    have : (4 * lg N + 9) + (P.length + 1) ≤ (4 * lg N + 10) * (Z.length + P.length + 1) := by nlinarith [Nat.zero_le (lg N * (Z.length + P.length)), Nat.zero_le Z.length]
    omega

end RangeLIS.Curve.Ind.Tall
