import RangeLIS.Curve.KSizeLowSay

/-!
# The size of the stored numbers, low crossings 2: the private opening of a crossing

**Paper:** `sec:formal`, "The size of the numbers".

`seen_in`: what `viewT` finds in a right state is small (`OpIn`), if the direct data of all groups are (`BlocksAt`).  The first part of the proof is that of `view_spec`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Size

open Steps
open RangeLIS.Curve.Ind
open RangeLIS.Curve.Low
open RangeLIS.BelowHalf.Store (Table)
open RangeLIS.PaperText.Below (Ev)

variable {A : Maker} {Y : Spec A} {W : Truth} {I : Ind.Place} {C : Box} {g g' : ℕ} {cut cut' : ℕ → ℤ} {M' : Ind.Num} {u now V S κ₀ K L H c κ D : ℕ} {x : Low.Cross A} {O : List Low.Begin} {kl : Bool → List (Kid A)} {rs : Bool → ℕ → Script A} {X : ℤ}

/-- The direct data of the groups of a crossing are small in all right lives until `now`. -/
def BlocksAt (X : ℤ) (Y : Spec A) (W : Truth) (I : Ind.Place) (C : Box) (g g' : ℕ) (cut cut' : ℕ → ℤ) (u S κ₀ now : ℕ) : Prop :=
  ∀ back k, k < ar g g' back → ∀ r : Script A, r.Right Y W S κ₀ → r.I = seat W I C cut cut' u back k → r.now ≤ now → ∀ t, u ≤ t → t ≤ r.now → BlockIn X (A.block (A.capture (r.play W.seed r.cs.length) t).val)

/-- `X` is above the sizes of the grid. -/
structure Above (W : Truth) (X : ℤ) : Prop where
  small : 3 * (W.n : ℤ) + 3 ≤ X
  many : ((W.n ^ 4 : ℕ) : ℤ) + 3 ≤ X
  prod : ((2 * W.n * W.n ^ 4 : ℕ) : ℤ) ≤ X
  square : (4 * (W.n : ℤ) + 2) * (4 * W.n + 12) ≤ X

set_option maxHeartbeats 800000 in
theorem seen_in (h : Inv Y W I C g g' cut cut' u V S κ₀ L H c κ D x O kl rs) (E : Env Y W I C g g' cut cut' M' u now V S κ₀ K) (hK : 1 ≤ K) (hM : M'.S = S ∧ 1 ≤ S ∧ 1 ≤ M'.save) (hD : D ≤ now) {t : ℕ} (h1 : u ≤ t) (h2 : t ≤ D)
    (bl : BlocksAt X Y W I C g g' cut cut' u S κ₀ now) (hX : Above W X) : OpIn X X X X (2 * V * W.n ^ 4) (V + 1) (x.viewT t).val.op := by
  obtain ⟨x1, x2, x3⟩ := h.ends
  have ln : ∀ back, (kl back).length = ar g g' back := fun back => (h.rows back).2
  have dl : x.δ = W.n - C.c₁ := by unfold Low.Cross.δ; rw [h.grid.2, x2]
  have la := E.labels
  have od := E.order
  have sm := E.small
  have tn := h2.trans hD
  have f1 := (Low.all_spec (h.rows false).1 (n := _) le_rfl (k := x.g) (by rw [h.nums.2.2.1, ln]; rfl)).1
  have b1 := (Low.all_spec (h.rows true).1 (n := _) le_rfl (k := x.g') (by rw [h.nums.2.2.2, ln]; rfl)).1
  set bF := (caps t (kl false)).map A.block with ebF
  set bB := (caps t (kl true)).map fun c => (A.block c).move x.δ with ebB
  have ev' : (x.viewT t).val = ⟨kl false, kl true, caps t (kl false), caps t (kl true), (Low.openT x.a x.μ x.b bB bF).val⟩ := by
    show View.mk (Low.allT x.fwd x.g []).val (Low.allT x.bwd x.g' []).val _ _ _ = _
    rw [show (Low.allT x.fwd x.g []).val = kl false from f1, show (Low.allT x.bwd x.g' []).val = kl true from b1]
    simp only [val_traverseL, val_mapL]; rfl
  have ev : (x.viewT t).val.op = (Low.openT x.a x.μ x.b bB bF).val := by rw [ev']
  have pick : ∀ back k, ∃ cand w, ∀ d, k < ar g g' back → (kl back)[k]? = some d → (A.block (A.capture d.st t).val).Good (Y.means (A.capture d.st t).val) cand ((seat W I C cut cut' u back k).score W t) (seat W I C cut cut' u back k).d (seat W I C cut cut' u back k).e K K w (2 * V) ∧
      (A.block (A.capture d.st t).val).N ≤ W.n ^ 4 := fun back k => by
    by_cases hk : k < ar g g' back
    · obtain ⟨d, hd, -⟩ := h.kids back k hk
      obtain ⟨-, cand, w, p1, p2, -⟩ := h.block E hK hM hD h1 h2 hk hd
      refine ⟨cand, w, fun d' _ e => ?_⟩
      obtain rfl : d = d' := by rw [hd] at e; exact Option.some.inj e
      exact ⟨p1.less (by omega), p2⟩
    · exact ⟨fun _ _ _ _ => False, fun _ => 0, fun d a => absurd a hk⟩
  choose cand w hcw using pick
  have sml : ∀ back, ∀ d ∈ kl back, BlockIn X (A.block (A.capture d.st t).val) ∧ (A.block (A.capture d.st t).val).N ≤ W.n ^ 4 := fun back d hd => by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hd
    have hk' : k < ar g g' back := by rw [← ln]; exact hk
    obtain ⟨d', a1, -, a3⟩ := h.kids back k hk'
    rw [List.getElem?_eq_getElem hk] at a1
    refine ⟨?_, (hcw back k _ hk' (List.getElem?_eq_getElem hk)).2⟩
    have := bl back k hk' (rs back k) a3.right a3.place (a3.now_.le.trans hD) t h1 (h2.trans a3.now_.ge)
    rw [a3.state] at this
    rw [Option.some.inj a1]; exact this
  have lF : bF.length = g := by rw [ebF, List.length_map, caps, List.length_map, ln]; rfl
  have lB : bB.length = g' := by rw [ebB, List.length_map, caps, List.length_map, ln]; rfl
  have gF : ∀ k (hk : k < bF.length), ∃ d, (kl false)[k]? = some d ∧ bF[k] = A.block (A.capture d.st t).val := fun k hk => by
    obtain ⟨d, hd, -⟩ := h.kids false k (by rw [lF] at hk; exact hk)
    refine ⟨d, hd, Option.some.inj ?_⟩
    rw [← List.getElem?_eq_getElem hk, ebF, List.getElem?_map, caps, List.getElem?_map, hd]; rfl
  have gB : ∀ k (hk : k < bB.length), ∃ d, (kl true)[k]? = some d ∧ bB[k] = (A.block (A.capture d.st t).val).move x.δ := fun k hk => by
    obtain ⟨d, hd, -⟩ := h.kids true k (by rw [lB] at hk; exact hk)
    refine ⟨d, hd, Option.some.inj ?_⟩
    rw [← List.getElem?_eq_getElem hk, ebB, List.getElem?_map, caps, List.getElem?_map, hd]; rfl
  have sF : ∀ B ∈ bF, BlockIn X B ∧ B.N ≤ W.n ^ 4 := fun B hB => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hB
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
    exact sml false d hd
  have sB : ∀ B ∈ bB, BlockIn X B ∧ B.N ≤ W.n ^ 4 := fun B hB => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hB
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
    exact ⟨(sml true d hd).1.move _, (sml true d hd).2⟩
  clear_value bF bB
  set Z := at_ W I C g cut t t with eZ
  have hZ : Z.Ok := E.ok le_rfl
  have hT : Turned Z g' (local_ W cut') := E.turned t t
  have rF : RowBlocks Z.row bF (fun k => meansAt Y t (kl false) k) (cand false) (W.n ^ 4 + W.n) K K (w false) (2 * V) := by
    refine ⟨lF, fun k hk => ?_⟩
    obtain ⟨d, hd, e⟩ := gF k hk
    obtain ⟨p1, p2⟩ := hcw false k d (by rw [lF] at hk; exact hk) hd
    rw [e]
    refine ⟨p2.trans (Nat.le_add_right _ _), ?_⟩
    have em : meansAt Y t (kl false) k = Y.means (A.capture d.st t).val := by unfold meansAt; rw [hd]
    have es : Z.row.M k false = (seat W I C cut cut' u false k).score W t := at_raw E.one E.run le_rfl k
    show Block.Good _ (meansAt Y t (kl false) k) _ _ _ _ _ _ _ _
    rw [em, es]; exact p1
  have rB : RowBlocks (Z.back g' (local_ W cut')).row bB (fun k => upIs x.δ (meansAt Y t (kl true) k)) (fun k m x' j a => cand true k m (x' + x.δ) (j + x.δ) a) (W.n ^ 4 + W.n) K K (w true) (2 * V) := by
    refine ⟨lB, fun k hk => ?_⟩
    obtain ⟨d, hd, e⟩ := gB k hk
    obtain ⟨p1, p2⟩ := hcw true k d (by rw [lB] at hk; exact hk) hd
    rw [e]
    refine ⟨p2.trans (Nat.le_add_right _ _), ?_⟩
    have em : meansAt Y t (kl true) k = Y.means (A.capture d.st t).val := by unfold meansAt; rw [hd]
    show Block.Good _ (upIs x.δ (meansAt Y t (kl true) k)) _ _ _ _ _ _ _ _
    rw [em]
    refine p1.move x.δ (fun i j => ?_) ?_ ?_
    · rw [dl]; exact back_raw E.one E.run le_rfl k i j
    · rw [dl]; show (0 : ℤ) = W.n - C.c₁ - (W.n - C.c₁); ring
    · rw [dl]; show C.c₁ - C.r₁ = W.n - C.r₁ - (W.n - C.c₁); ring
  have a1 := hX.small
  have a2 := hX.many
  have eO : (x.viewT t).val.op = (Low.openT Z.a Z.μ Z.b bB bF).val := by rw [ev, x1, x2, x3]; rfl
  rw [eO]
  have za : Z.a = C.r₁ := rfl
  have zm : Z.μ = C.c₁ := rfl
  have zb : Z.b = C.c₂ := rfl
  have bd : ∀ q : ℤ, 0 ≤ q → q ≤ W.n → |q| ≤ X := fun q q1 q2 => by rw [abs_of_nonneg q1]; omega
  have len : C.c₂ - C.r₁ ≤ ((W.n ^ 4 + W.n : ℕ) : ℤ) := by
    push_cast
    have : (0 : ℤ) ≤ (W.n : ℤ) ^ 4 := by positivity
    omega
  exact opening_in hZ hT len (E.top h1 le_rfl tn false) rB rF sB sF
    ⟨⟨by rw [za]; exact bd _ (by omega) (by omega), by rw [zm]; exact bd _ (by omega) (by omega), by rw [zb]; exact bd _ (by omega) (by omega)⟩, by rw [za, zm]; exact bd _ (by omega) (by omega)⟩ (by omega) ⟨a2, by omega⟩ (by omega) le_rfl

end RangeLIS.Curve.Size
