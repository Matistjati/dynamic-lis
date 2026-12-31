module

public import RangeLIS.CubeBlock.StripBox

/-!
# One kernel of a node after a point came or went (`newKer_node`, `newKer_leaf`)

At a node, the kernels of the two children are up to date. Their entries `mat P top` (left child, to the key `k` on its right end) and
`mat bot Q` (right child) satisfy `Halves`, so the two indices give the new entry in the box (`nodeE_spec`), and `patch_ker` does the rest. At a leaf
the new entry is one minus the old one. Steps: `h + 1` units `cKer`, where `h` bounds the height before and after: an index has at most as many
entries as the longest chain, and the box has at most `2 h + 4` cells.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock.K6

open DynLIS.CubeOuter RangeLIS RangeLIS.Steps WaveLIS DirectLIS
open K3 (first)

variable {X Y : ℤ} {P Q : ℤ → ℤ} {κ n h : ℕ} {z : Point} {A B : Grid} {r₀ r₁ s₀ s₁ : ℤ}

theorem isV_key (hX : 0 ≤ X) {k : ℤ} (h1 : 0 ≤ k) (h2 : k ≤ Y) : IsV X Y k ∧ IsV X Y (k - X) := ⟨⟨by omega, h2⟩, ⟨by omega, by omega⟩⟩

/-- An entry from a source to the right end. -/
theorem left_score (hA : InGrid X Y A) (hX : 0 ≤ X) (hP : IsCut X Y P) {s k : ℤ} (hs : IsV X Y s) (h1 : P s + s ≤ k) (h2 : k ≤ Y) :
    mat P (K1.top X Y) A s (k - X) = score A (vertex P s) (X, k) := by
  have b := K1.IsCut.box hP hs
  have e : vertex (K1.top X Y) (k - X) = (X, k) := by unfold vertex K1.top; ext <;> simp only <;> omega
  rw [K1.mat_score hA hP (K1.isCut_top hX (by omega)) hs (isV_key hX (by omega) h2).2 (by rw [e]; exact ⟨b.2.1, h1⟩), e]

/-- An entry from the left end to a target. -/
theorem right_score (hB : InGrid X Y B) (hX : 0 ≤ X) (hQ : IsCut X Y Q) {k t : ℤ} (ht : IsV X Y t) (h1 : 0 ≤ k) (h2 : k ≤ Q t + t) :
    mat K1.bot Q B k t = score B (0, k) (vertex Q t) := by
  have b := K1.IsCut.box hQ ht
  have e : vertex K1.bot k = (0, k) := by unfold vertex K1.bot; ext <;> simp only <;> omega
  rw [K1.mat_score hB (K1.isCut_bot hX (by omega)) hQ (isV_key hX h1 (by omega)).1 ht (by rw [e]; exact ⟨b.1, h2⟩), e]

theorem halves_of (hX : 0 ≤ X) (hY : 0 ≤ Y) (hP : IsCut X Y P) (hQ : IsCut X Y Q) (hA : InGrid X Y A) (hB : InGrid X Y B)
    (hz : 1 ≤ z.2 ∧ z.2 ≤ Y) (H : IsRange X Y P Q z r₀ r₁ s₀ s₁) :
    Halves Y (fun s k => mat P (K1.top X Y) A s (k - X)) (fun k t => mat K1.bot Q B k t) (fun s => P s + s) (fun t => Q t + t) r₀ r₁ s₀ s₁
      (z.2 - 1) := by
  have hr := H.r; have hs := H.s
  have vs : ∀ s, r₀ ≤ s → s ≤ r₁ → IsV X Y s := fun s _ _ => ⟨by omega, by omega⟩
  have vt : ∀ t, s₀ ≤ t → t ≤ s₁ → IsV X Y t := fun s _ _ => ⟨by omega, by omega⟩
  refine ⟨⟨by omega, by omega⟩, fun s h1 h2 => ?_, fun t h1 h2 => ?_, fun s s' h1 h2 h3 => ?_, fun t t' h1 h2 h3 => ?_,
    fun s k h1 h2 h3 h4 => ?_, fun k t h1 h2 h3 h4 => ?_, fun s s' k k' h1 h2 h3 h4 h5 h6 => ?_, fun k k' t t' h1 h2 h3 h4 h5 h6 => ?_⟩
  · have a := (H.src s (vs s h1 h2)).2 ⟨h1, h2⟩
    have b := K1.IsCut.box hP (vs s h1 h2); omega
  · have a := (H.tgt t (vt t h1 h2)).2 ⟨h1, h2⟩
    have b := K1.IsCut.box hQ (vt t h1 h2); omega
  · exact K1.IsCut.mono hP (vs s h1 (by omega)).1 h2 (vs s' (by omega) h3).2
  · exact K1.IsCut.mono hQ (vt t h1 (by omega)).1 h2 (vt t' (by omega) h3).2
  · rw [left_score hA hX hP (vs s h1 h2) h3 h4.le, left_score hA hX hP (vs s h1 h2) (by omega) (by omega)]
    exact score_key_up hA.sorted _ _ _
  · have b := K1.IsCut.box hQ (vt t h1 h2)
    rw [right_score hB hX hQ (vt t h1 h2) h3 h4.le, right_score hB hX hQ (vt t h1 h2) (by omega) (by omega)]
    exact key_step hB.sorted _ _ _
  · exact K1.mat_monge hA hP (K1.isCut_top hX hY) (vs s h1 (by omega)) (vs s' (by omega) h3) h2 (isV_key hX h4 (by omega)).2
      (isV_key hX (by omega) h6).2 (by omega)
  · exact K1.mat_monge hB (K1.isCut_bot hX hY) hQ (isV_key hX h4 (by omega)).1 (isV_key hX (by omega) h6).1 h5 (vt t h1 (by omega))
      (vt t' (by omega) h3) h2

variable {δ : Type} {O : DomOps δ} {invD : ℕ → δ → (ℤ → ℤ → ℤ) → Prop} {D : Price}

/-- One reading of a kernel, one new entry of a node, one unit of `newKer`; `κ` bounds a reading of a cut. -/
def cRead (D : Price) (n κ : ℕ) : ℕ := 2 * κ + D.unit n 0
def cNode (D : Price) (n κ : ℕ) : ℕ := 2 * cEntry n (cRead D n κ) + cRead D n κ
def cKer (D : Price) (n κ : ℕ) : ℕ := 6 * (lg n * (κ + 1) + 1) + 2 * cSide D n (cRead D n κ) + 5 * cPatch D n (cNode D n κ)

theorem reads_bot : Reads K1.bot botE κ := fun _ => ⟨rfl, Nat.zero_le _⟩
theorem reads_top : Reads (K1.top X Y) (topE X Y) κ := fun _ => ⟨rfl, Nat.zero_le _⟩

/-- What a node knows: the points `Z` before and `Z'` after in its positions `(l, r]`, and how the cuts are read. -/
structure NodeHyp (n κ h : ℕ) (X Y l r : ℤ) (P Q : ℤ → ℤ) (p q : Eye) (Z Z' : Grid) (z : Point) : Prop where
  hX : 0 ≤ X
  hY : 0 ≤ Y
  hn : X + Y ≤ n
  hP : IsCut X Y P
  hQ : IsCut X Y Q
  PQ : Under X Y P Q
  hp : Reads P p κ
  hq : Reads Q q κ
  hZ : InGrid X Y Z
  hZ' : InGrid X Y Z'
  flip : Flip (pts l r Z) (pts l r Z') z
  past : Past P z
  npast : ¬ Past Q z
  low : lis ((pts l r Z).map Prod.snd) ≤ h
  low' : lis ((pts l r Z').map Prod.snd) ≤ h

variable {l r d : ℤ} {p q : Eye} {Z Z' : Grid}

theorem NodeHyp.box (H : NodeHyp n κ h X Y l r P Q p q Z Z' z) : 1 ≤ z.1 ∧ z.1 ≤ X ∧ 1 ≤ z.2 ∧ z.2 ≤ Y := by
  rcases Flip.mem_big H.flip with g | g
  · exact H.hZ.box z (mem_pts.1 g).1
  · exact H.hZ'.box z (mem_pts.1 g).1

theorem lis_half {Z : Grid} (a b : ℤ) (h1 : l ≤ a) (h2 : b ≤ r) : lis ((pts a b Z).map Prod.snd) ≤ lis ((pts l r Z).map Prod.snd) := by
  rw [← pts_pts h1 h2]; exact DynLIS.lis_mono (List.filter_sublist.map _)

/-- The two sides above and below the key of the point, as the program sees them. -/
theorem sides_in (H : NodeHyp n κ h X Y l r P Q p q Z Z' z) (hO : DomGood O invD D) (hA : InGrid X Y A) (hB : InGrid X Y B)
    (R : IsRange X Y P Q z r₀ r₁ s₀ s₁) {LT RB : Option δ} (hL : KInv invD n X Y P (K1.top X Y) A LT) (hR : KInv invD n X Y K1.bot Q B RB)
    {a c : ℤ} (a1 : r₀ ≤ a) (a2 : a ≤ r₁ + 1) (c1 : s₀ ≤ c + 1) (c2 : c ≤ s₁) :
    SideIn n (cRead D n κ) (fun s k => mat P (K1.top X Y) A s (k - X)) (fun k t => mat K1.bot Q B k t) (fun k t => k ≤ Q t + t)
      (leftE O X Y p LT) (rightE O q RB) (fun k t => do let x ← q t; return decide (k ≤ x + t)) (z.2 - 1) Y a r₁ s₀ c ∧
    SideIn n (cRead D n κ) (fun t k => mat K1.bot Q B (-k) (-t)) (fun k s => mat P (K1.top X Y) A (-s) (-k - X)) (fun k s => P (-s) + -s ≤ -k)
      (fun t k => rightE O q RB (-k) (-t)) (fun k s => leftE O X Y p LT (-s) (-k)) (fun k s => do let x ← p (-s); return decide (x - s ≤ -k))
      (-(z.2 - 1)) 0 (-c) (-s₀) (-r₁) (-a) := by
  have hz := H.box
  have hX := H.hX; have hY := H.hY; have hn := H.hn
  have hr := R.r; have hs := R.s
  have F := halves_of hX hY H.hP H.hQ hA hB hz.2.2 R
  have sL : ∀ s k, IsV X Y s → 0 ≤ k → k ≤ Y → Sees (leftE O X Y p LT) (fun s k => mat P (K1.top X Y) A s (k - X)) (cRead D n κ) s k :=
    fun s k h1 h2 h3 => kread_spec hO hn hX hY H.hp reads_top hL h1 (isV_key hX h2 h3).2
  have sR : ∀ k t, IsV X Y t → 0 ≤ k → k ≤ Y → Sees (rightE O q RB) (fun k t => mat K1.bot Q B k t) (cRead D n κ) k t :=
    fun k t h1 h2 h3 => kread_spec hO hn hX hY reads_bot H.hq hR (isV_key hX h2 h3).1 h1
  have ku : κ ≤ cRead D n κ := by unfold cRead; omega
  constructor
  · refine ⟨F.upper a1 c2, by omega, fun k h1 h2 => F.stepC r₁ k (by omega) le_rfl (by have := F.src r₁ (by omega) le_rfl; omega) h2,
      by omega, by omega, ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩,
      fun s k h1 h2 h3 => sL s k ⟨by omega, by omega⟩ (by omega) h3, fun k t h1 h2 h3 h4 => ⟨sR k t ⟨by omega, by omega⟩ (by omega) h2, ?_, ?_⟩⟩
    · simp [(H.hq t).1]
    · simpa using (H.hq t).2.trans ku
  · refine ⟨F.lower a1 c2, by omega, fun k h1 h2 => ?_, by omega, by omega,
      ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩,
      fun s k h1 h2 h3 => sR (-k) (-s) ⟨by omega, by omega⟩ (by omega) (by omega),
      fun k t h1 h2 h3 h4 => ⟨sL (-t) (-k) ⟨by omega, by omega⟩ (by omega) (by omega), ?_, ?_⟩⟩
    · have := F.stepU (-(k + 1)) (- -s₀) (by omega) (by omega) (by omega) (by have := F.tgt (- -s₀) (by omega) (by omega); omega)
      rwa [show -(k + 1) + 1 = -k by ring] at this
    · simp [(H.hp (-t)).1, sub_eq_add_neg]
    · simpa using (H.hp (-t)).2.trans ku

/-- The number of steps of the two last rows. -/
theorem steps_le (hX : 0 ≤ X) (hY : 0 ≤ Y) (hP : IsCut X Y P) (hQ : IsCut X Y Q) (hA : InGrid X Y A) (hB : InGrid X Y B)
    (hz : 1 ≤ z.2 ∧ z.2 ≤ Y) (R : IsRange X Y P Q z r₀ r₁ s₀ s₁) (h1 : lis (A.map Prod.snd) ≤ h) (h2 : lis (B.map Prod.snd) ≤ h) :
    (mat P (K1.top X Y) A r₁ (Y - X) - mat P (K1.top X Y) A r₁ (z.2 - 1 - X)).toNat ≤ h ∧
      (mat K1.bot Q B (-0) (- -s₀) - mat K1.bot Q B (- -(z.2 - 1)) (- -s₀)).toNat ≤ h := by
  have hr := R.r; have hs := R.s
  have v1 : IsV X Y r₁ := ⟨by omega, by omega⟩
  have v2 : IsV X Y s₀ := ⟨by omega, by omega⟩
  have a := (R.src r₁ v1).2 ⟨by omega, le_rfl⟩
  have b := (R.tgt s₀ v2).2 ⟨le_rfl, by omega⟩
  rw [neg_neg, neg_neg, neg_zero, left_score hA hX hP v1 (by omega) le_rfl, left_score hA hX hP v1 (by omega) (by omega),
    right_score hB hX hQ v2 le_rfl (by omega), right_score hB hX hQ v2 (by omega) (by omega)]
  have c1 := score_le_lis A (vertex P r₁) (X, Y)
  have c2 := score_le_lis B (0, 0) (vertex Q s₀)
  have c3 := K1.score_nonneg A (vertex P r₁) (X, z.2 - 1)
  have c4 := K1.score_nonneg B (0, z.2 - 1) (vertex Q s₀)
  omega

end DynLIS.CubeBlock.K6
