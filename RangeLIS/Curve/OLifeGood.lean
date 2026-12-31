import RangeLIS.Curve.OScreenGood
import RangeLIS.Curve.RBirthGood

/-!
# O4: births inside a period, and any two dates of the life

**Paper:** `lem:low-life`.

* `frozenFits`: the frozen family has all that R2/R5 ask of weights.
* `attachGood`: a layer born during the period, from `legBirthGood`.
* `lifeGood`: two partial periods and the complete ones, from `sumGood`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Low

open Steps WaveLIS
open RangeLIS.BelowHalf.Meet (Shape Mat Rising)
open RangeLIS.BelowHalf.Sel (Marks MatReads legA legB)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (Cheap)

/-- Unit steps upwards: monotone. -/
theorem step_mono {f : ℤ → ℤ} {a : ℤ} (h : ∀ x, a ≤ x → f x ≤ f (x + 1)) {x : ℤ} (hx : a ≤ x) : ∀ n : ℕ, f x ≤ f (x + n)
  | 0 => by simp
  | n + 1 => by
    have h1 := step_mono h hx n
    have h2 := h (x + n) (by omega)
    rw [show x + ((n + 1 : ℕ) : ℤ) = x + n + 1 by push_cast; ring]
    omega

theorem rising_part {a μ a' b x₀ x₁ : ℤ} {M : Mat} (h : Rising (full a μ a' b) M) (h0 : a' ≤ x₀) (h1 : x₁ ≤ b) : Rising (full a μ x₀ x₁) M := fun s t j k rs st ft jk hk => by
  have hs := row_full.1 rs
  obtain ⟨f1, f2, f3⟩ := feas_full'.1 ft
  have hk : k < x₁ + 1 := hk
  exact h s t j k (row_full.2 hs) st (feas_full'.2 ⟨f1, by omega, by omega⟩) jk (by show k < b + 1; omega)

/-- **The frozen family as weights.** -/
theorem frozenFits : FrozenFits := fun Z V k hZ hV hk x₀ x₁ h0 h1 => by
  refine ⟨rising_part (fam_rising (hZ.after false) (hZ.between hk).1 _ _ _ _) h0 h1, fun i x y _ _ hx hxy hy => ⟨?_, ?_⟩⟩
  · have := step_mono (f := fun x => Z.row.F k false i x) (a := Z.a) (fun x hx => (Z.steps false k i hx).1) (x := x) (by omega) (y - x).toNat
    rw [show x + ((y - x).toNat : ℤ) = y by omega] at this
    exact this
  · have b1 := Z.bounds hZ false hV hk i (x := x) ⟨by omega, by omega⟩
    have b2 := Z.bounds hZ false hV hk i (x := y) ⟨by omega, by omega⟩
    omega

/-- **A layer born during the period.** -/
theorem attachGood_of {P : Price} (hP : LegBirthGood P) : AttachGood P := fun n κ V k Z A X z₀ z₁ a b L Zc mk ra rc h hZ hV hk hA hX hi hx hd hz hzn hs hu hl hm hmk hh hL hra hrc => by
  obtain ⟨f1, f2⟩ := frozenFits Z V k hZ hV hk X.x₀ X.x₁ hx.1 hx.2
  have el : X.left = full Z.a Z.μ X.x₀ X.x₁ := by unfold Slab.left; rw [hi.1, hi.2]
  obtain ⟨g1, g2, g3, g4, -, -, g5⟩ := hP n κ X z₀ z₁ a b L Zc mk (Z.row.F k false) (famReadT A) ra rc h hX hd hz hzn hs hu hl hm hmk hh (el ▸ f1) (fun i x y e1 e2 hxy => by
    rw [el] at e1 e2
    obtain ⟨⟨i1, i2⟩, i3, _⟩ := feas_full'.1 e1
    obtain ⟨_, _, i4⟩ := feas_full'.1 e2
    obtain ⟨t1, t2⟩ := f2 i x y i1 i2 i3 hxy i4
    exact ⟨t1, by omega⟩) (fun i x e => by
    rw [el] at e
    obtain ⟨e1, e2, e3⟩ := feas_full'.1 e
    exact hA i x (feas_full'.2 ⟨e1, by omega, by omega⟩)) hra hrc
  exact ⟨g1, g2, g3, g4, g5⟩

noncomputable def attachGood : {P // AttachGood P} := ⟨legBirthGood.1, attachGood_of legBirthGood.2⟩

/-! ### Sums of screens -/

/-- The sum of two answers. -/
def addO (o o' : Option ℤ) : Option ℤ := match o, o' with
  | some c, some c' => some (c + c')
  | _, _ => none

theorem addO_mem {o o' : Option ℤ} {c : ℤ} (h : c ∈ addO o o') : ∃ u ∈ o, ∃ v ∈ o', c = u + v := by
  cases o <;> cases o' <;> simp [addO] at h ⊢
  exact h.symm

theorem addO_count : ∀ A B : List (Option ℤ), (List.zipWith addO A B).countP Option.isNone ≤ A.countP Option.isNone + B.countP Option.isNone
  | [], _ => by simp
  | _ :: _, [] => by simp
  | a :: A, b :: B => by
    have := addO_count A B
    rw [List.zipWith_cons_cons]
    simp only [List.countP_cons]
    cases a <;> cases b <;> simp [addO] <;> omega

theorem addO_right {α : Type} {p q r : α → Option ℤ → Prop} (h : ∀ x a b, p x a → q x b → r x (addO a b)) : ∀ {L : List α} {A B : List (Option ℤ)}, List.Forall₂ p L A → List.Forall₂ q L B → List.Forall₂ r L (List.zipWith addO A B)
  | [], _, _, .nil, .nil => .nil
  | _ :: _, _, _, .cons a as, .cons b bs => .cons (h _ _ _ a b) (addO_right h as bs)

/-- **The sum of two differences.** -/
theorem add_good {S : Shape} {D D' : Mat} {Q Q' : Screen} {κ κ' φ φ' ρ ρ' : ℕ} (h : Q.Good S D κ φ ρ) (h' : Q'.Good S D' κ' φ' ρ') : (addScreen Q Q').Good S (fun p j => D p j + D' p j) (κ + κ' + 1) (φ + φ') (ρ + ρ') where
  points L a b := by
    obtain ⟨h1, h2⟩ := h.points L a b
    obtain ⟨g1, g2⟩ := h'.points L a b
    obtain ⟨z1, z2⟩ := zipT_spec (fun v v' : ℤ => v + v') (Q.points L).val (Q'.points L).val
    have ev : ((addScreen Q Q').points L).val = (zipT (fun v v' : ℤ => v + v') (Q.points L).val (Q'.points L).val).val := rfl
    have ec : ((addScreen Q Q').points L).cost = (Q.points L).cost + ((Q'.points L).cost + (zipT (fun v v' : ℤ => v + v') (Q.points L).val (Q'.points L).val).cost) := rfl
    constructor
    · rw [ev, z1, h1, g1, List.zipWith_map, List.zipWith_self]
    · rw [h1, List.length_map] at z2
      rw [ec, h1]
      have : (κ + κ' + 1) * (L.length + 1) = κ * (L.length + 1) + κ' * (L.length + 1) + (L.length + 1) := by ring
      omega
  test L a b := by
    obtain ⟨h1, h2, h3⟩ := h.test L a b
    obtain ⟨g1, g2, g3⟩ := h'.test L a b
    obtain ⟨z1, z2⟩ := zipT_spec addO (Q.test L).val (Q'.test L).val
    have ef : (fun (o o' : Option ℤ) => match o, o' with
      | some c, some c' => some (c + c')
      | _, _ => none) = addO := rfl
    have ev : ((addScreen Q Q').test L).val = (zipT addO (Q.test L).val (Q'.test L).val).val := rfl
    have ec : ((addScreen Q Q').test L).cost = (Q.test L).cost + ((Q'.test L).cost + (zipT addO (Q.test L).val (Q'.test L).val).cost) := rfl
    rw [ev, z1, ec]
    refine ⟨addO_right (fun x u v hu hv c hc p j k => ?_) h1 g1, (addO_count _ _).trans (by omega), ?_⟩
    · obtain ⟨y, hy, z, hz, rfl⟩ := addO_mem hc
      rw [hu y hy p j k, hv z hz p j k]
    · rw [← h1.length_eq] at z2
      have : (κ + κ' + 1) * (L.length + 1) = κ * (L.length + 1) + κ' * (L.length + 1) + (L.length + 1) := by ring
      omega

/-- **Any two dates of the life.** -/
noncomputable def lifeGood : {P // LifeGood P} := by
  apply Classical.indefiniteDescription
  obtain ⟨P, hP⟩ : Cheap fun n κ => κ + sumGood.1.unit n κ + 1 + κ + 1 := by cheap
  refine ⟨P, fun n κ φ φ' ρ ρ' r₀ r₁ c₀ c₁ Q Q' D₀ D₁ M Ds hr hrn hc hcn hQ hQ' hM => ?_⟩
  have hs := sumGood.2 n κ r₀ r₁ c₀ c₁ (M.map RectIndex.testT) Ds hr hrn hc hcn (List.forall₂_map_left_iff.2 hM)
  have h0 := hP n κ
  beta_reduce at h0
  exact screen_dearer (add_good (add_good hQ hs) hQ') h0 le_rfl (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _) _)

end RangeLIS.Curve.Low
