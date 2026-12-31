import RangeLIS.Short.ShortSizeCalc
import RangeLIS.Short.FixedText

/-!
# Short proof, sizes 18: the structure for a fixed date

**Paper:** `lem:fixed`, `sec:limits`.

| what is kept | Lean |
|---|---|
| the rectangles of the birth, the names | `baseIn` |
| the log and the index of a difference | `datedNum` |
| for few points: the index of the period | `fewN` |
| for many points: the slots, the names, the transfers and the legs of the groups | `manyN` |
| the levels | `fixN`, `fixedNum` |

**`fixed_num`** for `fixLeg` and `fixTrans`.  **Not covered**: the entries of the birth (`Base.read`) and the live maxima of the desk (`Grp.old`), which are functions.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Fixed

open RangeLIS.Steps
open RangeLIS.Curve hiding Place
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Size (Sized indexN)
open Bottom (rectIn)

def baseIn (M : ℕ) (B : Base) : Prop := givenIn M B.G ∧ (|B.r₀| ≤ (M : ℤ) ∧ |B.r₁| ≤ (M : ℤ)) ∧ B.rects.length ≤ M ∧ ∀ x ∈ B.rects, rectIn (M : ℤ) x

def datedNum {X : Body} (StN : ℕ → X.St → Prop) (M : ℕ) (s : DSt X) : Prop :=
  baseIn M s.B ∧ (s.log.length ≤ M ∧ ∀ v ∈ s.log, pIn M v.c) ∧ s.k ≤ M ∧ (∀ f, s.fin = some f → Sized (M : ℤ) (indexN f.2)) ∧ StN M s.st

def fewN (M : ℕ) (s : Option RectIndex) : Prop := ∀ A, s = some A → Sized (M : ℤ) (indexN A)

def manyN {T G : SMaker} (NT : ℕ → T.State → Prop) (NG : ℕ → G.State → Prop) (M : ℕ) (s : MSt T G) : Prop :=
  calcIn M s.C ∧ s.gs.size ≤ M ∧ ∀ x ∈ s.gs, chairIn NT M x.t ∧ (∀ l, x.l = some l → chairIn NG M l) ∧ x.m ≤ M

def eitherN {α β : Type} (P : ℕ → α → Prop) (Q : ℕ → β → Prop) (M : ℕ) : α ⊕ β → Prop
  | .inl s => P M s
  | .inr s => Q M s

/-- **The numbers of all levels.** -/
def fixN : (h : ℕ) → (leg : Bool) → ℕ → (fixS solvers h leg).State → Prop
  | 0, leg => eitherN (fun _ _ => True) (datedNum (X := few leg) fewN)
  | h + 1, leg => eitherN (fun _ _ => True) (eitherN (datedNum (X := few leg) fewN) (datedNum (X := many solvers leg (fixS solvers h false) (fixS solvers h true)) (manyN (fixN h false) (fixN h true))))

def fixedNum (leg : Bool) (M : ℕ) (s : (fixed solvers leg).State) : Prop := s.1 ≤ M ∧ fixN s.1 leg M s.2

variable {b : ℕ} {W : Truth} {E : Env} {r : Life} {leg : Bool} {k h e M C : ℕ}

/-! ### Rectangles and indices -/

section
variable (hW : W.Ok b) (R : r.Right W) (g : Right leg W r.G) (hG : givenIn C r.G) (hC : 12 * W.n + 5 ≤ C)
include hW R g hG hC

theorem scene_in (D : ℕ) : (sceneT leg r.G (ptsOf W r.G.I D)).val.2.length ≤ 2 * W.n + 1 ∧ ∀ x ∈ (sceneT leg r.G (ptsOf W r.G.I D)).val.2, rectIn (2 * C : ℤ) x ∧ |x.2| ≤ C := by
  have pl := R.place.slab; have pl' := R.place.labels
  cases leg with
  | true =>
    have e : (sceneT true r.G (ptsOf W r.G.I D)).val.2 = (Bottom.legsOf W r.G D).2 := by simp [sceneT, Bottom.legsOf]
    rw [e]
    obtain ⟨-, l1, l2⟩ := Bottom.legs_in hW R hG hC D
    exact ⟨by omega, fun x hx => ⟨(l2 x hx).1, (l2 x hx).2.trans (by omega)⟩⟩
  | false =>
    obtain ⟨a, ha⟩ := scene_ok
    have l := (ha D hW g).2.2.1.1
    have n := pts_le hW g.place D
    refine ⟨by omega, fun x hx => ?_⟩
    obtain ⟨⟨r1, r2⟩, ⟨r3, r4⟩, r5⟩ := Size.triangle_in (Bottom.pts_fit hW r.G.I D) pl.2.1 pl'.2.1 x hx
    have w : |x.2| ≤ C := by omega
    refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, by omega⟩, w⟩ <;> rw [abs_le] <;> omega

theorem names_in : |r₀Of leg r.G| ≤ (2 * C : ℤ) ∧ |r₁Of leg r.G| ≤ (2 * C : ℤ) := by
  obtain ⟨-, -, ⟨-, ⟨c3, c4⟩, -⟩, -, ⟨k1, -⟩, i₀, -, -⟩ := hG
  rw [abs_le] at *
  unfold r₀Of r₁Of
  cases leg
  · simp only [Bool.false_eq_true, if_false]; rw [abs_le]; omega
  · simp only [if_true]; rw [abs_le]; omega

theorem fresh_in {D : ℕ} (hD : r.G.I.D₀ ≤ D) : Sized ((20 * C ^ 3 : ℕ) : ℤ) (indexN ((baseOf leg W r.G).freshT leg (r.G.I.own W r.G.I.D₀ D).reverse).val.2) := by
  have pz : (nowT r.G.Z (r.G.I.own W r.G.I.D₀ D).reverse).val = ptsOf W r.G.I D := by rw [R.list]; exact now_own hW hD
  obtain ⟨X, hX⟩ : ∃ X, X = (sceneT leg r.G (ptsOf W r.G.I D)).val.2 ++ (sceneT leg r.G (ptsOf W r.G.I r.G.I.D₀)).val.2.map fun x : Rect => ((x.1, -x.2) : Rect) := ⟨_, rfl⟩
  have ev : ((baseOf leg W r.G).freshT leg (r.G.I.own W r.G.I.D₀ D).reverse).val.2 = (rectsT (r₀Of leg r.G) (r₁Of leg r.G) r.G.I.d r.G.I.e X).val := by
    simp only [Base.freshT, baseOf, val_bind, val_pure, pz, gapT, val_mapL, val_appendL, hX]
  obtain ⟨a1, a2⟩ := scene_in hW R g hG hC D
  obtain ⟨b1, b2⟩ := scene_in hW R g hG hC r.G.I.D₀
  have len : X.length ≤ C := by rw [hX, List.length_append, List.length_map]; omega
  have wt := Size.weight_le (L := X) (w := C) fun x hx => by
    rw [hX] at hx
    rcases List.mem_append.1 hx with h | h
    · exact (a2 x h).2
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
      rw [abs_neg]; exact (b2 y hy).2
  obtain ⟨n1, n2⟩ := names_in hW R g hG hC
  have pl' := R.place.labels
  rw [ev]
  refine (Size.rects_in (H := (2 * C : ℤ)) ⟨⟨n1, n2⟩, by rw [abs_le]; omega, by rw [abs_le]; omega⟩ _).mono ?_
  have C5 : (5 : ℤ) ≤ C := by omega
  have l : (X.length : ℤ) ≤ C := by exact_mod_cast len
  have q : (X.length : ℤ) * C ≤ C * C := mul_le_mul_of_nonneg_right l (by omega)
  have c2 : 5 * (C : ℤ) ≤ C * C := mul_le_mul_of_nonneg_right C5 (by omega)
  have c3 : 5 * ((C : ℤ) * C) ≤ C * (C * C) := mul_le_mul_of_nonneg_right C5 (by positivity)
  have e3 : ((20 * C ^ 3 : ℕ) : ℤ) = 20 * ((C : ℤ) * (C * C)) := by push_cast; ring
  rw [e3]; omega

/-- **The common part**, after every command. -/
theorem dated_in {X : Body} {StN : ℕ → X.St → Prop} (o : Once r) (hM : 20 * C ^ 3 ≤ M) (now : r.now ≤ M) (hk : k ≤ r.cs.length) (st : StN M (bst leg X r k)) : datedNum StN M (r.splay (dated leg X) k) := by
  obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := play_dated (X := X) R hW o g k hk
  have C5 : 5 ≤ C := by omega
  have big : 2 * C ≤ M := le_trans (Nat.mul_le_mul (by norm_num) (Nat.le_self_pow (by norm_num) C)) hM
  have bz : (2 * C : ℤ) ≤ M := by exact_mod_cast big
  obtain ⟨n1, n2⟩ := names_in hW R g hG hC
  obtain ⟨b1, b2⟩ := scene_in hW R g hG hC r.G.I.D₀
  have few := own_few (W := W) r.G.I r.G.I.D₀ (r.date k)
  have dn := Clock.date_now R hk
  have pl := R.place.slab; have pl' := R.place.labels; have X12 := hW.pos.2
  refine ⟨?_, ⟨?_, fun v hv => ?_⟩, ?_, fun f hf => ?_, st⟩
  · rw [h1]
    refine ⟨Bottom.givenIn.mono (by omega) hG, ⟨n1.trans bz, n2.trans bz⟩, by show (sceneT leg r.G _).val.2.length ≤ M; omega, fun x hx => ?_⟩
    obtain ⟨⟨⟨q1, q2⟩, ⟨q3, q4⟩, q5⟩, -⟩ := b2 x hx
    exact ⟨⟨q1.trans bz, q2.trans bz⟩, ⟨q3.trans bz, q4.trans bz⟩, q5.trans bz⟩
  · rw [h2, List.length_reverse]; omega
  · rw [h2, List.mem_reverse] at hv
    obtain ⟨a, b, c, d⟩ := of_decide_eq_true (List.mem_filter.1 hv).2
    constructor <;> rw [abs_le] <;> omega
  · rw [h3, List.length_reverse]; omega
  · by_cases q : r.fin k
    · rw [h4 q] at hf
      obtain rfl := Option.some.inj hf
      exact (fresh_in hW R g hG hC dn.1).mono (by exact_mod_cast hM)
    · rw [h5 q] at hf; cases hf

theorem few_in (o : Once r) (hM : 20 * C ^ 3 ≤ M) (hk : k ≤ r.cs.length) : fewN M (bst leg (few leg) r k) := by
  rw [few_state R hW o g k hk]
  split_ifs
  · intro A hA
    obtain rfl := Option.some.inj hA
    exact (fresh_in hW R g hG hC (Clock.date_now R hk).1).mono (by exact_mod_cast hM)
  · intro A hA; cases hA
end

end RangeLIS.Short.Fixed
