import RangeLIS.Short.DeskStore
import RangeLIS.Curve.KSizeFindSwap

/-!
# Short proof, sizes of the numbers in the desks, 1: one cell

**Paper:** `sec:formal`, "The size of the numbers".  The stores of a live maximum are lazy: a change of an interval is a number at a node, and the numbers on a path are added.  So the stored numbers are not bounded by the values that they stand for; they grow with the changes.

A **clock** `a` bounds everything at one name: weights and scores are at most `a`, and the stored numbers at most `100 a²` (`Sm`).  One renewal with a path of `k` patches and the changes `ws` of the weights moves the clock by `k + |ws| + 1` (`swap_sm`).

| here | says |
|---|---|
| `Dic.All P` | all values that stand in a dictionary have the property `P` |
| `Sm a R` | the stored numbers of a version |
| `CelSm` | the initial functions, the ends, the weights and the scores |
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Steps
open RangeLIS.Curve
open RangeLIS.BelowHalf (Dual.Base Dual.Roots Dual.Is Dual.ReadsMat Dual.start)
open RangeLIS.BelowHalf.Meet (Mat Shape Rising)
open RangeLIS.BelowHalf.Store (Vec)
open RangeLIS.Curve.Size (BaseLow swap_in)

/-! ### All values of a dictionary -/

def Dic.All {β : Type} (P : β → Prop) : Dic β → Prop
  | .nil => True
  | .tip b => P b
  | .node l r => l.All P ∧ r.All P

section
variable {β : Type} {P Q : β → Prop}

theorem Dic.All.imp (h : ∀ b, P b → Q b) : ∀ {t : Dic β}, t.All P → t.All Q
  | .nil, _ => trivial
  | .tip b, a => h b a
  | .node _ _, a => ⟨Dic.All.imp h a.1, Dic.All.imp h a.2⟩

theorem Dic.All.sides {t : Dic β} (h : t.All P) : t.left.All P ∧ t.right.All P := by
  cases t with
  | nil => exact ⟨trivial, trivial⟩
  | tip b => exact ⟨trivial, trivial⟩
  | node l r => exact h

/-- **A new value**: nothing is asked of the number `k`. -/
theorem Dic.All.put {b : β} (hb : P b) : ∀ (d k : ℕ) (t : Dic β), t.All P → (Dic.putT b d k t).val.All P
  | 0, _, _, _ => hb
  | d + 1, k, t, h => by
    unfold Dic.putT
    simp only [val_bind, val_ite]
    split_ifs
    · exact ⟨Dic.All.put hb d _ _ h.sides.1, h.sides.2⟩
    · exact ⟨h.sides.1, Dic.All.put hb d _ _ h.sides.2⟩

theorem Dic.All.get : ∀ (d k : ℕ) (t : Dic β), t.All P → ∀ b, (Dic.getT d k t).val = some b → P b
  | 0, _, t, h, b, e => by
    cases t with
    | tip c => simp only [Dic.getT, val_bind, val_pure, Option.some.injEq] at e; subst e; exact h
    | nil => simp [Dic.getT] at e
    | node l r => simp [Dic.getT] at e
  | d + 1, k, t, h, b, e => by
    unfold Dic.getT at e
    simp only [val_bind, val_ite] at e
    split_ifs at e
    · exact Dic.All.get d _ _ h.sides.1 b e
    · exact Dic.All.get d _ _ h.sides.2 b e
end

/-! ### Paths and sums -/

theorem step_abs {S : Shape} {M M' : Mat} (h : OneStep S M M') {p j : ℤ} (f : S.Feas p j) : |M' p j - M p j| ≤ 1 := by
  obtain ⟨A, h | h⟩ := h
  all_goals
    by_cases q : A p j
    · have := h.gain p j q; rw [abs_le]; omega
    · have := h.same p j f q; rw [abs_le]; omega

/-- `k` patches change an entry by at most `k`. -/
theorem path_abs {S : Shape} {k : ℕ} {M M' : Mat} (h : Path S k M M') {p j : ℤ} (f : S.Feas p j) : |M' p j - M p j| ≤ k := by
  induction h with
  | refl _ => simp
  | step h s _ ih =>
    have := step_abs s f
    push_cast
    rw [abs_le] at *; omega

theorem total_abs (ws : List (Bool × ℤ × ℤ)) (p : ℤ) : |total ws p| ≤ ws.length := by
  induction ws with
  | nil => simp [total]
  | cons w ws ih =>
    have e : total (w :: ws) p = (if w.2.1 ≤ p ∧ p ≤ w.2.2 then BelowHalf.Dual.sign w.1 else 0) + total ws p := by simp [total]
    have : |(if w.2.1 ≤ p ∧ p ≤ w.2.2 then BelowHalf.Dual.sign w.1 else 0 : ℤ)| ≤ 1 := by
      unfold BelowHalf.Dual.sign; split_ifs <;> simp
    rw [e, List.length_cons]; push_cast
    rw [abs_le] at *; omega

/-! ### One cell -/

/-- The tags, values and minima of a version at the clock `a`. -/
def SmF (a : ℕ) (R : Dual.Roots) : Prop := R.Fits (50 * (a : ℤ) ^ 2) (a + 50 * (a : ℤ) ^ 2)

/-- The frame of a tree: its first and last place, and its depth. -/
def Fr (a : ℕ) (v : Vec) : Prop := (|v.lo| ≤ (a : ℤ) ∧ |v.hi| ≤ (a : ℤ)) ∧ v.d ≤ 2 * a + 3

/-- **The stored numbers of a version** at the clock `a`. -/
def Sm (a : ℕ) (R : Dual.Roots) : Prop := SmF a R ∧ Fr a R.b ∧ Fr a R.G ∧ Fr a R.u ∧ Fr a R.z

theorem Fr.mono {a a' : ℕ} {v : Vec} (h : Fr a v) (l : a ≤ a') : Fr a' v :=
  ⟨⟨h.1.1.trans (by exact_mod_cast l), h.1.2.trans (by exact_mod_cast l)⟩, h.2.trans (by omega)⟩

theorem fr_of {mins : Prop} {f F : ℤ → ℤ} {lo hi : ℤ} {v : Vec} {a : ℕ} (h : Vec.Is mins f lo hi v F) (h1 : |lo| ≤ (a : ℤ)) (h2 : |hi| ≤ (a : ℤ)) : Fr a v := by
  have s := h.small (2 * a) (by rw [abs_le] at h1 h2; push_cast; omega)
  have t := Curve.Size.lg_small (2 * a)
  exact ⟨⟨by rw [h.lo_eq]; exact h1, by rw [h.hi_eq]; exact h2⟩, by omega⟩

theorem SmF.mono {a a' : ℕ} {R : Dual.Roots} (h : SmF a R) (l : a ≤ a') : SmF a' R := by
  have l' : (a : ℤ) ≤ a' := by exact_mod_cast l
  have : (a : ℤ) ^ 2 ≤ (a' : ℤ) ^ 2 := pow_le_pow_left₀ (by positivity) l' 2
  exact BelowHalf.Dual.Roots.Fits.mono h (by omega) (by omega)

theorem Sm.mono {a a' : ℕ} {R : Dual.Roots} (h : Sm a R) (l : a ≤ a') : Sm a' R := ⟨h.1.mono l, h.2.1.mono l, h.2.2.1.mono l, h.2.2.2.1.mono l, h.2.2.2.2.mono l⟩

theorem start_sm (a : ℕ) (B : Dual.Base) : SmF a (Dual.start B).val := BelowHalf.Dual.start_size B (by positivity)

/-- The other numbers of one name in a cell. -/
structure CelSm (B : Dual.Base) (a : ℕ) (r0 r1 c0 c1 : ℤ) (w : ℤ → ℤ) (S : Mat) : Prop where
  pos : 1 ≤ a
  low : BaseLow B a
  ends : (|r0| ≤ a ∧ |r1| ≤ a) ∧ |c0| ≤ a ∧ |c1| ≤ a
  weight : ∀ p, r0 ≤ p → p ≤ r1 → |w p| ≤ a
  score : ∀ p z, (full r0 r1 c0 c1).Feas p z → |S p z| ≤ a

section
variable {B : Dual.Base} {a a' : ℕ} {r0 r1 c0 c1 : ℤ} {w w' : ℤ → ℤ} {S S' : Mat}

theorem low_mono {C C' : ℤ} (h : BaseLow B C) (l : C ≤ C') : BaseLow B C' :=
  ⟨fun x y a b c => (h.b x y a b c).trans l, fun x y a b c => (h.G x y a b c).trans l, fun x y a b c => (h.u x y a b c).trans l, fun x y a b c => (h.z x y a b c).trans l⟩

theorem CelSm.mono (h : CelSm B a r0 r1 c0 c1 w S) (l : a ≤ a') : CelSm B a' r0 r1 c0 c1 w S := by
  have l' : (a : ℤ) ≤ a' := by exact_mod_cast l
  exact ⟨h.pos.trans l, low_mono h.low l', ⟨⟨h.ends.1.1.trans l', h.ends.1.2.trans l'⟩, h.ends.2.1.trans l', h.ends.2.2.trans l'⟩, fun p x y => (h.weight p x y).trans l', fun p z f => (h.score p z f).trans l'⟩

theorem CelSm.congr (h : CelSm B a r0 r1 c0 c1 w S) (ew : ∀ p, r0 ≤ p → p ≤ r1 → w' p = w p) (eS : ∀ p z, (full r0 r1 c0 c1).Feas p z → S' p z = S p z) : CelSm B a r0 r1 c0 c1 w' S' :=
  ⟨h.pos, h.low, h.ends, fun p x y => by rw [ew p x y]; exact h.weight p x y, fun p z f => by rw [eS p z f]; exact h.score p z f⟩

/-- The clock moves by the changes. -/
theorem CelSm.move (h : CelSm B a r0 r1 c0 c1 w S) {k : ℕ} (hP : Path (full r0 r1 c0 c1) k S S') (ws : List (Bool × ℤ × ℤ)) : CelSm B (a + (k + ws.length + 1)) r0 r1 c0 c1 (fun p => w p + total ws p) S' := by
  have m := h.mono (Nat.le_add_right a (k + ws.length + 1))
  refine ⟨m.pos, m.low, m.ends, fun p x y => ?_, fun p z f => ?_⟩
  · have := h.weight p x y; have := total_abs ws p; push_cast; rw [abs_le] at *; omega
  · have := h.score p z f; have := path_abs hP f; push_cast; rw [abs_le] at *; omega

/-- The frames of a right version. -/
theorem CelSm.frames (h : CelSm B a r0 r1 c0 c1 w S) (ax : B.lo = r0 ∧ B.hi = r1 ∧ B.x0 = c0 ∧ B.x1 = c1) {Sh : Shape} {b₀ G₀ g₀ u₀ : ℤ → ℤ} {R : Dual.Roots} {M : Mat} {v G : ℤ → ℤ} (i : Dual.Is B Sh b₀ G₀ g₀ u₀ R M v G) :
    Fr a R.b ∧ Fr a R.G ∧ Fr a R.u ∧ Fr a R.z := by
  obtain ⟨rfl, rfl, rfl, rfl⟩ := ax
  obtain ⟨⟨e1, e2⟩, e3, e4⟩ := h.ends
  obtain ⟨u, hu, -⟩ := i.rootU
  obtain ⟨g, hg, -⟩ := i.rootZ
  exact ⟨fr_of i.rootB e1 e2, fr_of i.rootG e3 e4, fr_of hu e1 e2, fr_of hg e1 e2⟩

/-- **One renewal.** -/
theorem swap_sm {n κ φ ρ k : ℕ} {M₀ : Mat} {b₀ G₀ g₀ u₀ : ℤ → ℤ} (ax : B.lo = r0 ∧ B.hi = r1 ∧ B.x0 = c0 ∧ B.x1 = c1) (hB : B.Good κ (full r0 r1 c0 c1) M₀ b₀ G₀ g₀ u₀) (n1 : r1 - r0 ≤ n) (n2 : c1 - c0 ≤ n)
    {R : Dual.Roots} {G : ℤ → ℤ} {m : Entry} {Q : Screen} {ws : List (Bool × ℤ × ℤ)} (hR : Dual.Is B (full r0 r1 c0 c1) b₀ G₀ g₀ u₀ R S w G) (hm : Dual.ReadsMat m κ (full r0 r1 c0 c1) S)
    (hP : Path (full r0 r1 c0 c1) k S S') (hQ : Q.Good (full r0 r1 c0 c1) (fun p j => S' p j - S p j) κ φ ρ) (h : CelSm B a r0 r1 c0 c1 w S) (hs : SmF a R) : SmF (a + (k + ws.length + 1)) (swapT B m Q R ws).val.1 := by
  obtain ⟨rfl, rfl, rfl, rfl⟩ := ax
  have h' := h.move hP ws
  have m₀ := h.mono (Nat.le_add_right a (k + ws.length + 1))
  have p1 := h.pos
  obtain ⟨δ, eδ⟩ : ∃ δ, δ = k + ws.length + 1 := ⟨_, rfl⟩
  rw [← eδ] at h' m₀ ⊢
  have key := swap_in (Y := ((a + δ : ℕ) : ℤ)) (C₀ := ((a + δ : ℕ) : ℤ)) (O := 50 * (a : ℤ) ^ 2) hB n1 n2 hR hm hP hQ (by exact_mod_cast m₀.pos) (fun p j f => ⟨m₀.score p j f, h'.score p j f⟩)
    (fun p x y => ⟨m₀.weight p x y, h'.weight p x y⟩) m₀.ends.2 m₀.low (BelowHalf.Dual.Roots.Fits.mono hs le_rfl (by push_cast; omega))
  have e : (k : ℤ) + ws.length + 1 = δ := by rw [eδ]; push_cast; ring
  rw [e] at key
  have q : 50 * (a : ℤ) ^ 2 + 25 * ((a + δ : ℕ) : ℤ) * δ ≤ 50 * ((a + δ : ℕ) : ℤ) ^ 2 := by
    push_cast; nlinarith [mul_nonneg (Int.natCast_nonneg a) (Int.natCast_nonneg δ), mul_nonneg (Int.natCast_nonneg δ) (Int.natCast_nonneg δ)]
  exact BelowHalf.Dual.Roots.Fits.mono key q (by omega)
end

end RangeLIS.Short
