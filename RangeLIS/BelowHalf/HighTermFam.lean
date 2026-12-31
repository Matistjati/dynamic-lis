module

public import RangeLIS.BelowHalf.HighTermDefs
public import RangeLIS.BelowHalf.HighTermNumbers
public import RangeLIS.BelowHalf.RouteDuoBuild
public import RangeLIS.BelowHalf.RouteDuoPush

/-!
# Range LIS with both operations below `√n`, 7 and: one family of a high term, in a run that is fixed in advance

The theorems on families with two levels (`RouteDuoGood.lean`) with the numbers of a run: `T = R ^ 4`, width `T ^ 2`, `r ≤ R ^ 3` sources, `26 R` main pieces, fewer than `R ^ 2` marks strictly
inside of each. `o` is the orientation.

* **`FamAt.make`**: the installation. **`FamAt.push`**: one phase in the span, on average. `FamAt.idle`: a phase outside of the span.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Frame

open Steps WaveLIS
open Route (Duo Rooted)
open Piece (Turns)
open Odds (gridAt gridN headAt)
open Scale (side)

variable {a c : ℕ} {E : Gear} {M : Tools a c E} {C : Ctx a c} {o : Bool} {lo hi : ℤ} {t : ℕ} {ps : List Point}

/-! ### Numbers -/

theorem Tools.one_le (M : Tools a c E) (C : Ctx a c) : 3 ≤ M.u C := by have := (M.room C).1; unfold Tools.u; omega

theorem side_pos (n : ℕ) : 1 ≤ side n := by have := Scale.two_le_side n; omega

theorem small_R (n : ℕ) : side n ≤ side n ^ 3 ∧ 1 ≤ side n ^ 3 ∧ side n ^ 3 ≤ side n ^ 4 :=
  ⟨Nat.le_self_pow (by norm_num) _, Nat.one_le_pow _ _ (side_pos n), Nat.pow_le_pow_right (side_pos n) (by norm_num)⟩

theorem pieces_le (C : Ctx a c) : wide C.f ≤ (((side C.n ^ 4) ^ 2 : ℕ) : ℤ) * ((25 * side C.n : ℕ) : ℤ) := by
  have h := Scale.pieces (Scale.two_le_side C.n) (Scale.le_pow_side C.n) (X := 2 * C.f.length) (by have := C.width; omega)
  change _ / (side C.n ^ 4) ^ 2 + 1 ≤ _ at h
  have p : 0 < (side C.n ^ 4) ^ 2 := by have := side_pos C.n; positivity
  have e : 2 * C.f.length ≤ (side C.n ^ 4) ^ 2 * (25 * side C.n) := by
    have h2 := Nat.lt_div_mul_add (a := 2 * C.f.length) p
    have h3 := Nat.mul_le_mul_left ((side C.n ^ 4) ^ 2) h
    have h4 : (side C.n ^ 4) ^ 2 * (2 * C.f.length / (side C.n ^ 4) ^ 2 + 1) = 2 * C.f.length / (side C.n ^ 4) ^ 2 * (side C.n ^ 4) ^ 2 + (side C.n ^ 4) ^ 2 := by ring
    omega
  unfold wide
  exact_mod_cast e

/-! ### One phase -/

theorem Ctx.runs (C : Ctx a c) (o : Bool) (hy : 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ 2 * C.n) (ht : t ≤ C.zs.length) :
    Route.World C.cov (gridN C.n) (side C.n ^ 4) 0 (wide C.f) lo hi (C.past o t) (C.frames lo hi (((side C.n ^ 4) ^ 2 : ℕ) : ℤ)) (C.view o lo hi t) :=
  C.world o hy (by push_cast; nlinarith [sq_nonneg ((side C.n : ℤ) ^ 4)]) ht

/-- The point of a phase lies between the borders. -/
theorem Ctx.head_col (C : Ctx a c) (o : Bool) (h : t < C.zs.length) : 0 < (headAt C.n C.f o C.zs[t]).1 ∧ (headAt C.n C.f o C.zs[t]).1 ≤ wide C.f := by
  have hz : 0 < C.zs[t].head.1 ∧ C.zs[t].head.1 ≤ wide C.f := by
    have hn := C.next h
    split_ifs at hn
    · exact (C.inside _ _ hn.1).1
    · exact (C.inside _ _ hn.1).1
  cases o with
  | false => exact hz
  | true => change 0 < wide C.f + 1 - C.zs[t].head.1 ∧ wide C.f + 1 - C.zs[t].head.1 ≤ wide C.f; omega

theorem Ctx.view_turns (C : Ctx a c) (o : Bool) (h : t < C.zs.length) (see : lo < (headAt C.n C.f o C.zs[t]).2 ∧ (headAt C.n C.f o C.zs[t]).2 ≤ hi) :
    Turns C.zs[t].fill (headAt C.n C.f o C.zs[t]) (C.view o lo hi t) (C.view o lo hi (t + 1)) :=
  Route.turns_box ⟨0, wide C.f, lo, hi⟩ (C.turns o h) (C.head_col o h) see

/-- A phase outside of the span changes nothing in it. -/
theorem Ctx.view_idle (C : Ctx a c) (o : Bool) (h : t < C.zs.length) (see : ¬ (lo < (headAt C.n C.f o C.zs[t]).2 ∧ (headAt C.n C.f o C.zs[t]).2 ≤ hi)) :
    C.view o lo hi (t + 1) = C.view o lo hi t := by
  have off : ∀ W : List Point, (Route.Frame.mk 0 (wide C.f) lo hi).box (W.erase (headAt C.n C.f o C.zs[t])) = (Route.Frame.mk 0 (wide C.f) lo hi).box W := fun W =>
    boxOf_erase_off (by simp only [WaveLIS.interior, decide_eq_false_iff_not]; tauto) W
  unfold Ctx.view
  obtain ⟨W, -, ⟨-, e1, e2⟩ | ⟨-, e1, e2⟩⟩ := Route.Turns.erased (C.turns o h)
  · rw [e1, e2, off]
  · rw [e1, e2, off]

theorem FamAt.idle {F : Duo E.ρ E.γ E.ν} (H : FamAt M C o lo hi t ps F) (h : t < C.zs.length)
    (see : ¬ (lo < (headAt C.n C.f o C.zs[t]).2 ∧ (headAt C.n C.f o C.zs[t]).2 ≤ hi)) : FamAt M C o lo hi (t + 1) ps F where
  is := by rw [C.view_idle o h see]; exact H.is.idle (C.passes o _ h) see
  young := H.young
  few := H.few
  pieces := H.pieces
  small := H.small

/-- **One phase in the span.** -/
theorem FamAt.push {F : Duo E.ρ E.γ E.ν} (H : FamAt M C o lo hi t ps F) (hy : 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ 2 * C.n) (h : t < C.zs.length)
    (see : lo < (headAt C.n C.f o C.zs[t]).2 ∧ (headAt C.n C.f o C.zs[t]).2 ≤ hi) :
    let r := F.push (E.kit C.env) (side C.n ^ 4) (headAt C.n C.f o C.zs[t]) C.zs[t].fill
    FamAt M C o lo hi (t + 1) ps r.val ∧ r.cost + famPot (M.u C) (side C.n ^ 4) r.val ≤ famPot (M.u C) (side C.n ^ 4) F + 1335 * M.u C * side C.n ^ 4 := by
  intro r
  have R2 := Scale.two_le_side C.n
  obtain ⟨-, p1, p2, -⟩ := Route.powers R2
  obtain ⟨a1, a2, a3, a4, a5⟩ := Duo.push_spec (M.good C) (C.runs o hy h.le) (C.runs o hy h) (C.passes o _ h) (M.room C).1 H.is H.young H.small (H.few.trans (by omega))
    (C.view_turns o h see) (C.head_col o h) see
  refine ⟨⟨a1, a2, H.few, by rw [a4]; exact H.pieces, a3⟩, ?_⟩
  obtain ⟨i1, i2⟩ := Route.inner_le R2 (le_refl (side C.n ^ 2))
  have i0 := Route.outer_le R2 H.few H.pieces
  have T0 : 1 ≤ side C.n ^ 4 := Nat.one_le_pow _ _ (side_pos _)
  exact Route.phase_price T0 i0 i1 (Route.fresh_le T0 i0) (Route.fresh_le T0 i2) a5

/-! ### The installation -/

/-- **The installation of a family.** -/
theorem FamAt.make {mk : ℕ → Point → ℤ → Steps E.ρ} (hy : 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ 2 * C.n) (ht : t ≤ C.zs.length)
    (hmk : Rooted (M.inv C) (M.u C) hi (wide C.f) (C.view o lo hi t) ps mk) (few : ps.length ≤ side C.n ^ 3) (chain : ps.Pairwise fun p q => q.1 < p.1 ∧ p.2 < q.2)
    (high : ∀ p ∈ ps, lo ≤ p.2 ∧ p.2 ≤ hi) (cols : ∀ p ∈ ps, 0 ≤ p.1 ∧ p.1 ≤ wide C.f) :
    let r := Duo.build (E.kit C.env) mk lo hi (((side C.n ^ 4) ^ 2 : ℕ) : ℤ) (wide C.f) (side C.n * side C.n) ps ps.reverse (C.view o lo hi t)
    FamAt M C o lo hi t ps r.val ∧ famPot (M.u C) (side C.n ^ 4) r.val = 0 ∧ r.cost ≤ 30 * M.u C * ((C.view o lo hi t).length + 81 * side C.n ^ 7) := by
  intro r
  have R2 := Scale.two_le_side C.n
  obtain ⟨-, p1, p2, -⟩ := Route.powers R2
  have T0 : 0 < side C.n ^ 4 := by omega
  have d0 : (0 : ℤ) < (((side C.n ^ 4) ^ 2 : ℕ) : ℤ) := by positivity
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := Duo.build_spec (M.good C) (C.runs o hy ht) (M.room C).1 hmk (few.trans (by omega)) chain high cols d0 (pieces_le C) (Nat.mul_pos (side_pos C.n) (side_pos C.n))
    fun a b h1 h2 h3 h4 => ⟨⟨h1, h2, h3⟩, h4, rfl, rfl⟩
  refine ⟨⟨a1, a2, few, a4.trans (by have := Route.main_marks few; omega), a3.mono (by rw [sq])⟩, ?_, a6.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Route.birth_le R2 few) _))⟩
  exact (congrArg (· / side C.n ^ 4) a5).trans (Nat.zero_div _)

end RangeLIS.BelowHalf.Frame
