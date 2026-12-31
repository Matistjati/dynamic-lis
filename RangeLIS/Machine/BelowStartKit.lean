import RangeLIS.Machine.BelowStartLeaf
import RangeLIS.Machine.BelowAskRoot
import RangeLIS.Machine.BelowReady

/-!
# Start of the n^(4/9) structure: a new small piece between two cuts of a route, at any moment

`kit_build`: the condition of `kitS env`.`build` (`Own.kitBuild`): a small piece in any frame with coordinates up to `gridN n`, on any vectors after at most `E` changes, with one name for each vector.
It is used for a new family, and whenever a piece of a route is cut again (`refresh`).
That a vector may be read (`kit_rd`) is proved in `BelowAskRoot.lean`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 1100

namespace RangeLIS.Machine

open RangeLIS.BelowHalf RangeLIS.BelowHalf.Piece RangeLIS.BelowHalf.Frame RangeLIS.BelowHalf.Route Steps WaveLIS BlocksSafe
open Odds (gridN)

/-- The two descriptions of a place. -/
theorem BelowSafe.Place.start {σ : Setting} {env : Env} (H : BelowSafe.Place σ env) : BelowStart.Place σ env := by
  obtain ⟨Y, ws, e, hY, hw⟩ := H.std
  have hv := H.votes; have hf := H.far
  have n0 := H.pos
  have two := far_pos (σ := σ)
  rw [e] at hv ⊢
  refine BelowStart.Place.std H.real n0 hY ⟨by change 2 ^ 60 * (ws.length : ℤ) ≤ Far σ at hv; omega, fun w hw' => ?_⟩ hf
  have := hw w hw'
  have l : (2 : ℤ) ^ 1000 * ((env.n : ℤ) + 2) ^ 1 ≤ 2 ^ 1000 * ((env.n : ℤ) + 2) ^ 60 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by omega) (by norm_num)) (pow_nonneg (by norm_num) _)
  have m : (2 : ℤ) ^ 7 * ((env.n : ℤ) + 2) ≤ 2 ^ 1000 * ((env.n : ℤ) + 2) := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by norm_num)) (by omega)
  rw [pow_one] at l
  have : (w : ℤ) ≤ 2 ^ 7 * ((env.n : ℤ) + 2) := by push_cast; omega
  omega

namespace BelowStart

variable {σ : Setting} {env : Env} {F : Route.Frame} {ins : List (ℤ × Root)} {Z : List Point}

/-- The spot of a piece of a route. -/
theorem kit_spot (P : Place σ env) (hF : Fits (gridN env.n) F Z) {a b : ℤ} (ha : |a| ≤ 2 * gridN env.n + 2) (hb : |b| ≤ 2 * gridN env.n + 2) :
    SpotOk σ (gridN env.n) ⟨gridN env.n, four env.R, 256, env.ws, F.x₀, F.x₁, F.a, F.b, a, b⟩ := by
  obtain ⟨f1, f2, f3, f4, -, f6⟩ := hF
  have g : gridN env.n = 64 * (env.n + 2) := rfl
  have s := P.pars.2.1
  have e : four env.R = env.R ^ 4 := four_eq _
  exact P.spot (by omega) (by dsimp only; omega) (by dsimp only; omega) ⟨by norm_num, by norm_num⟩ rfl (by dsimp only; rw [abs_le]; omega) (by dsimp only; rw [abs_le]; omega) f3 f4 ha hb

theorem kit_box (hF : Fits (gridN env.n) F Z) : (∀ z ∈ Z, |z.1| ≤ 2 * ((gridN env.n : ℕ) : ℤ) + 2 ∧ |z.2| ≤ (gridN env.n : ℕ)) ∧ Z.length ≤ 2 * gridN env.n + 1 := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := hF
  have l := f5.length
  refine ⟨fun z hz => ?_, by omega⟩
  have := f5.2 z hz
  exact ⟨by rw [abs_le]; omega, this.2.2⟩

/-- Vectors as weights of names. -/
theorem vec_ink (H : BelowSafe.Place σ env) {R : Array (ℤ × Root)} (hi : ∀ p ∈ R, VecK env.n env.E p.2) :
    (∀ i t : ℤ, |t| ≤ 2 * Far σ → C.RangeLIS.BelowHalf.Route.OfPiece.wtS.Safe σ Root rootVecs R i t (Own.kitRd σ env) (Own.kitFix σ env)) ∧ ∀ i t : ℤ, |((OfPiece.ink rootVecs R).wt i t).val| ≤ Far σ := by
  have far := far_pos (σ := σ)
  have w := H.words.big.high
  obtain ⟨l, l1⟩ := H.lin
  refine ⟨fun i t ht x hx => Below.Ask.kit_rd H (by omega) (hi x (Array.mem_of_getElem? hx)) ht, fun i t => ?_⟩
  change |(OfPiece.wtS rootVecs R i t).val| ≤ _
  unfold OfPiece.wtS
  cases hr : R[i.toNat]? with
  | none => simp; omega
  | some p =>
    have := root_rd (hi p (Array.mem_of_getElem? hr)).1 t
    simp only [val_bind]
    exact le_trans this (by have := (Nat.cast_nonneg (α := ℤ) env.E); push_cast at w; omega)

/-- **A new small piece** between two cuts, on the present vectors. -/
theorem kit_build (H : BelowSafe.Place σ env) (hF : Fits (gridN env.n) F Z) (hl : ins.length ≤ gridN env.n) (hi : ∀ p ∈ ins, |p.1| ≤ gridN env.n ∧ VecK env.n env.E p.2) : Own.kitBuild σ env F ins Z := by
  have P := H.start
  have far := far_pos (σ := σ)
  have g : gridN env.n = 64 * (env.n + 2) := rfl
  have small := P.small (a := 2 * gridN env.n + 4) (by omega)
  have mem : ∀ {p}, p ∈ (toArrayL ins).val → p ∈ ins := fun h => by rwa [val_toArrayL, List.mem_toArray] at h
  obtain ⟨k1, k2⟩ := vec_ink H (R := (toArrayL ins).val) fun p hp => (hi p (mem hp)).2
  have sz : ((toArrayL ins).val.size : ℤ) = ins.length := by rw [val_toArrayL, List.size_toArray]
  have hs := kit_spot P hF (a := 0) (b := ((toArrayL ins).val.size : ℤ) - 1) (by simp; omega) (by rw [abs_le]; omega)
  have half : ∀ {z : ℤ}, |z| ≤ 2 * gridN env.n + 4 → σ.Half z := fun h => half_in (by push_cast at small; omega)
  have back : ∀ {z : ℤ}, σ.Half z → |z| ≤ 2 * Far σ := fun h => (H.room.half.1 h).trans (by omega)
  refine ⟨fun _ _ => wd_fit (by simp; omega), fun _ _ => ⟨?_, ?_, ?_, ?_⟩⟩
  · rintro _ rfl; exact wd_fit (by rw [abs_le]; omega)
  · rintro _ rfl a t ⟨-, h2⟩ -; exact k1 a t (back h2)
  · rintro _ rfl _ rfl _ _
    exact piece_build hs ⟨k2, fun i t h1 h2 => ⟨half h1, half h2⟩, fun i h => half h⟩ (kit_box hF).1 (kit_box hF).2
  · rintro _ rfl _ rfl r hr
    have nr := Piece.build_near (H := gridN env.n) innerK _ (OfPiece.ink rootVecs (toArrayL ins).val) hs.a hs.b (kit_box hF).1 (kit_box hF).2 hs.n0 hs.n1
    have low : ∀ i : ℤ, |((OfPiece.ink rootVecs (toArrayL ins).val).low i).val| ≤ gridN env.n := fun i => by
      change |(OfPiece.lowS (toArrayL ins).val i).val| ≤ _
      unfold OfPiece.lowS
      cases hr : (toArrayL ins).val[i.toNat]? with
      | none => simp
      | some p => exact (hi p (mem (Array.mem_of_getElem? hr))).1
    subst hr
    obtain ⟨f1, f2, -⟩ := hs.facts
    refine ⟨fun q s i is => |q.b| ≤ gridN env.n ∧ Piece.Near (2 * gridN env.n + 2) s ∧ i + is.length ≤ ins.length, ⟨hs.b, nr, by simp⟩, ?_⟩
    intro q s i is h; obtain ⟨h1, h2, h3⟩ := h
    refine ⟨fun x xs _ a t h _ => k1 a t (back h.2), fun x xs _ a h => trivial, ?_, ?_, ?_⟩
    · rintro x xs rfl _ _ _
      rw [List.length_cons] at h3
      refine ⟨half (by rw [abs_le]; omega), ?_, ?_⟩
      · rintro _ rfl; exact vec_start (Wd.of ((low _).trans (by omega))) (Wd.of (h1.trans (by omega)))
      · obtain ⟨a, b, -⟩ := h2.tab
        exact table_start (Wd.of (by rw [a]; simp; omega)) (Wd.of (b.trans (by omega)))
    · rintro x xs rfl
      rw [List.length_cons] at h3
      exact ⟨h1, h2, by omega⟩
    · rintro x xs rfl
      rw [List.length_cons] at h3
      exact wd_fit (by rw [abs_le]; omega)

end BelowStart

end RangeLIS.Machine
