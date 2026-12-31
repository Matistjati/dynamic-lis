import RangeLIS.PaperText.CTimeArr
import RangeLIS.PaperText.CCountRepairs

/-! # Time, 12: what a copy stores ("What is stored", §"Probes and external events"), and the invariant

A copy is a list with one array for each scale; its cells are the windows. A short window has the structure for its scores and the switch tree with its companion;
another window has for each random number `χ_q` its layer: the structure for the legs, the first tree with its companion, the second tree. (A layer that is
dropped is stored as a layer without pivots.) `IsCopy` is **the invariant**: every stored tree belongs to the present points, keys and profile.

The structures for the scores are a black box here (`Scores`), as in the text: (F1) and (F2) of §"Local events" are its contract. -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText Steps

/-- The point `c` appears (`P' = P + c`) or disappears (`P = P' + c`). -/
def Toggle (c : ℕ × ℕ) (P P' : Finset (ℕ × ℕ)) : Prop := (c ∉ P ∧ P' = insert c P) ∨ (c ∉ P' ∧ P = insert c P')

/-- (F2), the interval of the columns `z ≥ p₂` for which the second leg of the pivot number `i` changes: "call it `H_p`". -/
def F2b (M : ℕ) (P P' : Finset (ℕ × ℕ)) (W : ℕ × ℕ) (R : Array (ℕ × ℕ)) (I : Array (ℕ × ℕ)) : Prop :=
  I.size = R.size ∧ ∀ i < R.size, ∀ z, R[i]!.2 ≤ z → z ≤ W.2 → (ch P' R[i]! (M, z) ≠ ch P R[i]! (M, z) ↔ I[i]!.1 ≤ z ∧ z ≤ I[i]!.2)

/-- (F1), the bands: "It also returns, for all `z ∈ [k*,β]`, the interval of all `x ∈ [α,k*)` with `T↑(x,z) > T↓(x,z)`, as a function of `z` with `O(S)` pieces." An entry is
`(s₀,s₁,r₀)`: the first and the last column of a band, and the least of its starts. -/
def F1b (M : ℕ) (Pu Pl : Finset (ℕ × ℕ)) (W : ℕ × ℕ) (k : ℕ) (B : List (ℕ × ℕ × ℕ)) : Prop :=
  (∀ s0 s1, IsBand M Pu Pl W k s0 s1 → (s0, s1, sInf (gain M Pu Pl W.1 k s0 : Set ℕ)) ∈ B) ∧ ∀ b ∈ B, b.1 ≤ b.2.1 ∧ b.2.1 ≤ W.2

/-- **(F1) and (F2) as a black box.** `is1 P W s`: the structure `s` belongs to the scores `T(x,z)` of the points `P` in the short window `W`. `is2 P W D R a s`: `s` belongs to
the legs of the pivots `R` in the window `W` of scale `D`, and at most `a` local events have happened since its build. As in `lem:layer`, (F2) is promised only for `a < S`. A value is read in at most `τ` steps. `tg1`, `tg2` change the structure when the point `c` appears or disappears, in at most
`b1` steps and, for `r` pivots in a window of scale `D`, `b2 D r` steps; the change returns the two lists of (F1), and the two lists of intervals of (F2). The conditions on the
lengths of the points are those that hold for at most `S` local events. -/
structure Scores (S M Y τ b1 : ℕ) (b2 : ℕ → ℕ → ℕ) where
  σ1 : Type
  σ2 : Type
  rt : σ1 → ℕ → ℕ → Steps ℤ
  ra : σ2 → ℕ → ℕ → Steps ℤ
  rb : σ2 → ℕ → ℕ → Steps ℤ
  tg1 : σ1 → ℕ × ℕ → Steps (σ1 × List ℕ × List (ℕ × ℕ × ℕ))
  tg2 : σ2 → ℕ × ℕ → Steps (σ2 × List (ℕ × ℕ) × Array (ℕ × ℕ))
  is1 : Finset (ℕ × ℕ) → ℕ × ℕ → σ1 → Prop
  is2 : Finset (ℕ × ℕ) → ℕ × ℕ → ℕ → Array (ℕ × ℕ) → ℕ → σ2 → Prop
  rt_ok : ∀ {P W s}, is1 P W s → ∀ x z, W.1 ≤ x → x ≤ z → z ≤ W.2 → (rt s x z).val = T M P x z ∧ (rt s x z).cost ≤ τ
  ra_ok : ∀ {P W D R a s}, is2 P W D R a s → ∀ j < R.size, ∀ x, W.1 ≤ x → x < R[j]!.2 → (ra s j x).val = ch P (0, x) R[j]! ∧ (ra s j x).cost ≤ τ
  rb_ok : ∀ {P W D R a s}, is2 P W D R a s → ∀ i < R.size, ∀ z, R[i]!.2 ≤ z → z ≤ W.2 → (rb s i z).val = ch P R[i]! (M, z) ∧ (rb s i z).cost ≤ τ
  /-- only the points with keys in the window count; an event outside of the window counts for `a`, too -/
  keep1 : ∀ {P P' W s}, is1 P W s → inWin P' W = inWin P W → is1 P' W s
  keep2 : ∀ {P P' W D R a s}, is2 P W D R a s → inWin P' W = inWin P W → is2 P' W D R (a+1) s
  tg1_ok : ∀ {P P' W s c}, is1 P W s → IsPts M Y P → IsPts M Y P' → Toggle c P P' → W.1 < c.2 → c.2 ≤ W.2 → W.2 ≤ Y →
    len (inWin P W) ≤ 801 * S → len (inWin P' W) ≤ 801 * S → is1 P' W (tg1 s c).val.1 ∧
    (∀ x z, W.1 < x → x ≤ z → z ≤ W.2 → T M P' x z - T M P' (x-1) z ≠ T M P x z - T M P (x-1) z → x ∈ (tg1 s c).val.2.1) ∧
    F1b M (P ∪ P') (P ∩ P') W c.2 (tg1 s c).val.2.2 ∧ (tg1 s c).val.2.1.length ≤ b1 ∧ (tg1 s c).val.2.2.length ≤ b1 ∧ (tg1 s c).cost ≤ b1
  tg2_ok : ∀ {P P' W D R a s c}, is2 P W D R a s → a < S → IsPts M Y P → IsPts M Y P' → Toggle c P P' → W.1 < c.2 → c.2 ≤ W.2 → W.2 ≤ Y →
    is2 P' W D R (a+1) (tg2 s c).val.1 ∧
    ((tg2 s c).val.2.1.length = R.size ∧ ∀ i < R.size, ∀ x, W.1 ≤ x → x < R[i]!.2 →
      (ch P' (0, x) R[i]! ≠ ch P (0, x) R[i]! ↔ (tg2 s c).val.2.1[i]!.1 ≤ x ∧ x ≤ (tg2 s c).val.2.1[i]!.2)) ∧
    F2b M P P' W R (tg2 s c).val.2.2 ∧ (tg2 s c).cost ≤ b2 D R.size

/-- What is stored for one window. `bs` are the bands and the last component of a layer are the intervals `H_p` of the last local event: "We keep the second one until the
event is over and call it `H_p` for the pivot `p = p_i`." (They belong to no invariant of the copy.) -/
inductive Body (Q : ℕ) (σ1 σ2 : Type) where
  | short (t : Duo ℕ) (s : σ1) (bs : List (ℕ × ℕ × ℕ))
  | long (l : List (Fin Q × Lay × σ2 × Array (ℕ × ℕ)))

/-- A window with its scale. -/
structure Win (Q : ℕ) (σ1 σ2 : Type) where
  D : ℕ
  W : ℕ × ℕ
  B : Body Q σ1 σ2

instance {Q : ℕ} {σ1 σ2 : Type} : Inhabited (Win Q σ1 σ2) := ⟨⟨0, (0, 0), .long []⟩⟩

variable {Q τ b1 : ℕ} {b2 : ℕ → ℕ → ℕ}

/-- The trees and the structures for the scores of one window belong to the present state. -/
def IsBody (C : View Q) (Sc : Scores C.S C.M C.Y τ b1 b2) (ag : ℕ) (K0 : Finset ℕ) (lam D : ℕ) (W : ℕ × ℕ) : Body Q Sc.σ1 Sc.σ2 → Prop
  | .short t s _ => D = C.S ∧ IsShort C K0 W lam t ∧ Sc.is1 C.P W s
  | .long l => 2 * C.S ≤ D ∧ l.map Prod.fst = List.finRange Q ∧
      ∀ e ∈ l, IsLay C K0 W D (C.χ e.1) lam e.2.1 ∧ Sc.is2 C.P W D e.2.1.second.R ag e.2.2.1

/-- The array has the windows of scale `D`, in order. -/
structure IsRow (C : View Q) (Sc : Scores C.S C.M C.Y τ b1 b2) (ag : ℕ) (K0 : Finset ℕ) (lam D : ℕ) (a : Array (Win Q Sc.σ1 Sc.σ2)) : Prop where
  arr : WinArr Win.W a
  size : a.size ≤ 2 ^ lam
  set : ∀ W, W ∈ windows C.M C.Y C.P0 D ↔ ∃ i < a.size, a[i]!.W = W
  body : ∀ i < a.size, a[i]!.D = D ∧ IsBody C Sc ag K0 lam D a[i]!.W a[i]!.B

/-- **The invariant of a copy.** -/
structure IsCopy (C : View Q) (Sc : Scores C.S C.M C.Y τ b1 b2) (ag : ℕ) (K0 : Finset ℕ) (lam : ℕ) (G : List (Array (Win Q Sc.σ1 Sc.σ2))) : Prop where
  len : G.length ≤ Nat.log 2 C.M + 1
  sound : ∀ a ∈ G, ∃ D, IsScale C.S C.M D ∧ IsRow C Sc ag K0 lam D a
  full : ∀ D, IsScale C.S C.M D → ∃ a ∈ G, IsRow C Sc ag K0 lam D a

/-! ## What a probe does in one window -/

variable {C : View Q} {Sc : Scores C.S C.M C.Y τ b1 b2}

/-- "`Probe(z)` asks every window": the answers of one window. -/
def askWin {σ1 σ2 : Type} (rt : σ1 → ℕ → ℕ → Steps ℤ) (ra rb : σ2 → ℕ → ℕ → Steps ℤ) (rf : ℕ → Steps ℤ) (z : ℕ) (w : Win Q σ1 σ2) : Steps (List (Option (Ans Q))) :=
  match w.B with
  | .short t s _ => do
    let r ← askShort Q rf (rt s) t z
    return [r]
  | .long l => traverseL (fun e => askLay rf (ra e.2.2.1) (rb e.2.2.1) w.D w.W e.1 e.2.1 z) l

theorem askWin_spec (hC : IsView C) {ag : ℕ} {K0 : Finset ℕ} {lam D : ℕ} (hD : IsScale C.S C.M D) {w : Win Q Sc.σ1 Sc.σ2} (hw : w.D = D) (hWm : w.W ∈ windows C.M C.Y C.P0 D)
    (h : IsBody C Sc ag K0 lam D w.W w.B) {rf : ℕ → Steps ℤ} (hrf : RdF C rf τ) (hl : 1 ≤ lam) {z : ℕ} (h1 : w.W.1 ≤ z) (h2 : z ≤ w.W.2) :
    (∀ a, some a ∈ (askWin Sc.rt Sc.ra Sc.rb rf z w).val → Answer C z a) ∧
    (∀ lo hi, D = C.S → IsLeast {x | BestIn ((winRows C.K w.W).filter (· ≤ z)) (fun x => (C.f x : ℤ) + T C.M C.P x z) x} lo →
      IsGreatest {x | BestIn ((winRows C.K w.W).filter (· ≤ z)) (fun x => (C.f x : ℤ) + T C.M C.P x z) x} hi →
      ∃ b, some b ∈ (askWin Sc.rt Sc.ra Sc.rb rf z w).val ∧ Same ⟨(C.f lo : ℤ) + T C.M C.P lo z, lo, hi, none⟩ b) ∧
    (∀ a q pb, 2 * C.S ≤ D → Answer C z a → a.piv = some (D, w.W, q, pb) → ∃ b, some b ∈ (askWin Sc.rt Sc.ra Sc.rb rf z w).val ∧ Same a b) ∧
    (askWin Sc.rt Sc.ra Sc.rb rf z w).val.length ≤ Q + 1 ∧
    (askWin Sc.rt Sc.ra Sc.rb rf z w).cost ≤ 101 * ((Q + 1) * (lam + 2 * τ)) := by
  obtain ⟨D', W, B⟩ := w
  dsimp only at hw hWm h h1 h2 ⊢; subst hw
  have hS := hC.hS
  rcases B with ⟨t, s, bs⟩ | l
  · obtain ⟨rfl, h3, h4⟩ := h
    obtain ⟨a1, a2, a3⟩ := askShort_spec (Q := Q) hC hWm h3 hrf (fun x z => Sc.rt_ok h4 x z) hl h1 h2
    simp only [askWin, val_bind, val_pure, cost_bind, cost_pure, add_zero, List.mem_singleton, List.length_singleton]
    refine ⟨fun a ha => a1 a ha.symm, fun lo hi _ hlo hhi => ?_, fun a q pb hD2 => by omega, by omega, ?_⟩
    · obtain ⟨b, hb, hb'⟩ := a2 lo hi hlo hhi; exact ⟨b, hb.symm, hb'⟩
    · refine a3.trans ?_
      calc 18 * (lam + 2 * τ) ≤ 101 * (1 * (lam + 2 * τ)) := by omega
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
  · obtain ⟨h3, h4, h5⟩ := h
    have ask := fun e (he : e ∈ l) => askLay_spec hC hD h3 hWm (q := e.1) (h5 e he).1 hrf (fun j hj x => Sc.ra_ok (h5 e he).2 j hj x)
      (fun i hi z => Sc.rb_ok (h5 e he).2 i hi z) hl h1 h2
    have hlen : l.length = Q := by have := congrArg List.length h4; simpa using this
    simp only [askWin, val_traverseL, List.length_map, hlen]
    refine ⟨fun a ha => ?_, fun lo hi e => by omega, fun a q pb _ ha hp => ?_, by omega, ?_⟩
    · obtain ⟨e, he, h6⟩ := List.mem_map.1 ha; exact (ask e he).1 a h6
    · have hq : q ∈ l.map Prod.fst := by rw [h4]; exact List.mem_finRange q
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hq
      obtain ⟨b, hb, hb'⟩ := (ask e he).2.1 a ha ⟨pb, hp⟩
      exact ⟨b, List.mem_map.2 ⟨e, he, hb⟩, hb'⟩
    · refine (cost_traverseL_le _ l (100 * (lam + 2 * τ)) fun e he => (ask e he).2.2).trans ?_
      rw [hlen]
      have p := Nat.mul_le_mul_left Q (show 1 ≤ lam + 2 * τ by omega)
      have e1 : (100 * (lam + 2 * τ) + 1) * Q = 100 * (Q * (lam + 2 * τ)) + Q * 1 := by ring
      have e2 : 101 * ((Q + 1) * (lam + 2 * τ)) = 101 * (Q * (lam + 2 * τ)) + 101 * (lam + 2 * τ) := by ring
      omega

end RangeLIS.PaperText.Cube
