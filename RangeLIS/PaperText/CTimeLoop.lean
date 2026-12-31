import RangeLIS.PaperText.CTimeExtS
import RangeLIS.PaperText.CCountCube

/-! # Time, 27: the state of the algorithm of the text, and the loop of `Event` on it

The state (`TSt`) holds the array, one search tree with the tails for each boundary, and for each block its stored copy, the search tree of `𝒦` and the number of local events since
the build. `loopT` is the loop of `Event`: move one tail, give the interval to the next block. `loopT_spec`: all stored objects are right afterwards, and one round takes
`O((Q+1) log M · λ²(λ+τ))` steps. -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText Steps

variable {c : Par} {Q τ b1 lam : ℕ} {b2 : ℕ → ℕ → ℕ}

/-- A stored copy: all trees and structures of all windows. -/
abbrev Cp (Q : ℕ) {S M Y τ b1 : ℕ} {b2 : ℕ → ℕ → ℕ} (Sc : Scores S M Y τ b1 b2) : Type := List (Array (Win Q Sc.σ1 Sc.σ2))

/-- What is stored for one block: the copy, the keys `𝒦`, the number of local events since the build. -/
structure Slot (Q : ℕ) {S M Y τ b1 : ℕ} {b2 : ℕ → ℕ → ℕ} (Sc : Scores S M Y τ b1 b2) (Dc : Dict Y τ) where
  G : Cp Q Sc
  ks : Dc.δ
  age : ℕ

instance {Y τ : ℕ} (Dc : Dict Y τ) : Inhabited Dc.δ := ⟨Dc.nil⟩
instance {S M Y : ℕ} (Sc : Scores S M Y τ b1 b2) (Dc : Dict Y τ) : Inhabited (Slot Q Sc Dc) := ⟨⟨[], Dc.nil, 0⟩⟩

/-- "stored object = value from the definitions", for one block with the point sets `H` since the build and the profile `f` that comes in. -/
structure Stored (c : Par) (χ : Fin Q → ℕ) (Sc : Scores c.S c.M c.Y τ b1 b2) (Dc : Dict c.Y τ) (lam : ℕ) (H : Hist) (f : ℕ → ℕ) (s : Slot Q Sc Dc) : Prop where
  copy : IsCopy (viewOf c.S c.M c.Y χ H (H.headD ∅) f) Sc (H.length - 1) (Hist.keys0 H) lam s.G
  ks : Dc.rep (Hist.keys H) s.ks
  age : s.age = H.length - 1

/-- **The loop of `Event`**: "at boundary `k` the interval `I_k = [a,b]` is known: move one tail; `I_{k+1}` is the answer of `External` of the next block". `m` limits the number of rounds. -/
def loopT (c : Par) (Sc : Scores c.S c.M c.Y τ b1 b2) (Dc : Dict c.Y τ) (up : Bool) :
    ℕ → ℕ → Option (ℕ × ℕ) → Array Dc.δ → Array (Slot Q Sc Dc) → Steps (Array Dc.δ × Array (Slot Q Sc Dc))
  | 0, _, _, tl, cp => do tick; return (tl, cp)
  | _+1, _, none, tl, cp => do tick; return (tl, cp)
  | m+1, k, some (a, b), tl, cp => do
    tick
    if k ≤ c.n' then
      let t' ← moveT Dc up a b tl[k]!
      if k + 1 ≤ c.n' then
        let r ← externalS Sc (Dc.rank tl[k]!) (Dc.rank t') a b up cp[k+1]!.G
        let tl' ← writeA tl k t'
        let cp' ← writeA cp (k+1) ⟨r.1, cp[k+1]!.ks, cp[k+1]!.age⟩
        loopT c Sc Dc up m (k+1) r.2 tl' cp'
      else
        let tl' ← writeA tl k t'
        return (tl', cp)
    else return (tl, cp)

variable {A A' : Arr} {χ : Fin Q → ℕ}

/-- The change of the profile at boundary `k`, read from the tails. -/
theorem Change.moves {up : Bool} {k0 k a b : ℕ} (hS : 1 ≤ c.S) (h : Change c up k0 A A') (hk : k ≤ c.n')
    (hI : ∀ z ≤ c.Y, InI (some (a, b)) z ↔ prof c.M (pts c.n c.U A') k z ≠ prof c.M (pts c.n c.U A) k z) :
    Moves c.Y (cnt (c.tails A k)) (cnt (c.tails A' k)) a b up := by
  have hI' : ∀ z ≤ c.Y, (a ≤ z ∧ z ≤ b) ↔ prof c.M (pts c.n c.U A') k z ≠ prof c.M (pts c.n c.U A) k z := fun z hz => by
    rw [← hI z hz]
    exact ⟨fun h => ⟨a, b, rfl, h.1, h.2⟩, fun ⟨a', b', e, h1, h2⟩ => by simp only [Option.some.injEq, Prod.mk.injEq] at e; omega⟩
  have t1 := (cnt_tails hS h.small k).2; have t2 := (cnt_tails hS h.small' k).2
  cases up with
  | true =>
    intro z hz
    rw [t1 z hz, t2 z hz]
    have h1 := h.inc rfl k hk z hz; have h2 := hI' z hz
    by_cases h3 : a ≤ z ∧ z ≤ b
    · have := h2.1 h3; rw [ite_eq_left h3]; omega
    · have := mt h2.2 h3; rw [ite_eq_right h3]; omega
  | false =>
    intro z hz
    change cnt (c.tails A k) z = cnt (c.tails A' k) z + _
    rw [t1 z hz, t2 z hz]
    have h1 := h.dec rfl k hk z hz; have h2 := hI' z hz
    by_cases h3 : a ≤ z ∧ z ≤ b
    · have := h2.1 h3; rw [ite_eq_left h3]; omega
    · have := mt h2.2 h3; rw [ite_eq_right h3]; omega

/-- "`Event` stops when an `I_k` is empty. This is right by `lem:profile-interval`." -/
theorem Change.stop {up : Bool} {k0 : ℕ} (hS : 2 ≤ c.S) (h : Change c up k0 A A') {cop : ℕ → Hist}
    (hcop : ∀ k, k0 < k → k ≤ c.n' → (cop k).head? = some (Cube.blk c.M (pts c.n c.U A) k) ∧ GoodHist c.S c.M c.Y χ (cop k)) {k : ℕ} (h1 : k0 ≤ k) (h2 : k ≤ c.n')
    (h3 : ∀ z ≤ c.Y, InI none z ↔ prof c.M (pts c.n c.U A') k z ≠ prof c.M (pts c.n c.U A) k z) : ∀ j, k ≤ j → j ≤ c.n' → c.tails A j = c.tails A' j := fun j h4 h5 => by
  have := (loop_spec (thm_block (Q := Q) hS rfl (Nat.mul_pos (by omega) (Nat.succ_pos _))).1 (χ := χ) (cop := cop) (by omega) h hcop (c.n' + 1) k none
    (fun j => if j < k then c.tails A' j else c.tails A j) h1 h2 (by omega) (fun j hj => ite_eq_left hj) (fun j hj _ => ite_eq_right (by omega)) (fun a b e => by simp at e) h3).1 j h5
  change (if j < k then c.tails A' j else c.tails A j) = _ at this
  rwa [ite_eq_right (by omega)] at this

theorem get_set {α : Type} [Inhabited α] (a : Array α) (i j : ℕ) (x : α) (hi : i < a.size) : (a.setIfInBounds i x)[j]! = if j = i then x else a[j]! := by
  by_cases h : j = i
  · subst h; simp [hi]
  · rw [ite_eq_right h]
    by_cases hj : j < a.size
    · simp [hj, Ne.symm h]
    · simp [hj]

/-- The price of one round of the loop. -/
def extPrice (Q M lam τ : ℕ) : ℕ := 9200 * ((Q + 1) * (Nat.log 2 M + 1) * (lam ^ 2 * (lam + 2 * τ))) + 2 * τ + 3

/-- **The loop on the stored state.** -/
theorem loopT_spec {Sc : Scores c.S c.M c.Y τ b1 b2} {Dc : Dict c.Y τ} {up : Bool} {k0 : ℕ} (hS : 2 ≤ c.S) (h : Change c up k0 A A') {cop : ℕ → Hist}
    (hcop : ∀ k, k0 < k → k ≤ c.n' → (cop k).head? = some (blk c.M (pts c.n c.U A) k) ∧ GoodHist c.S c.M c.Y χ (cop k)) (hl : 1 ≤ lam) (hlam : c.Y + 1 ≤ 2 ^ lam) :
    ∀ m k I (tl : Array Dc.δ) (cp : Array (Slot Q Sc Dc)), k0 ≤ k → k ≤ c.n' → c.n' < k + m → tl.size = c.n' + 1 → cp.size = c.n' + 1 →
      (∀ j < k, Dc.rep (c.tails A' j) tl[j]!) → (∀ j, k ≤ j → j ≤ c.n' → Dc.rep (c.tails A j) tl[j]!) →
      (∀ j, k0 < j → j ≤ k → Stored c χ Sc Dc lam (cop j) (cnt (c.tails A' (j-1))) cp[j]!) →
      (∀ j, k < j → j ≤ c.n' → Stored c χ Sc Dc lam (cop j) (cnt (c.tails A (j-1))) cp[j]!) →
      (∀ a b, I = some (a, b) → a ≤ b ∧ b ≤ c.Y) →
      (∀ z ≤ c.Y, InI I z ↔ prof c.M (pts c.n c.U A') k z ≠ prof c.M (pts c.n c.U A) k z) →
      (loopT c Sc Dc up m k I tl cp).val.1.size = c.n' + 1 ∧ (loopT c Sc Dc up m k I tl cp).val.2.size = c.n' + 1 ∧
      (∀ j ≤ c.n', Dc.rep (c.tails A' j) (loopT c Sc Dc up m k I tl cp).val.1[j]!) ∧
      (∀ j, k0 < j → j ≤ c.n' → Stored c χ Sc Dc lam (cop j) (cnt (c.tails A' (j-1))) (loopT c Sc Dc up m k I tl cp).val.2[j]!) ∧
      (∀ j ≤ k0, (loopT c Sc Dc up m k I tl cp).val.2[j]! = cp[j]!) ∧
      (loopT c Sc Dc up m k I tl cp).cost ≤ (c.n' + 1 - k) * extPrice Q c.M lam τ + 1 := by
  have hS1 : 1 ≤ c.S := by omega
  have hSM : c.S ≤ c.M := by unfold Par.M; rw [pow_two]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hY : 1 ≤ c.Y := Nat.mul_pos (by omega) (Nat.succ_pos _)
  intro m; induction m with
  | zero => intro k I tl cp _ h2 h3; omega
  | succ m ih =>
    intro k I tl cp h1 h2 h3 s1 s2 h4 h5 h6 h6' h7 h8
    rcases I with _ | ⟨a, b⟩
    · have e := h.stop hS hcop h1 h2 h8
      simp only [loopT, val_bind, cost_bind, val_pure, cost_pure, cost_tick, add_zero]
      refine ⟨s1, s2, fun j hj => ?_, fun j h9 h10 => ?_, fun _ _ => trivial, Nat.le_add_left _ _⟩
      · rcases lt_or_ge j k with h9 | h9
        · exact h4 j h9
        · rw [← e j h9 hj]; exact h5 j h9 hj
      · rcases le_or_gt j k with h11 | h11
        · exact h6 j h9 h11
        · rw [← e (j-1) (by omega) (by omega)]; exact h6' j h11 h10
    · obtain ⟨h9, h10⟩ := h7 a b rfl
      have hm := h.move hS1 h2 h9 h10 h8
      have hmv := h.moves hS1 h2 h8
      obtain ⟨u1, u2⟩ := moveT_spec Dc up (h9.trans h10) h10 (h5 k le_rfl h2)
      rw [hm.1] at u1
      have X1 : 1 * extPrice Q c.M lam τ ≤ (c.n' + 1 - k) * extPrice Q c.M lam τ := Nat.mul_le_mul_right _ (by omega)
      have X2 : 2 * τ + 3 ≤ extPrice Q c.M lam τ := by unfold extPrice; omega
      rw [loopT]
      simp only [val_bind, cost_bind, cost_tick, ite_eq_left h2, val_writeA, cost_writeA]
      generalize moveT Dc up a b tl[k]! = t' at *
      have h4' : ∀ j < k + 1, Dc.rep (c.tails A' j) (tl.setIfInBounds k t'.val)[j]! := fun j hj => by
        rw [get_set _ _ _ _ (by omega)]
        split_ifs with e
        · rw [e]; exact u1
        · exact h4 j (by omega)
      have h5' : ∀ j, k + 1 ≤ j → j ≤ c.n' → Dc.rep (c.tails A j) (tl.setIfInBounds k t'.val)[j]! := fun j hj hj' => by
        rw [get_set _ _ _ _ (by omega), ite_eq_right (by omega)]; exact h5 j (by omega) hj'
      have s1' : (tl.setIfInBounds k t'.val).size = c.n' + 1 := by rw [Array.size_setIfInBounds, s1]
      by_cases hk : k + 1 ≤ c.n'
      · obtain ⟨g1, g2⟩ := hcop (k+1) (by omega) hk
        obtain ⟨r, hr⟩ : ∃ r, cop (k+1) = blk c.M (pts c.n c.U A) (k+1) :: r := by
          rcases hq : cop (k+1) with _ | ⟨x, r⟩
          · rw [hq] at g1; simp at g1
          · rw [hq] at g1; exact ⟨r, by rw [Option.some.inj g1]⟩
        have hP : (cop (k+1)).headD ∅ ∈ cop (k+1) := by rw [hr]; simp
        have st := h6' (k+1) (by omega) hk
        rw [Nat.add_sub_cancel] at st
        obtain ⟨p1, p2⟩ := cnt_tails hS1 h.small k; obtain ⟨p1', p2'⟩ := cnt_tails hS1 h.small' k
        obtain ⟨x1, x2, x3, x4⟩ := externalS_spec (C := viewOf c.S c.M c.Y χ (cop (k+1)) ((cop (k+1)).headD ∅) (cnt (c.tails A k))) (f := cnt (c.tails A k)) (g := cnt (c.tails A' k))
          (rfo := Dc.rank tl[k]!) (rfn := Dc.rank t'.val) (Sc := Sc) (g2.view hS1 hSM hY hP p1) (g2.cov _ hP) p1 p1' hmv st.copy
          (fun z hz => Dc.rank_ok (h5 k le_rfl h2) z hz) (fun z hz => Dc.rank_ok u1 z hz) hl hlam
        change (externalS Sc (Dc.rank tl[k]!) (Dc.rank t'.val) a b up cp[k+1]!.G).cost ≤ 9200 * ((Q + 1) * (Nat.log 2 c.M + 1) * (lam ^ 2 * (lam + 2 * τ))) at x4
        change ∀ z ≤ c.Y, InI (externalS Sc (Dc.rank tl[k]!) (Dc.rank t'.val) a b up cp[k+1]!.G).val.2 z ↔ fo c.M ((cop (k+1)).headD ∅) (cnt (c.tails A' k)) z ≠
          fo c.M ((cop (k+1)).headD ∅) (cnt (c.tails A k)) z at x3
        change IsCopy (viewOf c.S c.M c.Y χ (cop (k+1)) ((cop (k+1)).headD ∅) (cnt (c.tails A' k))) Sc ((cop (k+1)).length - 1) (Hist.keys0 (cop (k+1))) lam
          (externalS Sc (Dc.rank tl[k]!) (Dc.rank t'.val) a b up cp[k+1]!.G).val.1 at x1
        change ∀ a' b', (externalS Sc (Dc.rank tl[k]!) (Dc.rank t'.val) a b up cp[k+1]!.G).val.2 = some (a', b') → a' ≤ b' ∧ b' ≤ c.Y at x2
        simp only [ite_eq_left hk, val_bind, cost_bind, val_writeA, cost_writeA]
        generalize externalS Sc (Dc.rank tl[k]!) (Dc.rank t'.val) a b up cp[k+1]!.G = E at *
        obtain ⟨y1, y2, y3, y4, y5, y6⟩ := ih (k+1) E.val.2 (tl.setIfInBounds k t'.val) (cp.setIfInBounds (k+1) ⟨E.val.1, cp[k+1]!.ks, cp[k+1]!.age⟩) (by omega) hk (by omega) s1'
          (by rw [Array.size_setIfInBounds, s2]) h4' h5'
          (fun j j1 j2 => by
            rw [get_set _ _ _ _ (by omega)]
            split_ifs with e
            · subst e; rw [Nat.add_sub_cancel]; exact ⟨x1, st.ks, st.age⟩
            · exact h6 j j1 (by omega))
          (fun j j1 j2 => by rw [get_set _ _ _ _ (by omega), ite_eq_right (by omega)]; exact h6' j (by omega) j2) x2 (fun z hz => by
            rw [x3 z hz]
            have f1 := fo_tails hS1 h.small (k := k+1) (by omega) hz
            have f2 := fo_tails hS1 h.small' (k := k+1) (by omega) hz
            rw [h.blk _ (by omega) (by omega)] at f2
            rw [Nat.add_sub_cancel] at f1 f2
            rw [show (cop (k+1)).headD ∅ = blk c.M (pts c.n c.U A) (k+1) by rw [hr]; rfl, f1, f2]; exact_mod_cast Iff.rfl)
        refine ⟨y1, y2, y3, y4, fun j hj => ?_, ?_⟩
        · rw [y5 j hj, get_set _ _ _ _ (by omega), ite_eq_right (by omega)]
        · have e : (c.n' + 1 - k) * extPrice Q c.M lam τ = (c.n' + 1 - (k+1)) * extPrice Q c.M lam τ + extPrice Q c.M lam τ := by
            rw [show c.n' + 1 - k = (c.n' + 1 - (k+1)) + 1 by omega]; ring
          rw [e]
          have : extPrice Q c.M lam τ = 9200 * ((Q + 1) * (Nat.log 2 c.M + 1) * (lam ^ 2 * (lam + 2 * τ))) + 2 * τ + 3 := rfl
          omega
      · simp only [ite_eq_right hk, val_bind, cost_bind, val_writeA, cost_writeA, val_pure, cost_pure]
        refine ⟨s1', s2, fun j hj => h4' j (by omega), fun j j1 j2 => h6 j j1 (by omega), fun _ _ => trivial, by omega⟩

end RangeLIS.PaperText.Cube
