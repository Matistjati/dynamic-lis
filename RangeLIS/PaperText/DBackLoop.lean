import RangeLIS.PaperText.DBackJob
import RangeLIS.PaperText.DBackProg

/-! # "Every single assignment: copies in the background", 9: external events and the loop

`outerW_spec`: "an external event adds `1` to `R` and pays for one round, so `R` is not larger than before: external events never delay the job." `loopW_spec`: the loop of `Event`
with the jobs, as `loopT_spec`; one round takes at most `3g+7` steps. -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText Steps Background

variable {c : Par} {Q τ b1 lam β B g : ℕ} {b2 : ℕ → ℕ → ℕ} {χ : Fin Q → ℕ} {Sc : Scores c.S c.M c.Y τ b1 b2} {Dc : Dict c.Y τ}

/-- **What holds for a job between two events**: the counter is the number of local events since the order, and "at the order `R = M+1`; external events do not increase `R`, and each of the local
events reduces it by `X` or to `0`". -/
structure JobInv (c : Par) (χ : Fin Q → ℕ) (Sc : Scores c.S c.M c.Y τ b1 b2) (Dc : Dict c.Y τ) (lam g : ℕ) (H : Hist) (f : ℕ → ℕ) (j : JobW Q Sc Dc) : Prop where
  cnt : j.cnt = H.length - 1
  ok : ∃ R, JobOk c χ Sc Dc lam g H f R j ∧ (R = 0 ∨ R + j.cnt * XX c.S c.M ≤ c.M + 1)

/-- **At every push there is room in the log.** Both places with a push (`outerW`, `innerW`) come right after a state with `JobInv` (`outerW_spec`, `innerW_spec`), and `runW_spec` gives `JobInv` for all
jobs after every assignment, on the event of the true history. So no entry is ever overwritten in an array of `M+2` cells. -/
theorem JobInv.room (hS : 1 ≤ c.S) {H : Hist} {f : ℕ → ℕ} {j : JobW Q Sc Dc} (h : JobInv c χ Sc Dc lam g H f j) : j.log.len + 1 ≤ j.log.a.size := by
  obtain ⟨-, R, h1, h2⟩ := h
  exact job_room hS h1 (by rcases h2 with h | h <;> omega)

/-- **An external event at one block**: the present copy, the log, one round. -/
theorem outerW_spec (hS : 2 ≤ c.S) (hl : 1 ≤ lam) (hlam : c.Y + 1 ≤ 2 ^ lam) (hB1 : b1 ≤ B) (hB : ∀ D r, IsScale c.S c.M D → 2 * c.S ≤ D → r * D ≤ c.M → b2 D r ≤ B)
    (hg : IsBudget c Q lam τ B β g) {t t' : Dc.δ} {a b : ℕ} {up : Bool} {P : Finset (ℕ × ℕ)} {r r' : Hist} {f f' : ℕ → ℕ} (g1 : GoodHist c.S c.M c.Y χ (P :: r))
    (g2 : GoodHist c.S c.M c.Y χ (P :: r')) (hi : ItemOk c Dc P P f f' (.ext t t' a b up)) {s : Slot Q Sc Dc} (hs : Stored c χ Sc Dc lam (P :: r) f s) {j : JobW Q Sc Dc}
    (hj : JobInv c χ Sc Dc lam g (P :: r') f j) :
    let E := outerW (4 * c.S * Q + c.S + 2) g (.ext t t' a b up) s j
    Stored c χ Sc Dc lam (P :: r) f' E.val.1 ∧ (∀ a b, E.val.2.1 = some (a, b) → a ≤ b ∧ b ≤ c.Y) ∧ (∀ z ≤ c.Y, InI E.val.2.1 z ↔ fo c.M P f' z ≠ fo c.M P f z) ∧
    JobInv c χ Sc Dc lam g (P :: r') f' E.val.2.2 ∧ E.cost ≤ 2 * g + 3 := by
  obtain ⟨w1, w2, w3, w4⟩ := apply_spec (B := B) (β := β) (g := g) (it := .ext t t' a b up) (P' := P) hS hl hlam hB1 hB hg g1 g1 hi hs
  obtain ⟨e, R, u1, u2⟩ := hj
  have hR : R ≤ c.M + 1 := by rcases u2 with h | h <;> omega
  obtain ⟨v1, v2⟩ := job_push (it := .ext t t' a b up) (P' := P) (by omega) u1 hR g2 g2 hi j.cnt
  obtain ⟨x1, x2, x3⟩ := round_ok (B := B) (β := β) hS hl hlam hB1 hB hg v1
  change JobOk c χ Sc Dc lam g (P :: r') f' (R + 1 - 1) _ at x1
  rw [Nat.add_sub_cancel] at x1
  change _ ≤ g * 1 at w4
  intro E
  simp only [E, outerW, val_bind, cost_bind, val_pure, cost_pure, add_zero, v2]
  exact ⟨w1, w2, w3, ⟨x2.trans e, R, x1, by rw [x2]; exact u2⟩, by omega⟩

variable {A A' : Arr}

/-- **The loop on the stored state, with the jobs.** -/
theorem loopW_spec {up : Bool} {k0 : ℕ} (hS : 2 ≤ c.S) (h : Change c up k0 A A') {cop job : ℕ → Hist}
    (hcop : ∀ k, k0 < k → k ≤ c.n' → (cop k).head? = some (blk c.M (pts c.n c.U A) k) ∧ GoodHist c.S c.M c.Y χ (cop k))
    (hjob : ∀ k, k0 < k → k ≤ c.n' → (job k).head? = some (blk c.M (pts c.n c.U A) k) ∧ GoodHist c.S c.M c.Y χ (job k)) (hl : 1 ≤ lam) (hlam : c.Y + 1 ≤ 2 ^ lam) (hB1 : b1 ≤ B)
    (hB : ∀ D r, IsScale c.S c.M D → 2 * c.S ≤ D → r * D ≤ c.M → b2 D r ≤ B) (hg : IsBudget c Q lam τ B β g) :
    ∀ m k I (tl : Array Dc.δ) (cp : Array (Slot Q Sc Dc)) (jb : Array (JobW Q Sc Dc)), k0 ≤ k → k ≤ c.n' → c.n' < k + m → tl.size = c.n' + 1 → cp.size = c.n' + 1 → jb.size = c.n' + 1 →
      (∀ j < k, Dc.rep (c.tails A' j) tl[j]!) → (∀ j, k ≤ j → j ≤ c.n' → Dc.rep (c.tails A j) tl[j]!) →
      (∀ j, k0 < j → j ≤ k → Stored c χ Sc Dc lam (cop j) (cnt (c.tails A' (j-1))) cp[j]! ∧ JobInv c χ Sc Dc lam g (job j) (cnt (c.tails A' (j-1))) jb[j]!) →
      (∀ j, k < j → j ≤ c.n' → Stored c χ Sc Dc lam (cop j) (cnt (c.tails A (j-1))) cp[j]! ∧ JobInv c χ Sc Dc lam g (job j) (cnt (c.tails A (j-1))) jb[j]!) →
      (∀ a b, I = some (a, b) → a ≤ b ∧ b ≤ c.Y) →
      (∀ z ≤ c.Y, InI I z ↔ prof c.M (pts c.n c.U A') k z ≠ prof c.M (pts c.n c.U A) k z) →
      let r := loopW c Sc Dc (4 * c.S * Q + c.S + 2) g up m k I tl cp jb
      r.val.1.size = c.n' + 1 ∧ r.val.2.1.size = c.n' + 1 ∧ r.val.2.2.size = c.n' + 1 ∧ (∀ j ≤ c.n', Dc.rep (c.tails A' j) r.val.1[j]!) ∧
      (∀ j, k0 < j → j ≤ c.n' → Stored c χ Sc Dc lam (cop j) (cnt (c.tails A' (j-1))) r.val.2.1[j]! ∧ JobInv c χ Sc Dc lam g (job j) (cnt (c.tails A' (j-1))) r.val.2.2[j]!) ∧
      (∀ j ≤ k0, r.val.2.1[j]! = cp[j]! ∧ r.val.2.2[j]! = jb[j]!) ∧ r.cost ≤ (c.n' + 1 - k) * (3 * g + 7) + 1 := by
  have hS1 : 1 ≤ c.S := by omega
  have τg : 2 * τ + 3 ≤ g := by have := hg.ext; unfold extPrice at this; omega
  intro m; induction m with
  | zero => intro k I tl cp jb _ h2 h3; omega
  | succ m ih =>
    intro k I tl cp jb h1 h2 h3 s1 s2 s3 h4 h5 h6 h6' h7 h8
    rcases I with _ | ⟨a, b⟩
    · have e := h.stop hS hcop h1 h2 h8
      simp only [loopW, val_bind, cost_bind, val_pure, cost_pure, cost_tick, add_zero]
      refine ⟨s1, s2, s3, fun j hj => ?_, fun j h9 h10 => ?_, fun _ _ => ⟨trivial, trivial⟩, Nat.le_add_left _ _⟩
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
      have X1 : 1 * (3 * g + 7) ≤ (c.n' + 1 - k) * (3 * g + 7) := Nat.mul_le_mul_right _ (by omega)
      rw [loopW]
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
      · have cons : ∀ {H : Hist}, H.head? = some (blk c.M (pts c.n c.U A) (k+1)) → ∃ r, H = blk c.M (pts c.n c.U A) (k+1) :: r := fun {H} g1 => by
          rcases hq : H with _ | ⟨x, r⟩
          · rw [hq] at g1; simp at g1
          · rw [hq] at g1; exact ⟨r, by rw [Option.some.inj g1]⟩
        obtain ⟨g1, g2⟩ := hcop (k+1) (by omega) hk; obtain ⟨g3, g4⟩ := hjob (k+1) (by omega) hk
        obtain ⟨r, hr⟩ := cons g1; obtain ⟨r', hr'⟩ := cons g3
        obtain ⟨st, jo⟩ := h6' (k+1) (by omega) hk
        rw [Nat.add_sub_cancel] at st jo
        rw [hr] at st g2; rw [hr'] at jo g4
        obtain ⟨p1, -⟩ := cnt_tails hS1 h.small k; obtain ⟨p1', -⟩ := cnt_tails hS1 h.small' k
        have hi : ItemOk c Dc (blk c.M (pts c.n c.U A) (k+1)) (blk c.M (pts c.n c.U A) (k+1)) (cnt (c.tails A k)) (cnt (c.tails A' k)) (.ext tl[k]! t'.val a b up) :=
          ⟨rfl, _, _, rfl, rfl, h5 k le_rfl h2, u1, p1, p1', hmv⟩
        obtain ⟨x1, x2, x3, x4, x5⟩ := outerW_spec (B := B) (β := β) hS hl hlam hB1 hB hg g2 g4 hi st jo
        simp only [ite_eq_left hk, val_bind, cost_bind, val_writeA, cost_writeA]
        generalize outerW (4 * c.S * Q + c.S + 2) g (.ext tl[k]! t'.val a b up) cp[k+1]! jb[k+1]! = E at *
        obtain ⟨y1, y2, y3, y4, y5, y6, y7⟩ := ih (k+1) E.val.2.1 (tl.setIfInBounds k t'.val) (cp.setIfInBounds (k+1) E.val.1) (jb.setIfInBounds (k+1) E.val.2.2) (by omega) hk (by omega) s1'
          (by rw [Array.size_setIfInBounds, s2]) (by rw [Array.size_setIfInBounds, s3]) h4' h5'
          (fun j j1 j2 => by
            rw [get_set _ _ _ _ (by omega), get_set _ _ _ _ (by omega)]
            by_cases e : j = k + 1
            · subst e; rw [ite_eq_left rfl, ite_eq_left rfl, Nat.add_sub_cancel, hr, hr']; exact ⟨x1, x4⟩
            · rw [ite_eq_right e, ite_eq_right e]; exact h6 j j1 (by omega))
          (fun j j1 j2 => by rw [get_set _ _ _ _ (by omega), get_set _ _ _ _ (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; exact h6' j (by omega) j2) x2 (fun z hz => by
            rw [x3 z hz]
            have f1 := fo_tails hS1 h.small (k := k+1) (by omega) hz
            have f2 := fo_tails hS1 h.small' (k := k+1) (by omega) hz
            rw [h.blk _ (by omega) (by omega)] at f2
            rw [Nat.add_sub_cancel] at f1 f2
            rw [f1, f2]; exact_mod_cast Iff.rfl)
        refine ⟨y1, y2, y3, y4, y5, fun j hj => ?_, ?_⟩
        · rw [(y6 j hj).1, (y6 j hj).2, get_set _ _ _ _ (by omega), get_set _ _ _ _ (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; exact ⟨rfl, rfl⟩
        · have e : (c.n' + 1 - k) * (3 * g + 7) = (c.n' + 1 - (k+1)) * (3 * g + 7) + (3 * g + 7) := by
            rw [show c.n' + 1 - k = (c.n' + 1 - (k+1)) + 1 by omega]; ring
          rw [e]; omega
      · simp only [ite_eq_right hk, val_bind, cost_bind, val_writeA, cost_writeA, val_pure, cost_pure]
        refine ⟨s1', s2, s3, fun j hj => h4' j (by omega), fun j j1 j2 => h6 j j1 (by omega), fun _ _ => ⟨trivial, trivial⟩, by omega⟩

end RangeLIS.PaperText.Cube
