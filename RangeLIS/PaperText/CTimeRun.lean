import RangeLIS.PaperText.CTimeEventS

/-! # Time, 30: the run of the algorithm of the text as one counted program

`assignT` is an assignment (one or two events, then the report), `textRun` the run against an adversary. `textRun_spec`: if all point sets of the true history are covered, then
after every `i ≤ t` assignments all stored objects are right, the reports are those of the true history, and the steps are bounded; the builds are paid by the ages of the copies. -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText Steps

variable {c : Par} {Q τ b1 lam β B : ℕ} {b2 : ℕ → ℕ → ℕ} {χ : Fin Q → ℕ} {Sc : Scores c.S c.M c.Y τ b1 b2} {Dc : Dict c.Y τ}

/-- **An assignment `A[h] := y`** and its report: "the old point disappears, and then the new one appears. An assignment to an empty position is one event." "We report the number of
tails at boundary `n'`." -/
def assignT (Bd : Builder c Q Sc Dc lam β) (χ : Fin Q → ℕ) (N : ℕ) (a : ℕ × ℤ) (T : TSt c Q Sc Dc) : Steps (TSt c Q Sc Dc × ℕ) := do
  tick
  let T1 ← (if (T.A[a.1]!).isSome then eventT Sc Dc Bd χ N a.1 none false T else pure T)
  let T2 ← eventT Sc Dc Bd χ N a.1 (some a.2) true T1
  let l ← Dc.size T2.tl[c.n']!
  return (T2, l)

/-- **The run of the algorithm of the text**: `i` assignments from the state `T0`. The adversary reads the reports; its work, and the list of the reports, is not counted. -/
def textRun (Bd : Builder c Q Sc Dc lam β) (χ : Fin Q → ℕ) (N : ℕ) (T0 : TSt c Q Sc Dc) (adv : List ℕ → ℕ × ℤ) : ℕ → Steps (TSt c Q Sc Dc × List ℕ)
  | 0 => pure (T0, [])
  | i+1 => do
    let r ← textRun Bd χ N T0 adv i
    let s ← assignT Bd χ N (adv r.2) r.1
    return (s.1, r.2 ++ [s.2])

/-- The number of builds of an event: `1` after `⌊S/2⌋` local events since the last build, and `0` otherwise. -/
def isBuild (c : Par) (s : Skel) (h : ℕ) (v : Option ℤ) : ℕ := if (c.newSet s h v :: s.cop (c.blockOf h)).length - 1 = c.S / 2 then 1 else 0

theorem event_ages' {s : Skel} {h : ℕ} {v : Option ℤ} (hk : c.blockOf h ∈ Icc 1 c.n') (hne : s.cop (c.blockOf h) ≠ []) :
    ages c (c.skEvent s h v) + isBuild c s h v * (c.S / 2) = ages c s + 1 := by
  obtain ⟨b, h1, h2⟩ := event_ages (v := v) hk hne
  have : b = isBuild c s h v := by
    unfold Par.skEvent at h1; dsimp only at h1; unfold isBuild
    split_ifs at h1 ⊢ <;> simp only [List.length_cons] at h1 <;> omega
  rw [← this]; exact h2

/-- The price of an event without its build. -/
def evPrice (c : Par) (Q lam τ B : ℕ) : ℕ := locPrice Q c.S c.M lam τ B + (c.n' * extPrice Q c.M lam τ + 1)

/-- **One assignment on the stored state.** `e` is the number of its events, `b` the number of its builds. -/
theorem assignT_spec (Bd : Builder c Q Sc Dc lam β) (hS : 2 ≤ c.S) (hl : 1 ≤ lam) (hlam : c.Y + 1 ≤ 2 ^ lam) (hB1 : b1 ≤ B)
    (hB : ∀ D r, IsScale c.S c.M D → 2 * c.S ≤ D → r * D ≤ c.M → b2 D r ≤ B) {s : Skel} (hs : SkInv c s) {a : ℕ × ℤ} (h1 : 1 ≤ a.1) (h2 : a.1 ≤ c.n) (h3 : |a.2| ≤ c.U)
    (hcov : ∀ p ∈ (c.skAssign s a).pairs, Covered c.S c.M c.Y p.1 χ p.2) {T : TSt c Q Sc Dc} (hT : RepT c χ Sc Dc lam s T) :
    RepT c χ Sc Dc lam (c.skAssign s a) (assignT Bd χ (4 * c.S * Q + c.S + 2) a T).val.1 ∧
    (assignT Bd χ (4 * c.S * Q + c.S + 2) a T).val.2 = lisArr c.n (c.skAssign s a).A ∧
    ∃ e b, e ≤ 2 ∧ ages c (c.skAssign s a) + b * (c.S / 2) = ages c s + e ∧
      (assignT Bd χ (4 * c.S * Q + c.S + 2) a T).cost ≤ e * evPrice c Q lam τ B + b * (β + 1) + (τ + 1) := by
  have hS1 : 1 ≤ c.S := by omega
  obtain ⟨l1, l2⟩ := legal_one (s := s) h1 h2 h3
  obtain ⟨k1, k2, -, -⟩ := Par.blockOf_spec c hS1 h1 h2
  have ne : ∀ {s : Skel}, SkInv c s → s.cop (c.blockOf a.1) ≠ [] := fun hs e => by
    have := (hs.cop _ k1 k2).1; rw [e] at this; simp at this
  have eA : T.A[a.1]! = s.A a.1 := hT.cells.2 _ h1 h2
  have rep : ∀ {s' : Skel} {T' : TSt c Q Sc Dc}, SkInv c s' → RepT c χ Sc Dc lam s' T' → (Dc.size T'.tl[c.n']!).val = lisArr c.n s'.A ∧ (Dc.size T'.tl[c.n']!).cost ≤ τ := fun hs' hT' => by
    obtain ⟨r1, r2⟩ := Dc.size_ok (hT'.tl c.n' le_rfl); exact ⟨r1.trans (report hS1 hs'.small), r2⟩
  have bc : ∀ (s : Skel) v, (if (c.newSet s a.1 v :: s.cop (c.blockOf a.1)).length - 1 = c.S / 2 then β + 1 else 0) = isBuild c s a.1 v * (β + 1) := fun s v => by
    unfold isBuild; split_ifs <;> simp
  unfold assignT; unfold Par.skAssign at hcov ⊢
  simp only [val_bind, cost_bind, cost_tick, val_pure, cost_pure, add_zero, eA]
  by_cases h : (s.A a.1).isSome
  · rw [ite_eq_left h] at hcov ⊢; rw [ite_eq_left h]
    obtain ⟨i1, i2, i3, i4, -⟩ := skEvent_inv hS hs (l1 h).1
    have L2 : Legal c.n c.U (c.skEvent s a.1 none).A a.1 (some a.2) true := by rw [i4]; exact (l1 h).2
    obtain ⟨j1, j2, -⟩ := skEvent_inv hS i1 L2
    obtain ⟨u1, u2⟩ := eventT_spec (B := B) Bd hS hl hlam hB1 hB hs (l1 h).1 (fun p hp => hcov p (j2 hp)) hT
    obtain ⟨w1, w2⟩ := eventT_spec (B := B) Bd hS hl hlam hB1 hB i1 L2 hcov u1
    obtain ⟨r1, r2⟩ := rep j1 w1
    have g1 := event_ages' (v := none) (mem_Icc.2 ⟨k1, k2⟩) (ne hs)
    have g2 := event_ages' (v := some a.2) (mem_Icc.2 ⟨k1, k2⟩) (ne i1)
    rw [bc] at u2 w2
    refine ⟨w1, r1, 2, isBuild c s a.1 none + isBuild c (c.skEvent s a.1 none) a.1 (some a.2), le_rfl, by rw [add_mul]; omega, ?_⟩
    rw [add_mul]; unfold evPrice; omega
  · rw [ite_eq_right h] at hcov ⊢; rw [ite_eq_right h]
    obtain ⟨j1, -⟩ := skEvent_inv hS hs (l2 h)
    obtain ⟨w1, w2⟩ := eventT_spec (B := B) Bd hS hl hlam hB1 hB hs (l2 h) hcov hT
    obtain ⟨r1, r2⟩ := rep j1 w1
    have g2 := event_ages' (v := some a.2) (mem_Icc.2 ⟨k1, k2⟩) (ne hs)
    rw [bc] at w2
    refine ⟨w1, r1, 1, isBuild c s a.1 (some a.2), by omega, g2, ?_⟩
    simp only [val_pure, cost_pure]
    unfold evPrice; omega

/-- **The run**: state, reports, steps. `e ≤ 2i` is the number of events, `b` the number of builds, and `b ⌊S/2⌋ ≤ e`. -/
theorem textRun_spec (Bd : Builder c Q Sc Dc lam β) (hS : 2 ≤ c.S) (hl : 1 ≤ lam) (hlam : c.Y + 1 ≤ 2 ^ lam) (hB1 : b1 ≤ B)
    (hB : ∀ D r, IsScale c.S c.M D → 2 * c.S ≤ D → r * D ≤ c.M → b2 D r ≤ B) {A : Arr} (hA : Small c.n c.U A) {adv : List ℕ → ℕ × ℤ} (hadv : IsAdv c.n c.U adv) {t : ℕ}
    (hχ : c.AllCov A adv t χ) {T0 : TSt c Q Sc Dc} (hT : RepT c χ Sc Dc lam (c.skInit A) T0) : ∀ i ≤ t,
    let r := textRun Bd χ (4 * c.S * Q + c.S + 2) T0 adv i
    RepT c χ Sc Dc lam (c.true A adv i).1 r.val.1 ∧ r.val.2 = (c.true A adv i).2 ∧
    ∃ e b, e ≤ 2 * i ∧ b * (c.S / 2) ≤ e ∧ r.cost ≤ e * evPrice c Q lam τ B + b * (β + 1) + i * (τ + 1) := by
  have main : ∀ i ≤ t, RepT c χ Sc Dc lam (c.true A adv i).1 (textRun Bd χ (4 * c.S * Q + c.S + 2) T0 adv i).val.1 ∧
      (textRun Bd χ (4 * c.S * Q + c.S + 2) T0 adv i).val.2 = (c.true A adv i).2 ∧
      ∃ e b, e ≤ 2 * i ∧ ages c (c.true A adv i).1 + b * (c.S / 2) = e ∧
        (textRun Bd χ (4 * c.S * Q + c.S + 2) T0 adv i).cost ≤ e * evPrice c Q lam τ B + b * (β + 1) + i * (τ + 1) := by
    intro i; induction i with
    | zero => intro _; exact ⟨hT, rfl, 0, 0, le_rfl, by simp [ages, Par.true, Par.skInit], Nat.zero_le _⟩
    | succ i ih =>
      intro hi
      obtain ⟨h1, h2, e, b, h3, h4, h5⟩ := ih (by omega)
      obtain ⟨s1, -, -⟩ := true_inv hS hA hadv i
      obtain ⟨-, -, s3⟩ := true_inv hS hA hadv t
      obtain ⟨a1, a2, a3⟩ := hadv (c.true A adv i).2
      have hc : ∀ p ∈ (c.skAssign (c.true A adv i).1 (adv (c.true A adv i).2)).pairs, Covered c.S c.M c.Y p.1 χ p.2 := fun p hp => hχ p (s3 (i+1) hi hp)
      obtain ⟨u1, u2, e', b', u3, u4, u5⟩ := assignT_spec (B := B) Bd hS hl hlam hB1 hB s1 a1 a2 a3 hc h1
      rw [textRun]
      simp only [val_bind, cost_bind, val_pure, cost_pure, add_zero, h2]
      refine ⟨u1, by rw [u2]; rfl, e + e', b + b', by omega, ?_, ?_⟩
      · change ages c (c.skAssign (c.true A adv i).1 (adv (c.true A adv i).2)) + _ = _
        rw [add_mul]; omega
      · rw [add_mul, add_mul, add_mul i 1]; omega
  intro i hi r
  obtain ⟨h1, h2, e, b, h3, h4, h5⟩ := main i hi
  exact ⟨h1, h2, e, b, h3, by omega, h5⟩

end RangeLIS.PaperText.Cube
