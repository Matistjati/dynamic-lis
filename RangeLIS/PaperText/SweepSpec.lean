import RangeLIS.PaperText.SweepTrim
import RangeLIS.PaperText.XGapLine

/-!
# Every single insertion and deletion: what is proved for range queries

**Paper 1, cor:single for cor:indel (a)**: "In cor:indel the bounds for insertions and deletions also hold for *every single* one of them."

`sweepV V n` is `XGap.gapV V n` with the array of the sweeps (`SweepLay.lean`) in place of the array with gaps.  `CorSingle` is `XGap.CorIndel` with this program, and with the bound for a single assignment for **every** operation.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Sweep
open Steps Gap
open RangeLIS.PivotAlg (lg)
open RangeLIS.PaperText.XGap

/-- An array of cells (not `PaperText.Arr`, which is a function). -/
abbrev Arr := XGap.Arr

section programs
variable {τ : Type}

/-- **Lists of at most `n` places**, from a structure for `sizeW n` cells. -/
def sweepV (V : Dyn τ Arr (ℕ × Option ℤ)) (n : ℕ) : Dyn τ Arr Edit where
  State := SwSt × V.State
  start ω xs := do
    tick
    let G ← startW n xs
    let a ← arrW G
    let σ ← V.start ω a
    return (G, σ)
  edit S e := do
    tick
    let A ← editT S.1 e
    let σ ← movesV V S.2 A.2
    return (A.1, σ)
  ask S l r := do
    tick
    let R ← rangeW S.1 l r
    match R with
    | none => return 0
    | some uv => V.ask S.2 uv.1 uv.2

end programs

/-- The layout after the requests. -/
def layS : SwSt → List (Op Edit) → SwSt
  | G, [] => G
  | G, .edit e :: qs => layS (editT G e).val.1 qs
  | G, .ask _ _ :: qs => layS G qs

/-- The requests to the array for the requests to the list. -/
def downS : SwSt → List (Op Edit) → List (Op (ℕ × Option ℤ))
  | _, [] => []
  | G, .edit e :: qs => sends (editT G e).val.2 ++ downS (editT G e).val.1 qs
  | G, .ask l r :: qs => (match (rangeW G l r).val with
    | none => []
    | some uv => [.ask uv.1 uv.2]) ++ downS G qs

/-- The memory of `sweepV V n`, as in `XGap.memG`: that of the array structure, also after every single assignment of the next update `e`, the tree (`words`) with its six numbers, and what the layout does for `e` (its steps). -/
def memS {τ : Type} (mem : Mem τ Arr (ℕ × Option ℤ)) (n : ℕ) : Mem τ Arr Edit := fun ω xs qs M =>
  let G₀ := (startW n xs).val
  let G := layS G₀ qs
  ∀ e : Edit, ∀ ms, ms <+: (editT G e).val.2 → ∃ M₀, mem ω (arrW G₀).val (downS G₀ qs ++ sends ms) M₀ ∧ M₀ + (words G.p.h G.t + 6) + (editT G e).cost ≤ M

/-- **cor:single for cor:indel (a)**: as `CorIndel`, but **every single** operation, insertions and deletions included, takes `O((n+1)^(1-a+ε))` time.

As there, the period `E = ⌈(N+1)^a⌉` is that of cor:line for the array of the proof, which here has `N = sizeW n = O(n lg² n)` positions.  An operation at a place that does not exist and an insertion into a full list are allowed and change nothing. -/
def CorSingle : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ (a : ℝ) (n : ℕ), 0 ≤ a → a ≤ 1 → 1 ≤ n → let E := ⌈((sizeW n : ℝ) + 1) ^ a⌉₊; let V := sweepV (worV E) n
    ∀ xs : Arr, xs.length ≤ n → ∀ (adv : Adv Edit) (t : ℕ), let run := play V (listW n) adv t (V.start () xs).val xs []
      LineBounds V (memS (memW E) n) K ε a n xs run ∧
      ∀ x ∈ run, ∀ e, x.op = .edit e → (x.steps : ℝ) ≤ K * ((n : ℝ) + 1) ^ (1 - a + ε)

/-! ### Any deterministic structure for arrays -/

section run
variable (V : Dyn Unit Arr (ℕ × Option ℤ)) {n : ℕ}

theorem afterV_app (a : Arr) (ops ops' : List (ℕ × Option ℤ)) (o : ℕ × Option ℤ) : afterV V a (ops ++ (o :: ops')) = afterV V a ((ops ++ [o]) ++ ops') := by simp

theorem movesV_run {a : Arr} {U : ℝ} (h : ∀ ops o, ((V.edit (afterV V a ops) o).cost : ℝ) ≤ U) : ∀ (ms : Moves) (ops : List (ℕ × Option ℤ)),
    (movesV V (afterV V a ops) ms).val = afterV V a (ops ++ ms.map readM) ∧ ((movesV V (afterV V a ops) ms).cost : ℝ) ≤ ms.length * (U + 1) + 1
  | [], ops => by simp [movesV]
  | m :: ms, ops => by
    obtain ⟨h1, h2⟩ := movesV_run h ms (ops ++ [readM m])
    have e := afterV_snoc V a ops (readM m)
    rw [e] at h1 h2
    refine ⟨?_, ?_⟩
    · rw [List.map_cons, afterV_app]; exact h1
    · have c : (movesV V (afterV V a ops) (m :: ms)).cost = 1 + ((V.edit (afterV V a ops) (readM m)).cost + (movesV V (V.edit (afterV V a ops) (readM m)).val ms).cost) := by
        simp only [movesV, cost_bind, cost_tick, val_bind]
      have := h ops (readM m)
      rw [c, List.length_cons]; push_cast; linarith

/-- **The run**, for fixed requests. -/
theorem run_all {a : Arr} {U Q W c d : ℝ} (hW : ∀ {xs : List (Option ℤ)} {G : SwSt}, SHolds n xs G → ∀ e, ((editT G e).val.2.length : ℝ) ≤ W ∧ ((editT G e).cost : ℝ) ≤ c)
    (hr : ∀ {xs : List (Option ℤ)} {G : SwSt}, SHolds n xs G → ∀ l r, ((rangeW G l r).cost : ℝ) ≤ d) (hU : 0 ≤ U) (hQ : 0 ≤ Q)
    (h : ∀ ops o, ((V.edit (afterV V a ops) o).cost : ℝ) ≤ U) (h' : ∀ ops l r, (V.ask (afterV V a ops) l r).val = rangeLis (opsApply a ops) l r ∧ ((V.ask (afterV V a ops) l r).cost : ℝ) ≤ Q) :
    ∀ (qs : List (Op Edit)) (G : SwSt) (ops : List (ℕ × Option ℤ)) (xs : List (Option ℤ)), SHolds n xs G → cellsOf G = opsApply a ops →
      let L := playOn (sweepV V n) (listW n) (G, afterV V a ops) xs qs
      AllRight (listW n) L ∧ (∀ x ∈ L, ∀ e, x.op = .edit e → (x.steps : ℝ) ≤ W * (U + 1) + c + 2) ∧ ∀ x ∈ L, ∀ l r, x.op = .ask l r → (x.steps : ℝ) ≤ Q + d + 1
  | [], _, _, _, _, _ => ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h)⟩
  | .edit e :: qs, G, ops, xs, hG, hc => by
    obtain ⟨g1, g2, -, -⟩ := editT_spec hG e
    obtain ⟨m1, m2⟩ := movesV_run V h (editT G e).val.2 ops
    obtain ⟨w1, w2⟩ := hW hG e
    rw [hc, ← opsApply_app] at g2
    obtain ⟨r1, r2, r3⟩ := run_all hW hr hU hQ h h' qs _ (ops ++ (editT G e).val.2.map readM) _ g1 g2.symm
    have el : playOn (sweepV V n) (listW n) (G, afterV V a ops) xs (.edit e :: qs) = ⟨.edit e, xs, none, ((sweepV V n).edit (G, afterV V a ops) e).cost⟩ ::
        playOn (sweepV V n) (listW n) ((editT G e).val.1, afterV V a (ops ++ (editT G e).val.2.map readM)) (e.after n xs) qs := by rw [← m1]; rfl
    have ec : ((sweepV V n).edit (G, afterV V a ops) e).cost = 1 + ((editT G e).cost + ((movesV V (afterV V a ops) (editT G e).val.2).cost + 0)) := rfl
    intro L
    have hL : L = _ := el
    rw [hL]
    refine ⟨fun x hx l r hh => ?_, fun x hx e' hh => ?_, fun x hx l r hh => ?_⟩ <;> rcases List.mem_cons.1 hx with rfl | hx
    · cases hh
    · exact r1 x hx l r hh
    · have w3 : ((editT G e).val.2.length : ℝ) * (U + 1) ≤ W * (U + 1) := mul_le_mul_of_nonneg_right w1 (by linarith)
      show (((sweepV V n).edit (G, afterV V a ops) e).cost : ℝ) ≤ _
      rw [ec]; push_cast; linarith
    · exact r2 x hx e' hh
    · cases hh
    · exact r3 x hx l r hh
  | .ask l r :: qs, G, ops, xs, hG, hc => by
    obtain ⟨r1, r2, r3⟩ := run_all hW hr hU hQ h h' qs G ops xs hG hc
    have hd := hr hG l r
    have ea : ((sweepV V n).ask (G, afterV V a ops) l r).val = rangeLis xs l r ∧ (((sweepV V n).ask (G, afterV V a ops) l r).cost : ℝ) ≤ Q + d + 1 := by
      have ev : (sweepV V n).ask (G, afterV V a ops) l r = (do tick; let R ← rangeW G l r; match R with
          | none => return 0
          | some uv => V.ask (afterV V a ops) uv.1 uv.2) := rfl
      rw [ev]
      simp only [val_bind, cost_bind, cost_tick]
      rcases rangeW_spec hG l r with ⟨s1, s2⟩ | ⟨u, v, s1, -, -, s4⟩
      · rw [s1]; exact ⟨s2.symm, by simp only [cost_pure]; push_cast; linarith⟩
      · obtain ⟨t1, t2⟩ := h' ops u v
        rw [s1]; exact ⟨by rw [t1, ← hc, s4], by push_cast; linarith⟩
    refine ⟨fun x hx l' r' hh => ?_, fun x hx e' hh => ?_, fun x hx l' r' hh => ?_⟩ <;> rcases List.mem_cons.1 (show x ∈ _ :: playOn (sweepV V n) (listW n) (G, afterV V a ops) xs qs from hx) with rfl | hx
    · cases hh; exact congrArg some ea.1
    · exact r1 x hx l' r' hh
    · cases hh
    · exact r2 x hx e' hh
    · cases hh; exact ea.2
    · exact r3 x hx l' r' hh

end run
end RangeLIS.PaperText.Sweep
