import RangeLIS.PaperText.CTimeLocal

/-! # Time, 26: a whole external event on the stored copy (`thm:block`, the part about `External`), and the black boxes for the rest

`externalS` repairs all trees and finds the interval of change by probes in the higher state, in `O((Q+1) log M · λ²(λ+τ))` steps: "`Õ(1)`". The higher state is the new copy if the
profile goes up, and the old one otherwise.

Two more black boxes: `Dict` is a balanced search tree for a set of integers (the tails at a boundary, the keys `𝒦` of a block); `Builder` is the build of a copy from the array
(windows, ranks, layers, all trees and structures: "each block is built in `Õ(M)` time"). -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText Steps

variable {Q τ b1 lam : ℕ} {b2 : ℕ → ℕ → ℕ} {C : View Q} {K0 : Finset ℕ} {ag ag1 ag2 : ℕ}

/-- **`External`** on the stored copy: `rfo` and `rfn` read the old and the new profile, which differ by one on `[x₁,x₂]`. The text changes first and searches
afterwards, "in the old version if a point disappears"; its structures "are changed by copying paths". Here the arrays of windows are written in place (`writeA`), so in this case the
program searches first: the same probes and repairs in the other order. -/
def externalS {S M Y : ℕ} (Sc : Scores S M Y τ b1 b2) (rfo rfn : ℕ → Steps ℤ) (x1 x2 : ℕ) (up : Bool) (G : List (Array (Win Q Sc.σ1 Sc.σ2))) :
    Steps (List (Array (Win Q Sc.σ1 Sc.σ2)) × Option (ℕ × ℕ)) := do
  if up then
    let G' ← extCopy Sc.rt Sc.ra Sc.rb rfo rfn x1 x2 up G
    let I ← extI (probeS Sc.rt Sc.ra Sc.rb rfn G') Y x1 x2
    return (G', I)
  else
    let I ← extI (probeS Sc.rt Sc.ra Sc.rb rfo G) Y x1 x2
    let G' ← extCopy Sc.rt Sc.ra Sc.rb rfo rfn x1 x2 up G
    return (G', I)

/-- **An external event on the stored copy**: the invariant, the interval, and the steps. -/
theorem externalS_spec {Sc : Scores C.S C.M C.Y τ b1 b2} (hC : IsView C) (hcov : Covered C.S C.M C.Y C.P0 C.χ C.P) {f g : ℕ → ℕ} (h1 : IsProf C.Y f) (h2 : IsProf C.Y g) {x1 x2 : ℕ} {up : Bool}
    (hm : Moves C.Y f g x1 x2 up) {G : List (Array (Win Q Sc.σ1 Sc.σ2))} (hG : IsCopy (C.prof f) Sc ag K0 lam G) {rfo rfn : ℕ → Steps ℤ} (hrfo : RdF (C.prof f) rfo τ)
    (hrfn : RdF (C.prof g) rfn τ) (hl : 1 ≤ lam) (hlam : C.Y + 1 ≤ 2 ^ lam) :
    IsCopy (C.prof g) Sc ag K0 lam (externalS Sc rfo rfn x1 x2 up G).val.1 ∧
    (∀ a b, (externalS Sc rfo rfn x1 x2 up G).val.2 = some (a, b) → a ≤ b ∧ b ≤ C.Y) ∧
    (∀ z ≤ C.Y, InI (externalS Sc rfo rfn x1 x2 up G).val.2 z ↔ fo C.M C.P g z ≠ fo C.M C.P f z) ∧
    (externalS Sc rfo rfn x1 x2 up G).cost ≤ 9200 * ((Q + 1) * (Nat.log 2 C.M + 1) * (lam ^ 2 * (lam + 2 * τ))) := by
  obtain ⟨a1, a2⟩ := extCopy_spec (Sc := Sc) hC h1 h2 hm hG hrfo hrfn hl hlam
  unfold externalS
  generalize extCopy Sc.rt Sc.ra Sc.rb rfo rfn x1 x2 up G = G' at *
  have fin : ∀ r : Steps (Option (ℕ × ℕ)), r.cost ≤ 2 * ((lam + 1) * (400 * ((Q + 1) * (lam + 2 * τ) * (Nat.log 2 C.M + 1)) + 1) + 1) →
      G'.cost + r.cost ≤ 9200 * ((Q + 1) * (Nat.log 2 C.M + 1) * (lam ^ 2 * (lam + 2 * τ))) := fun r hr => by
    have v0 : 1 * 1 * 1 ≤ (Q + 1) * (lam + 2 * τ) * (Nat.log 2 C.M + 1) := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    have p1 : lam + 1 ≤ 2 * lam ^ 2 := by nlinarith
    have m1 : (lam + 1) * (400 * ((Q + 1) * (lam + 2 * τ) * (Nat.log 2 C.M + 1)) + 1) ≤ (2 * lam ^ 2) * (401 * ((Q + 1) * (lam + 2 * τ) * (Nat.log 2 C.M + 1))) := Nat.mul_le_mul p1 (by omega)
    have m2 : (2 * lam ^ 2) * (401 * ((Q + 1) * (lam + 2 * τ) * (Nat.log 2 C.M + 1))) = 802 * ((Q + 1) * (Nat.log 2 C.M + 1) * (lam ^ 2 * (lam + 2 * τ))) := by ring
    have m3 : (Q + 1) * (lam ^ 2 * (lam + 2 * τ)) * (Nat.log 2 C.M + 1) = (Q + 1) * (Nat.log 2 C.M + 1) * (lam ^ 2 * (lam + 2 * τ)) := by ring
    have m4 : 1 ≤ (Q + 1) * (Nat.log 2 C.M + 1) * (lam ^ 2 * (lam + 2 * τ)) := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (pow_facts (τ := τ) hl).1
    rw [m2] at m1; rw [m3] at a2; omega
  cases up with
  | true =>
    rw [ite_eq_left rfl]
    simp only [val_bind, cost_bind, val_pure, cost_pure, add_zero]
    have pU : PrOk (C.prof g) (probeS Sc.rt Sc.ra Sc.rb rfn G'.val) (400 * ((Q + 1) * (lam + 2 * τ) * (Nat.log 2 C.M + 1))) := fun z hz => probeS_spec (C := C.prof g) (hC.prof h2) a1 hrfn hl hz
    obtain ⟨e1, e2, e3⟩ := extI_spec (C := C.prof g) (hC.prof h2) hcov h1 hm pU hlam
    exact ⟨a1, e1, e2, fin _ e3⟩
  | false =>
    rw [ite_eq_right Bool.false_ne_true]
    simp only [val_bind, cost_bind, val_pure, cost_pure, add_zero]
    have pU : PrOk (C.prof f) (probeS Sc.rt Sc.ra Sc.rb rfo G) (400 * ((Q + 1) * (lam + 2 * τ) * (Nat.log 2 C.M + 1))) := fun z hz => probeS_spec (C := C.prof f) (hC.prof h1) hG hrfo hl hz
    obtain ⟨e1, e2, e3⟩ := extI_spec (C := C.prof f) (hC.prof h1) hcov h2 hm pU hlam
    exact ⟨a1, e1, fun z hz => (e2 z hz).trans ne_comm, by rw [Nat.add_comm]; exact fin _ e3⟩

/-- The smallest element `> x`, if there is one. -/
def IsNext (t : Finset ℕ) (x : ℕ) (o : Option ℕ) : Prop := (∀ w, o = some w → w ∈ t ∧ x < w ∧ ∀ y ∈ t, x < y → w ≤ y) ∧ (o = none → ∀ y ∈ t, y ≤ x)

/-- A balanced search tree for a set of integers `≤ Y+1`: the number of elements `≤ z`, test, insertion, deletion, the number of all elements, the next larger element; each in at most
`τ` steps. The trees are changed by copying paths, so old versions stay readable. -/
structure Dict (Y τ : ℕ) where
  δ : Type
  nil : δ
  rep : Finset ℕ → δ → Prop
  rank : δ → ℕ → Steps ℤ
  mem : δ → ℕ → Steps Bool
  ins : δ → ℕ → Steps δ
  del : δ → ℕ → Steps δ
  size : δ → Steps ℕ
  next : δ → ℕ → Steps (Option ℕ)
  nil_ok : rep ∅ nil
  rank_ok : ∀ {t d}, rep t d → ∀ z ≤ Y, (rank d z).val = cnt t z ∧ (rank d z).cost ≤ τ
  mem_ok : ∀ {t d}, rep t d → ∀ x ≤ Y + 1, ((mem d x).val = true ↔ x ∈ t) ∧ (mem d x).cost ≤ τ
  ins_ok : ∀ {t d}, rep t d → ∀ x ≤ Y + 1, rep (insert x t) (ins d x).val ∧ (ins d x).cost ≤ τ
  del_ok : ∀ {t d}, rep t d → ∀ x ≤ Y + 1, rep (t.erase x) (del d x).val ∧ (del d x).cost ≤ τ
  size_ok : ∀ {t d}, rep t d → (size d).val = #t ∧ (size d).cost ≤ τ
  next_ok : ∀ {t d}, rep t d → ∀ x ≤ Y + 1, IsNext t x (next d x).val ∧ (next d x).cost ≤ τ

/-- "One tail moves." -/
def moveT {Y τ : ℕ} (Dc : Dict Y τ) (up : Bool) (a b : ℕ) (t : Dc.δ) : Steps Dc.δ :=
  if up then do
    let t1 ← Dc.del t (b + 1)
    Dc.ins t1 a
  else if b < Y then do
    let t1 ← Dc.del t a
    Dc.ins t1 (b + 1)
  else Dc.del t a

theorem moveT_spec {Y τ : ℕ} (Dc : Dict Y τ) (up : Bool) {a b : ℕ} (ha : a ≤ Y) (hb' : b ≤ Y) {t : Finset ℕ} {d : Dc.δ} (h : Dc.rep t d) :
    Dc.rep (moveTail Y up a b t) (moveT Dc up a b d).val ∧ (moveT Dc up a b d).cost ≤ 2 * τ := by
  unfold moveT moveTail
  cases up with
  | true =>
    simp only [ite_true, val_bind, cost_bind]
    obtain ⟨h1, h2⟩ := Dc.del_ok h (b + 1) (by omega); obtain ⟨h3, h4⟩ := Dc.ins_ok h1 a (by omega)
    exact ⟨h3, by omega⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    by_cases hb : b < Y
    · simp only [ite_eq_left hb, val_bind, cost_bind]
      obtain ⟨h1, h2⟩ := Dc.del_ok h a (by omega); obtain ⟨h3, h4⟩ := Dc.ins_ok h1 (b + 1) (by omega)
      exact ⟨h3, by omega⟩
    · simp only [ite_eq_right hb]; obtain ⟨h1, h2⟩ := Dc.del_ok h a (by omega); exact ⟨h1, by omega⟩

end RangeLIS.PaperText.Cube
