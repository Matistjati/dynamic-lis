import RangeLIS.PaperText.CTimeLocCopy

/-! # Time, 18: the searches with stored probes: `External`, and the two ends in `Local`

`PrOk C pr κ`: the program `pr` is a probe for the state `C`, with at most `κ` steps; `probeS_spec` (CTimeProbe.lean) gives this for a stored copy. `extI` is the search of
`External`: "Both sets are found by binary search with `Õ(1)` probes in the higher state." `endsI`: "If we know one element of `J`, we find both ends by binary search." -/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube

open RangeLIS.PaperText Steps

variable {Q κ lam : ℕ} {C : View Q}

/-- Binary search for the first element of `[lo,hi)` with a property that stays true once it is true. -/
theorem search_spec {P : ℕ → Steps Bool} {p : ℕ → Prop} {lo hi c : ℕ} (hlh : lo ≤ hi) (hP : ∀ i, lo ≤ i → i < hi → ((P i).val = true ↔ p i) ∧ (P i).cost ≤ c)
    (mono : ∀ a b, lo ≤ a → a ≤ b → b < hi → p a → p b) (hs : hi ≤ 2 ^ lam) :
    lo ≤ (TreeAlg.searchS P lo hi).val ∧ (TreeAlg.searchS P lo hi).val ≤ hi ∧ (∀ t, lo ≤ t → t < (TreeAlg.searchS P lo hi).val → ¬ p t) ∧
      (∀ t, (TreeAlg.searchS P lo hi).val ≤ t → t < hi → p t) ∧ (TreeAlg.searchS P lo hi).cost ≤ (lam + 1) * (c + 1) + 1 := by
  obtain ⟨s1, s2⟩ := TreeAlg.searchS_spec P lo hi c (2 ^ lam) (fun i h1 h2 => (hP i h1 h2).2) (by omega)
  rw [Nat.log_pow (by norm_num)] at s2
  obtain ⟨b1, b2, b3, b4⟩ := bsearch_spec (fun i => (P i).val) hlh fun a b h1 h2 h3 h4 => (hP b (by omega) h3).1.2 (mono a b h1 h2 h3 ((hP a h1 (by omega)).1.1 h4))
  rw [← s1] at b1 b2 b3 b4
  refine ⟨b1, b2, fun t h1 h2 h3 => ?_, fun t h1 h2 => ?_, s2⟩
  · have := b4 t h1 h2; rw [(hP t h1 (by omega)).1.2 h3] at this; exact Bool.noConfusion this
  · have h3 := b3 (by omega); exact mono _ t b1 h1 h2 ((hP _ b1 (by omega)).1.1 h3)

/-- `pr` is a probe for the state `C`. -/
def PrOk (C : View Q) (pr : ℕ → Steps (Ans Q)) (κ : ℕ) : Prop := ∀ z ≤ C.Y, IsProbe C z (pr z).val ∧ (pr z).cost ≤ κ

/-- The interval that `External` returns. -/
def extI (pr : ℕ → Steps (Ans Q)) (Y x1 x2 : ℕ) : Steps (Option (ℕ × ℕ)) := do
  let a ← TreeAlg.searchS (fun z => do let r ← pr z; return decide (x1 ≤ r.lo)) 0 (Y + 1)
  let b ← TreeAlg.searchS (fun z => do let r ← pr z; return decide (x2 < r.hi)) 0 (Y + 1)
  return if a < b then some (a, b - 1) else none

/-- **External events, equation (external), with steps**: "the interval on which `f̂` changes is `{z : λ↑(z) ≥ x₁} ∩ {z : ρ↑(z) ≤ x₂}`". `C` is the higher state. -/
theorem extI_spec (hC : IsView C) (hcov : Covered C.S C.M C.Y C.P0 C.χ C.P) {f : ℕ → ℕ} (hf : IsProf C.Y f) {x1 x2 : ℕ}
    (h : ∀ x ≤ C.Y, C.f x = f x + if x1 ≤ x ∧ x ≤ x2 then 1 else 0) {pr : ℕ → Steps (Ans Q)} (hp : PrOk C pr κ) (hlam : C.Y + 1 ≤ 2 ^ lam) :
    (∀ a b, (extI pr C.Y x1 x2).val = some (a, b) → a ≤ b ∧ b ≤ C.Y) ∧ (∀ z ≤ C.Y, InI (extI pr C.Y x1 x2).val z ↔ fo C.M C.P C.f z ≠ fo C.M C.P f z) ∧
    (extI pr C.Y x1 x2).cost ≤ 2 * ((lam + 1) * (κ + 1) + 1) := by
  have hm := (lem_rows hC.P hC.K hC.f).2
  have val := fun z (hz : z ≤ C.Y) => (lem_probe hC hcov hz).2 _ (hp z hz).1
  obtain ⟨-, a2, a3, a4, a5⟩ := search_spec (P := fun z => do let r ← pr z; return decide (x1 ≤ r.lo)) (p := fun z => x1 ≤ RangeLIS.PaperText.Cube.lam C.M C.P C.K C.f z)
    (c := κ) (Nat.zero_le (C.Y + 1)) (fun i _ hi => ⟨by simp only [val_bind, val_pure, decide_eq_true_iff, (val i (by omega)).2.1], by
      simp only [cost_bind, cost_pure]; exact (hp i (by omega)).2⟩) (fun a b _ hab hb h1 => h1.trans (hm a b hab (by omega)).1) hlam
  obtain ⟨-, b2, b3, b4, b5⟩ := search_spec (P := fun z => do let r ← pr z; return decide (x2 < r.hi)) (p := fun z => x2 < rho C.M C.P C.K C.f z)
    (c := κ) (Nat.zero_le (C.Y + 1)) (fun i _ hi => ⟨by simp only [val_bind, val_pure, decide_eq_true_iff, (val i (by omega)).2.2.1], by
      simp only [cost_bind, cost_pure]; exact (hp i (by omega)).2⟩) (fun a b _ hab hb h1 => h1.trans_le (hm a b hab (by omega)).2) hlam
  unfold extI
  simp only [val_bind, val_pure, cost_bind, cost_pure, add_zero]
  generalize TreeAlg.searchS (fun z => do let r ← pr z; return decide (x1 ≤ r.lo)) 0 (C.Y + 1) = a at *
  generalize TreeAlg.searchS (fun z => do let r ← pr z; return decide (x2 < r.hi)) 0 (C.Y + 1) = b at *
  have key : ∀ z ≤ C.Y, fo C.M C.P C.f z ≠ fo C.M C.P f z ↔ a.val ≤ z ∧ z < b.val := fun z hz => by
    rw [(interval_rows (M := C.M) hC.K hf hC.f h hz).2.2]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by by_contra h3; exact a3 z (Nat.zero_le _) (not_le.1 h3) h1, by by_contra h3; exact absurd (b4 z (not_lt.1 h3) (by omega)) (not_lt.2 h2)⟩
    · rintro ⟨h1, h2⟩; exact ⟨a4 z h1 (by omega), not_lt.1 (b3 z (Nat.zero_le _) h2)⟩
  refine ⟨fun c d hcd => ?_, fun z hz => ?_, by omega⟩
  · split_ifs at hcd with hab
    simp only [Option.some.injEq, Prod.mk.injEq] at hcd; omega
  · rw [key z hz]; unfold InI
    constructor
    · rintro ⟨c, d, h1, h2, h3⟩
      split_ifs at h1 with hab
      simp only [Option.some.injEq, Prod.mk.injEq] at h1; omega
    · rintro ⟨h1, h2⟩; exact ⟨a.val, b.val - 1, ite_eq_left (by omega), h1, by omega⟩

/-! ## Tests and ends in `Local` -/

variable {c : ℕ × ℕ}

/-- "For a single `z` we can test whether `z ∈ J` by a probe in each state." -/
def testT (prL prU : ℕ → Steps (Ans Q)) (z : ℕ) : Steps Bool := do
  let a ← prL z
  let b ← prU z
  return decide (a.val < b.val)

theorem testT_spec (h : IsPair C c) {prL prU : ℕ → Steps (Ans Q)} (hL : PrOk C prL κ) (hU : PrOk (C.add c) prU κ) {z : ℕ} (hz : z ≤ C.Y) :
    ((testT prL prU z).val = true ↔ InJ C c z) ∧ (testT prL prU z).cost ≤ 2 * κ := by
  have a := (lem_probe h.dn h.covDn hz).2 _ (hL z hz).1
  have b := (lem_probe h.up h.covUp (C := C.add c) hz).2 _ (hU z hz).1
  have a' := (hL z hz).2; have b' := (hU z hz).2
  refine ⟨?_, by simp only [testT, cost_bind, cost_pure]; omega⟩
  simp only [testT, val_bind, val_pure, decide_eq_true_iff, a.1, b.1]; rfl

/-- The first column of a list that passes the test. -/
def firstT (test : ℕ → Steps Bool) : List ℕ → Steps (Option ℕ)
  | [] => do tick; return none
  | z :: l => do
    tick
    let b ← test z
    if b then return some z else firstT test l

theorem firstT_spec {test : ℕ → Steps Bool} {p : ℕ → Prop} {m : ℕ} : ∀ l : List ℕ, (∀ z ∈ l, ((test z).val = true ↔ p z) ∧ (test z).cost ≤ m) →
    ((∃ t ∈ l, p t) → ∃ t ∈ l, p t ∧ (firstT test l).val = some t) ∧ ((¬ ∃ t ∈ l, p t) → (firstT test l).val = none) ∧ (firstT test l).cost ≤ (m + 1) * l.length + 1 := by
  intro l; induction l with
  | nil => intro _; simp [firstT]
  | cons z l ih =>
    intro h
    obtain ⟨i1, i2, i3⟩ := ih fun y hy => h y (by simp [hy])
    have hz := h z (by simp)
    simp only [firstT, val_bind, cost_bind, cost_tick, val_ite, cost_ite, val_pure, cost_pure, List.length_cons]
    by_cases hb : (test z).val = true
    · refine ⟨fun _ => ⟨z, by simp, hz.1.1 hb, ite_eq_left hb⟩, fun hn => absurd ⟨z, by simp, hz.1.1 hb⟩ hn, ?_⟩
      rw [ite_eq_left hb, mul_add]; omega
    · refine ⟨fun ⟨t, ht, hp⟩ => ?_, fun hn => ?_, ?_⟩
      · rcases List.mem_cons.1 ht with rfl | ht
        · exact absurd (hz.1.2 hp) hb
        · obtain ⟨t', h1, h2, h3⟩ := i1 ⟨t, ht, hp⟩
          exact ⟨t', by simp [h1], h2, by rw [ite_eq_right hb]; exact h3⟩
      · rw [ite_eq_right hb]; exact i2 fun ⟨t, ht, hp⟩ => hn ⟨t, by simp [ht], hp⟩
      · rw [ite_eq_right hb, mul_add]; omega

/-- From a list of columns to the interval `J`: the tests, and the two ends. -/
def endsI (test : ℕ → Steps Bool) (Y : ℕ) (l : List ℕ) : Steps (Option (ℕ × ℕ)) := do
  let o ← firstT test l
  match o with
  | none => return none
  | some t => do
    let a ← TreeAlg.searchS test 0 t
    let b ← TreeAlg.searchS (fun z => do let r ← test z; return !r) (t + 1) (Y + 1)
    return some (a, b - 1)

/-- If the list has an element of `J` whenever `J` is not empty, then the result is `J`. -/
theorem endsI_spec (h : IsPair C c) {test : ℕ → Steps Bool} {m : ℕ} (ht : ∀ z ≤ C.Y, ((test z).val = true ↔ InJ C c z) ∧ (test z).cost ≤ m) (hlam : C.Y + 1 ≤ 2 ^ lam)
    {l : List ℕ} (hl : ∀ t ∈ l, t ≤ C.Y) (hf : (∃ z ≤ C.Y, InJ C c z) → ∃ t ∈ l, InJ C c t) :
    (∀ a b, (endsI test C.Y l).val = some (a, b) → a ≤ b ∧ b ≤ C.Y) ∧ (∀ z ≤ C.Y, InI (endsI test C.Y l).val z ↔ InJ C c z) ∧
      (endsI test C.Y l).cost ≤ (m + 1) * l.length + 2 * ((lam + 1) * (m + 1)) + 3 := by
  obtain ⟨f1, f2, f3⟩ := firstT_spec (test := test) (p := InJ C c) l fun z hz => ht z (hl z hz)
  unfold endsI
  simp only [val_bind, cost_bind]
  by_cases hex : ∃ t ∈ l, InJ C c t
  · obtain ⟨t, t1, t2, t3⟩ := f1 hex
    have tY := hl t t1
    rw [t3]; dsimp only
    obtain ⟨a1, a2, a3, a4, a5⟩ := search_spec (P := test) (p := InJ C c) (c := m) (Nat.zero_le t) (fun i _ hi => ht i (by omega))
      (fun a b _ hab hb h1 => h.J_interval h1 t2 hab hb.le tY) (lam := lam) (by omega)
    obtain ⟨b1, b2, b3, b4, b5⟩ := search_spec (P := fun z => do let r ← test z; return !r) (p := fun z => ¬ InJ C c z) (c := m) (by omega : t + 1 ≤ C.Y + 1)
      (fun i _ hi => ⟨by simp only [val_bind, val_pure, Bool.not_eq_true', ← (ht i (by omega)).1, Bool.not_eq_true], by
        simp only [cost_bind, cost_pure]; exact (ht i (by omega)).2⟩)
      (fun a b ha hab hb h1 h2 => h1 (h.J_interval t2 h2 (by omega) hab (by omega))) hlam
    simp only [val_bind, val_pure, cost_bind, cost_pure, add_zero]
    generalize TreeAlg.searchS test 0 t = a at *
    generalize TreeAlg.searchS (fun z => do let r ← test z; return !r) (t + 1) (C.Y + 1) = b at *
    have key : ∀ z ≤ C.Y, InJ C c z ↔ a.val ≤ z ∧ z < b.val := fun z hz => by
      constructor
      · intro hJ
        exact ⟨by by_contra h3; exact a3 z (Nat.zero_le _) (not_le.1 h3) hJ, by by_contra h3; exact b4 z (not_lt.1 h3) (by omega) hJ⟩
      · rintro ⟨h1, h2⟩
        rcases lt_trichotomy z t with h3 | rfl | h3
        · exact a4 z h1 h3
        · exact t2
        · exact not_not.1 (b3 z h3 h2)
    refine ⟨fun c d hcd => ?_, fun z hz => ?_, by omega⟩
    · simp only [Option.some.injEq, Prod.mk.injEq] at hcd; omega
    · rw [key z hz]
      constructor
      · rintro ⟨c, d, h1, h2, h3⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at h1; omega
      · rintro ⟨h1, h2⟩; exact ⟨a.val, b.val - 1, rfl, h1, by omega⟩
  · rw [f2 hex]
    simp only [val_pure, cost_pure]
    exact ⟨fun a b e => by simp at e, fun z hz => ⟨fun ⟨a, b, e, _⟩ => by simp at e, fun hJ => absurd (hf ⟨z, hz, hJ⟩) hex⟩, by omega⟩

end RangeLIS.PaperText.Cube
