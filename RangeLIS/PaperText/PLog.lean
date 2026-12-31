import RangeLIS.PaperText.PEntry

/-!
# The log and its cuts

* `feas`, `cur`: the feasible pivots of a pair `(x,z)`, and the sum of the two legs of a pivot for the points `P`.
* **`LogOk`**: what the log says about the changes from `P₀` (the last build) to `P` (now): two feasible pivots that no interval of the log separates have the same change of the sum.
  `LogOk.cons`: it stays so after an event. "Each part has identical accumulated change of the sum at all its pivots."
* `cutsT_does`: the boundaries at `x` and `z`, at most four for each entry; `sorted_does`: the sort.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below.Pick

open RangeLIS.Steps RangeLIS.BelowHalf.Store
open RangeLIS.PaperText.E (OnePer Anti ch len)
open DynLIS.CubeOuter (Price lg)

variable {q : PickBox} {a b : ℤ} {k H U : ℕ} {p : ℤ → E.Pt} {P P₀ P' : Finset E.Pt} {ys : Array ℤ} {x z : ℤ} {log : List (Dir × Dir)}

/-- the pivot `i` is feasible for `(x,z)` -/
def feas (k : ℕ) (p : ℤ → E.Pt) (x z i : ℤ) : Prop := (0 ≤ i ∧ i < k) ∧ x ≤ hgt p i ∧ hgt p i ≤ z

/-- `F(x,p) + B(p,z)` for the points `P` -/
def cur (a b : ℤ) (p : ℤ → E.Pt) (P : Finset E.Pt) (x z i : ℤ) : ℤ := fL a p P i x + bL b p P i z

/-- The pair is in the rectangle. -/
structure InBox (q : PickBox) (x z : ℤ) : Prop where
  x1 : q.x1 ≤ x
  x2 : x ≤ q.x2
  z1 : q.z1 ≤ z
  z2 : z ≤ q.z2

def inF (e : Dir × Dir) (x i : ℤ) : Prop := (e.1.ends x).val.1 ≤ i ∧ i < (e.1.ends x).val.2
def inB (e : Dir × Dir) (z i : ℤ) : Prop := (e.2.ends z).val.1 ≤ i ∧ i < (e.2.ends z).val.2

instance (e : Dir × Dir) (x i : ℤ) : Decidable (inF e x i) := inferInstanceAs (Decidable (_ ∧ _))
instance (e : Dir × Dir) (z i : ℤ) : Decidable (inB e z i) := inferInstanceAs (Decidable (_ ∧ _))

/-- **The log from `P₀` to `P`.** -/
structure LogOk (q : PickBox) (a b : ℤ) (k : ℕ) (p : ℤ → E.Pt) (U : ℕ) (P₀ P : Finset E.Pt) (log : List (Dir × Dir)) : Prop where
  ends : ∀ x z, InBox q x z → ∀ e ∈ log, (0 ≤ (e.1.ends x).val.1 ∧ 0 ≤ (e.1.ends x).val.2 ∧ 0 ≤ (e.2.ends z).val.1 ∧ 0 ≤ (e.2.ends z).val.2) ∧ (e.1.ends x).cost ≤ U ∧ (e.2.ends z).cost ≤ U
  diff : ∀ x z, InBox q x z → ∀ i j, feas k p x z i → feas k p x z j → (∀ e ∈ log, (inF e x i ↔ inF e x j) ∧ (inB e z i ↔ inB e z j)) →
    cur a b p P x z i - cur a b p P₀ x z i = cur a b p P x z j - cur a b p P₀ x z j

theorem LogOk.nil : LogOk q a b k p U P P [] := ⟨fun _ _ _ _ h => absurd h List.not_mem_nil, fun _ _ _ i j _ _ _ => by omega⟩

/-- **One event more.** -/
theorem LogOk.cons {e : Dir × Dir} (h : LogOk q a b k p U P₀ P log) (he : Entry q a b k p P P' U e) (hs : PickStep P P') (h1 : OnePer P) (h2 : OnePer P') :
    LogOk q a b k p U P₀ P' (e :: log) where
  ends x z hb e' h' := by
    rcases List.mem_cons.1 h' with rfl | h'
    · obtain ⟨a1, -, a3⟩ := he.f x hb.x1 hb.x2
      obtain ⟨b1, -, b3⟩ := he.b z hb.z1 hb.z2
      exact ⟨⟨a1.1, a1.1.trans a1.2.1, b1.1, b1.1.trans b1.2.1⟩, a3, b3⟩
    · exact h.ends x z hb e' h'
  diff x z hb i j hi hj same := by
    obtain ⟨Q, c, ε, -, key⟩ := step_big hs h1 h2
    have old := h.diff x z hb i j hi hj fun e' h' => same e' (List.mem_cons_of_mem _ h')
    obtain ⟨s1, s2⟩ := same e List.mem_cons_self
    have f : ∀ i, feas k p x z i → fL a p P' i x = fL a p P i x + ε * (if inF e x i then 1 else 0) ∧
        bL b p P' i z = bL b p P i z + ε * (if inB e z i then 1 else 0) := fun i hi => by
      have e1 := ((he.f x hb.x1 hb.x2).2.1 i).symm
      have e2 := ((he.b z hb.z1 hb.z2).2.1 i).symm
      have g1 : inF e x i ↔ ch P (a, x) (p (i + 1)) ≠ ch P' (a, x) (p (i + 1)) := e1.trans ⟨fun h => h.2.2, fun h => ⟨hi.1, ⟨hb.x1, hb.x2, hi.2.1⟩, h⟩⟩
      have g2 : inB e z i ↔ ch P (p (i + 1)) (b, z) ≠ ch P' (p (i + 1)) (b, z) := e2.trans ⟨fun h => h.2.2, fun h => ⟨hi.1, ⟨hb.z1, hb.z2, hi.2.2⟩, h⟩⟩
      refine ⟨(key _ _).2.trans ?_, (key _ _).2.trans ?_⟩
      · unfold fL; congr 2; exact if_congr g1.symm rfl rfl
      · unfold bL; congr 2; exact if_congr g2.symm rfl rfl
    obtain ⟨i1, i2⟩ := f i hi
    obtain ⟨j1, j2⟩ := f j hj
    have c1 : (if inF e x i then (1 : ℤ) else 0) = (if inF e x j then 1 else 0) := if_congr s1 rfl rfl
    have c2 : (if inB e z i then (1 : ℤ) else 0) = (if inB e z j then 1 else 0) := if_congr s2 rfl rfl
    unfold cur at old ⊢
    rw [i1, i2, j1, j2, c1, c2]
    omega

/-! ### The cuts -/

/-- No boundary of the log is inside `[c,d)`. -/
def Whole (log : List (Dir × Dir)) (x z c d : ℤ) : Prop := ∀ i j, c ≤ i → i < d → c ≤ j → j < d → ∀ e ∈ log, (inF e x i ↔ inF e x j) ∧ (inB e z i ↔ inB e z j)

theorem cutsT_does (hU : ∀ e ∈ log, (e.1.ends x).cost ≤ U ∧ (e.2.ends z).cost ≤ U) : let r := cutsT x z log
    r.val.length = 4 * log.length ∧ r.cost ≤ (2 * U + 1) * log.length + 1 ∧
      ∀ c, c ∈ r.val ↔ ∃ e ∈ log, c = (e.1.ends x).val.1 ∨ c = (e.1.ends x).val.2 ∨ c = (e.2.ends z).val.1 ∨ c = (e.2.ends z).val.2 := by
  induction log with
  | nil => simp [cutsT]
  | cons e es ih =>
    obtain ⟨a1, a2, a3⟩ := ih fun e he => hU e (List.mem_cons_of_mem _ he)
    obtain ⟨u1, u2⟩ := hU e List.mem_cons_self
    simp only [cutsT, val_bind, cost_bind, cost_tick, val_pure, cost_pure, List.length_cons]
    refine ⟨by omega, by rw [Nat.mul_succ]; omega, fun c => ?_⟩
    simp only [List.mem_cons, a3, exists_eq_or_imp, or_assoc]

/-- "Cut at the two boundaries of each returned interval": between neighbouring cuts there is no boundary. -/
theorem whole_of {c d : ℤ} (h : ∀ v ∈ (cutsT x z log).val, v ≤ c ∨ d ≤ v) (hU : ∀ e ∈ log, (e.1.ends x).cost ≤ U ∧ (e.2.ends z).cost ≤ U) : Whole log x z c d := by
  intro i j i1 i2 j1 j2 e he
  have m := (cutsT_does hU).2.2
  have h1 := h _ ((m _).2 ⟨e, he, Or.inl rfl⟩)
  have h2 := h _ ((m _).2 ⟨e, he, Or.inr (Or.inl rfl)⟩)
  have h3 := h _ ((m _).2 ⟨e, he, Or.inr (Or.inr (Or.inl rfl))⟩)
  have h4 := h _ ((m _).2 ⟨e, he, Or.inr (Or.inr (Or.inr rfl))⟩)
  unfold inF inB
  constructor <;> constructor <;> intro h <;> omega

/-- the sort -/
theorem sorted_does {N : ℕ} (l : List ℤ) (m : ℕ) (hm : l.length = m) (hN : m ≤ 4 * N + 4) : let r := msort (fun a b : ℤ => decide (a ≤ b)) m l
    r.1.Pairwise (· ≤ ·) ∧ (∀ c, c ∈ r.1 ↔ c ∈ l) ∧ r.1.length = m ∧ r.2 ≤ 4 * m * (lg N + 2) + 1 := by
  refine ⟨?_, fun c => (msort_perm _ m l).mem_iff, (msort_length _ _ _).trans hm, ?_⟩
  · have := KP.msort_pairwise (fun a b : ℤ => decide (a ≤ b)) (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; omega)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) m l (by omega)
    exact this.imp fun h => by simpa using h
  · have h1 : N + 1 < 2 ^ lg N := by
      have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (N + 2)
      unfold lg; omega
    have := msort_cost (fun a b : ℤ => decide (a ≤ b)) m (lg N + 2) l (by rw [pow_add]; omega)
    rwa [hm] at this

end RangeLIS.PaperText.Below.Pick
