import RangeLIS.Curve.HMax
import RangeLIS.Curve.HTree

/-!
# Letter H, proofs 2: the operations on one optimizer: shifts, `slide`, `suppress`, `seek`

**Paper:** `thm:ordered-maxima`.

A layer is given by its old optimizer `O` on the full matrix `C` with pivots `[p0,p1]` and terminals `[z0,z1]`; `J s w`: the version `s` has the weights `w`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.High

open RangeLIS.Steps
open RangeLIS.BelowHalf.Meet (Rising Mat Top Wins)
open RangeLIS.BelowHalf (Dual.sign)

variable {ι σ : Type} {E : Reads ι σ} {bx : ι → LayerBox} {c : ι} {C : Mat} {pr : ℕ} {J : σ → (ℤ → ℤ) → Prop} {s : σ} {w : ℤ → ℤ} {lo hi u v p δ : ℤ}

/-- The old optimizer of the layer is right. -/
abbrev OldGood (E : Reads ι σ) (bx : ι → LayerBox) (c : ι) (C : Mat) (pr : ℕ) (J : σ → (ℤ → ℤ) → Prop) : Prop := (E.old c).Good (bx c).ends C pr J

theorem ask_spec (h : OldGood E bx c C pr J) (hs : J s w) (hp : (bx c).p0 ≤ (bx c).p1) {j : ℤ} (h1 : (bx c).z0 ≤ j) (h2 : j ≤ (bx c).z1) :
    let r := (E.old c).ask s j
    r.val.1 = mx (bx c).p0 (bx c).p1 (fun p => w p + C p j) ∧ First (bx c).p0 (bx c).p1 (fun p => w p + C p j) r.val.2.1 ∧
      (Best (bx c).p0 (bx c).p1 (fun p => w p + C p j) r.val.2.2 ∧ ∀ q, Best (bx c).p0 (bx c).p1 (fun p => w p + C p j) q → q ≤ r.val.2.2) ∧ r.cost ≤ pr := by
  have T : Top (bx c).ends w C fun j => mx (bx c).p0 (bx c).p1 fun p => w p + C p j := by
    refine ⟨fun z x hz => ?_, fun x _ => ?_⟩
    · have : z < (bx c).p1 + 1 := hz.1.2
      exact le_mx (f := fun p => w p + C p x) hz.1.1 (by omega)
    · obtain ⟨z, z1, z2, e⟩ := mx_mem (f := fun p => w p + C p x) hp
      have hx : (bx c).z0 ≤ x ∧ x < (bx c).z1 + 1 := ‹_›
      exact ⟨z, ⟨⟨z1, show z < (bx c).p1 + 1 by omega⟩, hx.1, hx.2⟩, e.symm⟩
  have W : ∀ q, Wins (bx c).ends w C (fun j => mx (bx c).p0 (bx c).p1 fun p => w p + C p j) q j ↔ Best (bx c).p0 (bx c).p1 (fun p => w p + C p j) q := fun q => by
    rw [best_iff]
    exact ⟨fun h => ⟨⟨h.1.1.1, by have : q < (bx c).p1 + 1 := h.1.1.2; omega⟩, h.2⟩, fun h => ⟨⟨⟨h.1.1, show q < (bx c).p1 + 1 by omega⟩, h1, show j < (bx c).z1 + 1 by omega⟩, h.2⟩⟩
  obtain ⟨a1, a2, a3, a4⟩ := h.ask s w _ hs T j ⟨h1, show j < (bx c).z1 + 1 by omega⟩
  exact ⟨a1, ⟨(W _).1 a2.1, fun y hy => a2.2 ((W y).2 hy)⟩, ⟨(W _).1 a3.1, fun y hy => a3.2 ((W y).2 hy)⟩, a4⟩

theorem shift_spec (h : OldGood E bx c C pr J) (hs : J s w) (up : Bool) (v v' : ℤ) :
    ∃ w', J ((E.old c).shift s up v v').val w' ∧ (∀ p, w' p = w p + if v ≤ p ∧ p ≤ v' then Dual.sign up else 0) ∧ ((E.old c).shift s up v v').cost ≤ pr := by
  obtain ⟨a, b⟩ := h.shift s w hs up v v'
  exact ⟨_, a, fun p => by split_ifs <;> simp, b⟩

/-! ### Jumps -/

theorem bump_spec (h : OldGood E bx c C pr J) (p : ℤ) (up : Bool) : ∀ (n : ℕ) {s : σ} {w : ℤ → ℤ}, J s w →
    ∃ w', J (bump E bx c p up n s).val w' ∧ (∀ q, q ≤ (bx c).p1 → w' q = w q + if p ≤ q then n * Dual.sign up else 0) ∧ (bump E bx c p up n s).cost ≤ n * (pr + 1) + 1
  | 0, s, w, hs => ⟨w, hs, fun q _ => by simp, by simp [bump]⟩
  | n + 1, s, w, hs => by
    obtain ⟨w1, h1, e1, c1⟩ := shift_spec h hs up p (bx c).p1
    obtain ⟨w2, h2, e2, c2⟩ := bump_spec h p up n h1
    refine ⟨w2, h2, fun q hq => ?_, ?_⟩
    · rw [e2 q hq, e1 q]
      by_cases k : p ≤ q
      · rw [if_pos k, if_pos ⟨k, hq⟩, if_pos k]; push_cast; ring
      · rw [if_neg k, if_neg fun t => k t.1, if_neg k]; ring
    · have : (bump E bx c p up (n + 1) s).cost = 1 + (((E.old c).shift s up p (bx c).p1).cost + (bump E bx c p up n ((E.old c).shift s up p (bx c).p1).val).cost) := rfl
      rw [this, Nat.succ_mul]; omega

theorem jump_spec (h : OldGood E bx c C pr J) (hs : J s w) (p δ : ℤ) :
    ∃ w', J (jump E bx c p δ s).val w' ∧ (∀ q, q ≤ (bx c).p1 → w' q = w q + if p ≤ q then δ else 0) ∧ (jump E bx c p δ s).cost ≤ δ.natAbs * (pr + 1) + 1 := by
  obtain ⟨w', h1, e, c1⟩ := bump_spec h p (decide (0 ≤ δ)) δ.natAbs hs
  refine ⟨w', h1, fun q hq => ?_, c1⟩
  rw [e q hq]
  have : (δ.natAbs : ℤ) * Dual.sign (decide (0 ≤ δ)) = δ := by
    by_cases k : 0 ≤ δ
    · simp only [k, decide_true, Dual.sign, if_true]; omega
    · simp only [k, decide_false, Dual.sign, Bool.false_eq_true, if_false]; omega
  rw [this]

/-! ### Slides -/

/-- `f` is monotone on `[lo, hi]`, up or down. -/
def Mono (f : ℤ → ℤ) (lo hi : ℤ) : Prop := (∀ i j, lo ≤ i → i ≤ j → j ≤ hi → f i ≤ f j) ∨ ∀ i j, lo ≤ i → i ≤ j → j ≤ hi → f j ≤ f i

theorem Mono.sub {f : ℤ → ℤ} {a b : ℤ} (h : Mono f lo hi) (h1 : lo ≤ a) (h2 : b ≤ hi) : Mono f a b :=
  h.imp (fun h i j a1 a2 a3 => h i j (h1.trans a1) a2 (a3.trans h2)) fun h i j a1 a2 a3 => h i j (h1.trans a1) a2 (a3.trans h2)

theorem slide_spec (h : OldGood E bx c C pr J) {r : ℤ → Steps ℤ} {f : ℤ → ℤ} {κ : ℕ} : ∀ (n : ℕ) {lo hi : ℤ} {s : σ} {w : ℤ → ℤ}, lo ≤ hi → hi - lo ≤ 2 ^ n → Mono f lo hi → (∀ p, lo ≤ p → p ≤ hi → (r p).val = f p ∧ (r p).cost ≤ κ) → J s w →
    ∃ w', J (slide E bx c r (n + 1) lo hi (f lo) (f hi) s).val w' ∧ (∀ q, q ≤ (bx c).p1 → w' q = w q + if q < lo then 0 else if q ≤ hi then f q - f lo else f hi - f lo) ∧
      (slide E bx c r (n + 1) lo hi (f lo) (f hi) s).cost ≤ 1 + (f hi - f lo).natAbs * (n * (κ + 2) + pr + 2) := by
  intro n
  induction n with
  | zero =>
    intro lo hi s w hl hn mono hr hs
    unfold slide
    simp only [val_bind, cost_bind, cost_tick, val_ite, cost_ite, val_pure, cost_pure]
    split_ifs with k1 k2
    · refine ⟨w, hs, fun q _ => ?_, by omega⟩
      split_ifs with a1 a2
      · simp
      · have : f q = f lo := by rcases mono with m | m <;> [have := m lo q le_rfl (by omega) a2; have := m lo q le_rfl (by omega) a2] <;> [have := m q hi (by omega) a2 le_rfl; have := m q hi (by omega) a2 le_rfl] <;> omega
        omega
      · omega
    · obtain ⟨w', g1, g2, g3⟩ := jump_spec h hs hi (f hi - f lo)
      refine ⟨w', g1, fun q hq => ?_, ?_⟩
      · rw [g2 q hq]
        split_ifs with a1 a2 a3 a4 a5 <;> try omega
        · have : q = hi := by omega
          rw [this]
        · have : q = lo := by omega
          rw [this]; omega
      · have := Nat.pos_of_ne_zero (n := (f hi - f lo).natAbs) (by omega)
        simp only [Nat.zero_mul, Nat.zero_add, Nat.mul_add] at g3 ⊢
        omega
    · simp only [pow_zero] at hn; omega
  | succ n ih =>
    intro lo hi s w hl hn mono hr hs
    unfold slide
    simp only [val_bind, cost_bind, cost_tick, val_ite, cost_ite, val_pure, cost_pure]
    split_ifs with k1 k2
    · refine ⟨w, hs, fun q _ => ?_, by omega⟩
      split_ifs with a1 a2
      · simp
      · have : f q = f lo := by rcases mono with m | m <;> [have := m lo q le_rfl (by omega) a2; have := m lo q le_rfl (by omega) a2] <;> [have := m q hi (by omega) a2 le_rfl; have := m q hi (by omega) a2 le_rfl] <;> omega
        omega
      · omega
    · obtain ⟨w', g1, g2, g3⟩ := jump_spec h hs hi (f hi - f lo)
      refine ⟨w', g1, fun q hq => ?_, ?_⟩
      · rw [g2 q hq]
        split_ifs with a1 a2 a3 a4 a5 <;> try omega
        · have : q = hi := by omega
          rw [this]
        · have : q = lo := by omega
          rw [this]; omega
      · have := Nat.pos_of_ne_zero (n := (f hi - f lo).natAbs) (by omega)
        have : (f hi - f lo).natAbs * (pr + 2) ≤ (f hi - f lo).natAbs * ((n + 1) * (κ + 2) + pr + 2) := Nat.mul_le_mul_left _ (by omega)
        simp only [Nat.mul_add] at g3 this ⊢
        omega
    · have m1 : lo ≤ (lo + hi) / 2 := by omega
      have m2 : (lo + hi) / 2 ≤ hi := by omega
      have pw : (2 : ℤ) ^ (n + 1) = 2 * 2 ^ n := by ring
      obtain ⟨r1, r2⟩ := hr _ m1 m2
      rw [r1]
      obtain ⟨w1, g1, g2, g3⟩ := ih m1 (by omega) (mono.sub le_rfl m2) (fun p a b => hr p a (b.trans m2)) hs
      obtain ⟨w2, g4, g5, g6⟩ := ih m2 (by omega) (mono.sub m1 le_rfl) (fun p a b => hr p (m1.trans a) b) g1
      refine ⟨w2, g4, fun q hq => ?_, ?_⟩
      · rw [g5 q hq, g2 q hq]
        split_ifs <;> try omega
        have : q = (lo + hi) / 2 := by omega
        rw [this]; ring
      · have e : (f hi - f lo).natAbs = (f ((lo + hi) / 2) - f lo).natAbs + (f hi - f ((lo + hi) / 2)).natAbs := by
          rcases mono with m | m <;> [have := m _ _ le_rfl m1 m2; have := m _ _ le_rfl m1 m2] <;> [have := m _ _ m1 m2 le_rfl; have := m _ _ m1 m2 le_rfl] <;> omega
        have pos := Nat.pos_of_ne_zero (n := (f hi - f lo).natAbs) (by omega)
        generalize (f ((lo + hi) / 2) - f lo).natAbs = x at *
        generalize (f hi - f ((lo + hi) / 2)).natAbs = y at *
        rw [e]
        have e1 : (x + y) * ((n + 1) * (κ + 2) + pr + 2) = x * (n * (κ + 2) + pr + 2) + y * (n * (κ + 2) + pr + 2) + (x + y) * (κ + 2) := by ring
        have : κ + 2 ≤ (x + y) * (κ + 2) := Nat.le_mul_of_pos_left _ (by omega)
        rw [e1]; omega

end RangeLIS.Curve.High
