import RangeLIS.Curve.KPickEventDates

/-!
# D4, one event of a high cell: one layer, and the sum over the layers

**Paper:** `lem:high-step`.

| text | here |
|---|---|
| `HitOk`, `AdoptOk` for one environment | `Hits`, `Adopts` |
| an event without an adoption | `layer_hit` |
| an event with the adoption that it completes | `layer_adopt`: `K S H` for one layer, by `p ≤ S² H` |
| the sum over the layers | `sum_step` |
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Ind.Tall

open Steps
open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve.Little (Log)

variable {A : Maker} {Z : Spec A} {W : Truth} {p : Par} {k : ℕ × ℕ} {κ₀ B κ : ℕ} {I : Place} {q : Plot} {L : Layer A} {D S K v : ℕ}

/-- `HitOk` in one environment. -/
def Hits (Z : Spec A) (W : Truth) (p : Par) (k : ℕ × ℕ) (κ₀ B κ : ℕ) (I : Place) (q : Plot) (now : ℕ) : Prop := ∀ (L : Layer A) (T : ℕ → ℕ) (D : ℕ) (v : Ev), q.D < D → D ≤ now → (home I q).own W (D - 1) D = [v] →
  L.Good Z W p k κ₀ B κ I q T (D - 1) → Due T D L.two.log.size → let r := L.hitT q.fx D v
  r.val.Good Z W p k κ₀ B κ I q T D ∧ (r.val.lay = L.lay ∧ r.val.two.log.size = L.two.log.size) ∧ ∀ X, L.Bill Z W p k κ₀ T (D - 1) X → ∃ X', r.val.Bill Z W p k κ₀ T D X' ∧ X + r.cost ≤ X' + κ

/-- `AdoptOk` in one environment, with the constant `K`. -/
def Adopts (Z : Spec A) (W : Truth) (p : Par) (k : ℕ × ℕ) (κ₀ B κ S K : ℕ) (I : Place) (q : Plot) (now : ℕ) : Prop := ∀ (L : Layer A) (T T' : ℕ → ℕ) (D : ℕ), q.D < D → D ≤ now → L.Good Z W p k κ₀ B κ I q T D →
  let m := L.two.log.size
  StrictMono T' → (∀ i ≤ m, T' i = T i) → T' (m + 1) = D → T m < D → ((home I q).own W (T m) D).length = q.per → m + 1 ≤ W.n → let r := L.adoptT q.fx q.dom D
  r.val.Good Z W p k κ₀ B κ I q T' D ∧ (r.val.lay = L.lay ∧ r.val.two.log.size = m + 1) ∧ ∀ X, L.Bill Z W p k κ₀ T D X → ∃ X', r.val.Bill Z W p k κ₀ T' D X' ∧ (X + r.cost) * S ≤ X' * S + K * q.p

/-- The dates of the history are increasing, and the last adoption is past. -/
theorem layer_dates (h : L.Good Z W p k κ₀ B κ I q (tms W I q) D) : StrictMono (tms W I q) ∧ tms W I q L.two.log.size ≤ D := by
  have g := (h.legs true).1
  obtain ⟨ver, l⟩ := g.log
  exact ⟨l.mono, (g.dates.2 _).2 le_rfl⟩

/-- The price of reading the changes of the last version. -/
theorem turned_cost (h : L.Good Z W p k κ₀ B κ I q (tms W I q) D) : L.turnedT.cost ≤ 2 * Log.price₂.1.unit W.n 0 := by
  obtain ⟨v₁, l₁⟩ := (h.legs false).1.log
  obtain ⟨v₂, l₂⟩ := (h.legs true).1.log
  obtain ⟨-, -, ⟨-, a⟩, -⟩ := (Log.price₂.2 Ver W.n).2 L.one.log _ v₁ l₁
  obtain ⟨-, -, ⟨-, b⟩, -⟩ := (Log.price₂.2 Ver W.n).2 L.two.log _ v₂ l₂
  simp only [Layer.turnedT, cost_bind, cost_pure]; omega

section
variable (hD : q.D < D) (hv : D ≤ v) (hn : v ≤ W.es.length) {e : Ev} (he : (home I q).own W (D - 1) D = [e]) (h : L.Good Z W p k κ₀ B κ I q (tms W I q) (D - 1))
include hD hv hn he h

/-- **An event that completes no period.** -/
theorem layer_hit (H : Hits Z W p k κ₀ B κ I q v) (c : (home I q).loc W D < (L.two.log.size + 1) * q.per) : let L' := (L.hitT q.fx D e).val
    L'.Good Z W p k κ₀ B κ I q (tms W I q) D ∧ (L'.lay = L.lay ∧ L'.two.log.size = L.two.log.size) ∧
      ∀ X, L.Bill Z W p k κ₀ (tms W I q) (D - 1) X → ∃ X', L'.Bill Z W p k κ₀ (tms W I q) D X' ∧ X + (L.hitT q.fx D e).cost ≤ X' + κ := by
  obtain ⟨m1, m2⟩ := layer_dates h
  exact H L (tms W I q) D e hD hv he h (due_not hD (hv.trans hn) m1 m2 c)

/-- **An event that completes a period**, with its adoption: it costs `S H`, what the events of the period have put aside. -/
theorem layer_adopt (H : Hits Z W p k κ₀ B κ I q v) (H' : Adopts Z W p k κ₀ B κ S K I q v) (hS : 1 ≤ S) (hp : q.p ≤ S ^ 2 * q.per) (few : L.two.log.size + 1 ≤ W.n) (c : (home I q).loc W D = (L.two.log.size + 1) * q.per) :
    let L₁ := (L.hitT q.fx D e).val; let L' := (L₁.adoptT q.fx q.dom D).val
    L'.Good Z W p k κ₀ B κ I q (tms W I q) D ∧ (L'.lay = L.lay ∧ L'.two.log.size = L.two.log.size + 1) ∧
      ∀ X, L.Bill Z W p k κ₀ (tms W I q) (D - 1) X → ∃ X', L'.Bill Z W p k κ₀ (tms W I q) D X' ∧ X + ((L.hitT q.fx D e).cost + (L₁.adoptT q.fx q.dom D).cost) ≤ X' + (κ + K * S * q.per) := by
  intro L₁ L'
  have hn' := hv.trans hn
  obtain ⟨m1, m2⟩ := layer_dates h
  have w1 := wait_mono m1 (m2.trans (by omega))
  have old : ∀ i ≤ L.two.log.size, wait W I q L.two.log.size i = tms W I q i := fun i hi => if_pos hi
  -- the event, before the adoption
  obtain ⟨a1, ⟨a2, a3⟩, a4⟩ := H L (wait W I q L.two.log.size) D e hD hv he (h.redate w1 old (wait_due m1 m2 (by omega))) (wait_due m1 (m2.trans (Nat.sub_le _ _)) hn')
  -- the adoption
  obtain ⟨o1, o2⟩ := due_past hD hn' m2
  have pay := H' L₁ (wait W I q L.two.log.size) (tms W I q) D hD hv a1 m1 (fun i hi => (old i (hi.trans a3.le)).symm)
    (by rw [a3]; exact due_now hD hn' (by rw [he]; rfl) c) (by rw [a3, old _ le_rfl]; omega) (by rw [a3, old _ le_rfl, o2, c, Nat.add_mul, Nat.one_mul]; omega) (by rw [a3]; exact few)
  obtain ⟨b1, ⟨b2, b3⟩, b4⟩ := pay
  refine ⟨b1, ⟨b2.trans a2, by rw [b3, a3]⟩, fun X hX => ?_⟩
  obtain ⟨X₁, x1, x2⟩ := a4 X (hX.redate h.size old)
  obtain ⟨X', y1, y2⟩ := b4 X₁ x1
  refine ⟨X', y1, ?_⟩
  have y3 : X₁ + (L₁.adoptT q.fx q.dom D).cost ≤ X' + K * S * q.per := by
    refine Nat.le_of_mul_le_mul_right (y2.trans ?_) hS
    have := Nat.mul_le_mul_left K hp
    calc X' * S + K * q.p ≤ X' * S + K * (S ^ 2 * q.per) := by omega
      _ = _ := by ring
  change X + (L.hitT q.fx D e).cost ≤ _ at x2
  omega

end

/-- **The sum over the layers.** -/
theorem sum_step {f : Layer A → Layer A} {g : Layer A → ℕ} {C D' : ℕ} {T T' : ℕ → ℕ} : ∀ {Ls : List (Layer A)} {x : List ℕ},
    (∀ L ∈ Ls, ∀ X, L.Bill Z W p k κ₀ T D X → ∃ X', (f L).Bill Z W p k κ₀ T' D' X' ∧ X + g L ≤ X' + C) → List.Forall₂ (fun L x => L.Bill Z W p k κ₀ T D x) Ls x →
      ∃ x', List.Forall₂ (fun L x => L.Bill Z W p k κ₀ T' D' x) (Ls.map f) x' ∧ x.sum + (Ls.map g).sum ≤ x'.sum + C * Ls.length
  | [], _, _, .nil => ⟨[], .nil, by simp⟩
  | L :: Ls, _, h, .cons (b := X) a b => by
    obtain ⟨X', c1, c2⟩ := h L List.mem_cons_self X a
    obtain ⟨x', d1, d2⟩ := sum_step (fun L' hL' => h L' (List.mem_cons_of_mem _ hL')) b
    refine ⟨X' :: x', .cons c1 d1, ?_⟩
    simp only [List.sum_cons, List.map_cons, List.length_cons, Nat.mul_add, Nat.mul_one]
    omega

end RangeLIS.Curve.Ind.Tall
