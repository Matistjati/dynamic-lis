import RangeLIS.Curve.DoorGood
import RangeLIS.Curve.CStep

/-!
# E1: the part of the door, and how a step comes to use the program

**Paper:** `lem:query`, `lem:assignments`.

* **`door_part_k`**: for every step that uses `doorT`, `DoorPartK` follows from `NearPart`.  `DoorPartK` is `DoorPart` with the additive price `K P_C` in place of `P_C`.
* `NearPart`: what is owed, E2 at the small high cells; the owner of `SmallTool.near` proves it.
* `near_of_layers`, `near_of_clause`: the two ways to it.  Layer by layer, for the legs of the interface; or from `Few.Clause`, which `Few.in_history` gives for every small generation.
* `doorTool`, `doors_compose`: the tool for the composition.
* `points_gap`: the price of `DoorPart` itself does not follow from the prices of the terms.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind

open Steps
open RangeLIS.PaperText.Below (bits)

variable (B : ℕ) {Φ : Step} (Ψ : Sense Φ)

/-- **E2, for the step** (open; from `Few.in_history` for the program of the small triangles). -/
def NearPart (E : Doors Φ) : Prop := FromFacts B Φ Ψ (fun N K _ _ Z Z' W r => Body Ψ N K Z Z' W r) fun N K _ _ Z Z' W r => NearGoal E Ψ N K Z Z' W r

/-- **E1, E2** with the prices that the terms offer. -/
def DoorPartK : Prop := FromFacts B Φ Ψ (fun N K _ _ Z Z' W r => Body Ψ N K Z Z' W r) fun N K _ _ Z Z' W r => DoorGoalK Ψ N K Z Z' W r

theorem Big.less {B b b' : ℕ} {p : Par} {st : Stage} {κ₀ K K' : ℕ} (h : Big B b p st κ₀ K K') (hb : b' ≤ b) : Big B b' p st κ₀ K K' := by
  have hL := one_le_bits p.n
  have le : (2 * bits p.n) ^ b' ≤ (2 * bits p.n) ^ b := Nat.pow_le_pow_right (by omega) hb
  have hK : 1 ≤ K := (Nat.one_le_pow _ _ (by omega)).trans (h.read.1.trans h.read.2)
  have hp := h.par
  have hs := h.place
  have hn := hs.num
  exact ⟨⟨hp.one, le.trans hp.big, (Nat.mul_le_mul_right _ le).trans hp.last, fun i hi => (Nat.mul_le_mul_right _ le).trans (hp.step i hi), (Nat.mul_le_mul_right _ le).trans hp.first, hp.root, hp.grid, hp.near⟩, h.deep,
    ⟨⟨hn.same, hn.one, le.trans hn.bins, hn.roles, ⟨(Nat.mul_le_mul_right _ le).trans hn.wide.1, (Nat.mul_le_mul_right _ le).trans hn.wide.2.1, (Nat.mul_le_mul_right _ le).trans hn.wide.2.2⟩,
      (Nat.mul_le_mul_right _ le).trans hn.adopt, hn.high, hn.save, hn.low, hn.few⟩, hs.high, hs.low⟩, ⟨le.trans h.read.1, h.read.2⟩, (Nat.mul_le_mul le (Nat.pow_le_pow_right hK hb)).trans h.up⟩

/-- **The door of every step that uses the program.** -/
theorem door_part_k (E : Doors Φ) (hn : NearPart B Ψ E) : DoorPartK B Ψ := by
  obtain ⟨b, hb⟩ := hn
  refine ⟨b + 7, fun p st κ₀ K K' A A' Z Z' W r hB hs h => ?_⟩
  have hL := one_le_bits p.n
  have hK : 1 ≤ K := (Nat.one_le_pow _ _ (by omega)).trans (hB.read.1.trans hB.read.2)
  refine door_good E h (hb p st κ₀ K K' A A' Z Z' W r (hB.less (Nat.le_add_right _ _)) hs h) hK ?_
  rw [hs.truth.2]
  have a1 : (K + 1) ^ 2 ≤ 4 * K ^ 7 := by
    calc (K + 1) ^ 2 ≤ (2 * K) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = 4 * K ^ 2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hK (by norm_num))
  have a2 : 80 * bits p.n ≤ (2 * bits p.n) ^ 7 := by
    calc 80 * bits p.n ≤ 128 * bits p.n ^ 7 := Nat.mul_le_mul (by norm_num) (Nat.le_self_pow (by norm_num) _)
      _ = _ := by ring
  calc 20 * (K + 1) ^ 2 * bits p.n ≤ 20 * (4 * K ^ 7) * bits p.n := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ a1)
    _ = 80 * bits p.n * K ^ 7 := by ring
    _ ≤ (2 * bits p.n) ^ 7 * K ^ 7 := Nat.mul_le_mul_right _ a2
    _ ≤ (2 * bits p.n) ^ (b + 7) * K ^ (b + 7) := Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega)) (Nat.pow_le_pow_right hK (by omega))
    _ ≤ K' := hB.up

/-! ### Two ways to E2 -/

section Ways

variable {Ψ} {E : Doors Φ} {N : Num} {K K' : ℕ} {A A' : Maker} {Z : Spec A} {Z' : Spec A'} {W : Truth} {r : Script (Φ.make N A A')}

/-- **Layer by layer**, for the legs and the heights of the interface; that some layer attains the score is known from B3 (`Standing.cover`). -/
theorem near_of_layers (h : Body Ψ N K Z Z' W r) (hn : ∀ k D, r.Upto k D → ∀ t, r.I.D₀ ≤ t → t ≤ D → ∀ g ∈ (Ψ.m N Z Z' W r).G.V (r.I.loc W t), g.dom.Small → ∀ C ∈ g.terms, (r.kit W k).high C = true →
    ∀ x j, C.dom.Owns x j → ∀ (γ : ℕ) (l : StandLayer), ((r.kit W k).stand C)[γ]? = some l → let Y := Ψ.depth N Z Z' W r k; let o := E.near (r.play W.seed k) C t γ x j
    Rates.Largest (fun p => (l.p₀ ≤ p ∧ p ≤ l.p₁) ∧ x ≤ Y.ht C l p ∧ Y.ht C l p ≤ j) (fun p => Y.A C l t x p + Y.C C l t p j) o.val ∧ o.cost ≤ K' * (1 + N.q)) : NearGoal E Ψ N K' Z Z' W r := by
  intro k D hk t h1 h2 g hg sm C hC hi x j ho
  have H := (h.small.1.1 k D hk) _ (Place.loc_mono h1 h2) g hg C hC sm
  rw [if_pos hi] at H
  refine ⟨_, _, _, layered H (serving h.frame.good h1 h2 hg) ho.1, fun γ hγ => ?_⟩
  obtain ⟨l, hl⟩ := layer_of hγ
  obtain ⟨a, b⟩ := hn k D hk t h1 h2 g hg sm C hC hi x j ho γ l hl
  refine ⟨?_, b⟩
  simp only [legA, legC, hl, Option.map_some, Option.getD_some]
  exact a.congr fun p => ((marks_spec H hl x j).2.1 p).symm

/-- **From the clause**: `u` is its unit; its layers are numbered as those of the interface. -/
theorem near_of_clause {u : ℕ} (hu : u ≤ K') (hn : ∀ k D, r.Upto k D → ∀ t, r.I.D₀ ≤ t → t ≤ D → ∀ g ∈ (Ψ.m N Z Z' W r).G.V (r.I.loc W t), g.dom.Small → ∀ C ∈ g.terms, (r.kit W k).high C = true →
    ∀ x j, C.dom.Owns x j → ∃ ls : Steps (List ℕ), ls.val = List.range ((r.kit W k).stand C).length ∧ Few.Clause ls (fun γ => E.near (r.play W.seed k) C t γ x j) x j (r.I.score W t x j) u N.q) : NearGoal E Ψ N K' Z Z' W r := by
  intro k D hk t h1 h2 g hg sm C hC hi x j ho
  obtain ⟨ls, e, -, -, ps, A₁, B₁, a, b⟩ := hn k D hk t h1 h2 g hg sm C hC hi x j ho
  rw [e] at a b
  exact ⟨ps, A₁, B₁, a, fun γ hγ => ⟨(b γ hγ).1, (b γ hγ).2.trans (Nat.mul_le_mul_right _ hu)⟩⟩

end Ways

/-! ### The tool -/

/-- **The door for the composition.**  The kind of a term is read from its generation, so `few` is not asked. -/
def doorTool : DoorTool := ⟨fun _ L T _ near t => doorT L T near t⟩

/-- The composed step uses the program. -/
def doors_compose (T : Tools) (B : ℕ) (h : T.door = doorTool) : Doors (Comp.compose T B) where
  near s := Comp.GroupSt.near s
  door s t := by
    show T.door.door _ _ _ _ _ t = _
    rw [h]; rfl

/-! ### The price of `DoorPart` -/

/-- **A price `κ (1 + b) + K P` is not a price `K' (1 + b) + P`**, whatever `K'` is: `FlatTerm.values` gives the first, `Rates.Door.Good` in `DoorGoal` asks for the second at the same program. -/
theorem points_gap (K K' : ℕ) (hK : 2 ≤ K) : ∃ (P : ℕ) (f : List (ℤ × ℤ) → Steps (List ℤ)), Rates.Points f (fun _ _ => 0) (fun _ _ => True) K (K * P) ∧ ¬ Rates.Points f (fun _ _ => 0) (fun _ _ => True) K' P := by
  refine ⟨K' + 1, fun L => ⟨L.map fun _ => 0, K * (K' + 1)⟩, fun L _ _ => ⟨rfl, Nat.le_add_left _ _⟩, fun h => ?_⟩
  have := (h [] List.Pairwise.nil fun x hx => by cases hx).2
  have e : (⟨([] : List (ℤ × ℤ)).map fun _ => (0 : ℤ), K * (K' + 1)⟩ : Steps (List ℤ)).cost = K * (K' + 1) := rfl
  rw [e] at this
  have : 2 * (K' + 1) ≤ K * (K' + 1) := Nat.mul_le_mul_right _ hK
  simp only [List.length_nil] at *
  omega

end RangeLIS.Curve.Ind
