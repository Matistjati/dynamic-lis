import RangeLIS.Curve.TKitOk
import RangeLIS.Curve.TKitHeights
import RangeLIS.Curve.QRawFinal

/-!
# S2 on T5 for a group of the induction: the program `testProg` and `test_kit`

**Paper:** `thm:two-dates`, `lem:dates`.

`testProg L T s t`: "apply T5 separately to the whole groups": the raw test `gapT` between the readings of the clock at the dates `s ≤ t`, with the services of T5 (`kitServices`) and of the touched terms (`serveT`).
`test_kit`: at most `≲ c` failures for `c` events of the group between the two dates; the notes are those of the group at each date.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind

open Steps
open RangeLIS.BelowHalf.Meet (Shape Mat)
open DynLIS.CubeOuter (Price lg)

/-- **The raw test of a group between the dates `s ≤ t`.** -/
def testProg (L : LogKit) (T : TermKit) (s t : ℕ) (cs : List (Case (Notes ℕ))) : Steps (List Bool) := do
  let u ← L.clock s
  let v ← L.clock t
  gapT (kitServices L T) (serveT T s t) L.heightAt u v cs

/-! ### More generous numbers -/

theorem _root_.RangeLIS.Curve.Tests.dearer {n κ κ' φ φ' p k : ℕ} {f : List Box → Steps (List (Option ℤ))} {R : Box} {D : Mat} (h : Tests n f R D κ φ p k) (h1 : κ ≤ κ') (h2 : φ ≤ φ') : Tests n f R D κ' φ' p k := fun L a b c => by
  obtain ⟨a1, a2, a3⟩ := h L a b c
  exact ⟨a1, a2.trans (Nat.mul_le_mul_right _ h2), a3.trans (Nat.mul_le_mul_right _ h1)⟩

theorem _root_.RangeLIS.Curve.Services.Good.dearer {Q : Services} {G : History} {n κ κ' φ φ' : ℕ} {P : Term → ℕ} (h : Q.Good G n κ φ P) (h1 : κ ≤ κ') (h2 : φ ≤ φ') : Q.Good G n κ' φ' P where
  path s := ⟨(h.path s).1, (h.path s).2.trans (Nat.mul_le_mul_right _ h1)⟩
  stop s t g a b := ⟨(h.stop s t g a b).1, (h.stop s t g a b).2.1, (h.stop s t g a b).2.2.trans h1⟩
  hit s g y a := ⟨(h.hit s g y a).1, (h.hit s g y a).2.trans (Nat.mul_le_mul_right _ h1)⟩
  index g v a b b1 b2 := ⟨(h.index g v a b b1 b2).1, (h.index g v a b b1 b2).2.1, (h.index g v a b b1 b2).2.2.trans h1⟩
  back g v s C a b c d := Tests.dearer (h.back g v s C a b c d) h1 h2
  fwd g s C a b := Tests.dearer (h.fwd g s C a b) h1 h2

theorem _root_.RangeLIS.Curve.Screen.Good.dearer {Q : Screen} {S : Shape} {D : Mat} {κ κ' φ φ' ρ ρ' : ℕ} (h : Q.Good S D κ φ ρ) (h1 : κ ≤ κ') (h2 : φ ≤ φ') (h3 : ρ ≤ ρ') : Q.Good S D κ' φ' ρ' :=
  ⟨fun L a b => ⟨(h.points L a b).1, (h.points L a b).2.trans (Nat.add_le_add (Nat.mul_le_mul_right _ h1) h3)⟩,
    fun L a b => ⟨(h.test L a b).1, (h.test L a b).2.1.trans h2, (h.test L a b).2.2.trans (Nat.add_le_add (Nat.mul_le_mul_right _ h1) h3)⟩⟩

theorem _root_.RangeLIS.Curve.TermOk.dearer {f : Factor} {lay : ℕ → Layer} {κ κ' φ φ' q q' p c : ℕ} {C : Term} : ∀ {z : TermS ℕ}, TermOk f lay κ φ q C p c z → κ ≤ κ' → φ ≤ φ' → q ≤ q' → TermOk f lay κ' φ' q' C p c z
  | .usual _, h, h1, h2, _ => ⟨h.1, h.2.dearer h1 (Nat.mul_le_mul_right _ h2) (Nat.mul_le_mul_right _ h1)⟩
  | .high _, h, h1, h2, h3 => ⟨h.1, ⟨h.2.1.1, h.2.1.2.trans h3⟩, fun l hl => ⟨(h.2.2.1 l hl).1, (h.2.2.1 l hl).2.1.dearer h1 (Nat.mul_le_mul_right _ h2) (Nat.mul_le_mul_right _ h1), (h.2.2.1 l hl).2.2.dearer h1 (Nat.mul_le_mul_right _ h2) (Nat.mul_le_mul_right _ h1)⟩,
      fun s => ⟨(h.2.2.2 s).1, fun a => ⟨((h.2.2.2 s).2 a).1.trans (Nat.mul_le_mul_right _ h1), ((h.2.2.2 s).2 a).2.trans (Nat.mul_le_mul_right _ h1)⟩⟩⟩

variable {B : ℕ} {N : Num} {K : ℕ} {W : Truth} {I : Place} {M : Meaning} {Y : Depth} {T : TermKit} {L : LogKit} {D now w : ℕ} {P₁ P₂ : Price}

/-- What the test knows of the names and the notes of a group. -/
structure Named (W : Truth) (I : Place) (M : Meaning) (Y : Depth) (T : TermKit) (D : ℕ) : Prop where
  small : ∀ s, ∀ g ∈ M.G.V s, ∀ C ∈ g.terms, g.dom.Small → M.PC C = 0
  tags : ∀ s, ∀ g ∈ M.G.V s, ∀ C ∈ g.terms, ∀ g' ∈ M.G.V s, ∀ C' ∈ g'.terms, ∀ γ γ', T.tag C γ = T.tag C' γ' → C = C' ∧ γ = γ'
  note : ∀ t, I.D₀ ≤ t → t ≤ D → ∀ x j a, M.note t x j a → Noted W.Q W I M Y T t x j a

/-- Names of layers have a meaning, at two dates. -/
theorem Named.lay (h : Named W I M Y T D) (r s t : ℕ) : ∃ lay : ℕ → Layer, ∀ g ∈ M.G.V r, ∀ C ∈ g.terms, ∀ (γ : ℕ) (l : StandLayer), (T.stand C)[γ]? = some l → lay (T.tag C γ) = layOf Y C l s t := by
  classical
  have all : ∀ ν : ℕ, ∃ m' : Layer, ∀ g ∈ M.G.V r, ∀ C ∈ g.terms, ∀ (γ : ℕ) (l : StandLayer), (T.stand C)[γ]? = some l → T.tag C γ = ν → m' = layOf Y C l s t := fun ν => by
    by_cases c : ∃ g ∈ M.G.V r, ∃ C ∈ g.terms, ∃ (γ : ℕ) (l : StandLayer), (T.stand C)[γ]? = some l ∧ T.tag C γ = ν
    · obtain ⟨g, hg, C, hC, γ, l, h1, h2⟩ := c
      refine ⟨layOf Y C l s t, fun g' hg' C' hC' γ' l' h1' h2' => ?_⟩
      obtain ⟨rfl, rfl⟩ := h.tags r g hg C hC g' hg' C' hC' γ γ' (h2.trans h2'.symm)
      rw [h1, Option.some.injEq] at h1'
      rw [h1']
    · exact ⟨⟨fun _ _ => False, fun _ _ => False, fun _ _ _ => 0, fun _ _ _ => 0⟩, fun g hg C hC γ l h1 h2 => absurd ⟨g, hg, C, hC, γ, l, h1, h2⟩ c⟩
  choose lay hl using all
  exact ⟨lay, fun g hg C hC γ l h1 => hl _ g hg C hC γ l h1 rfl⟩

/-- **A note of the group is a note for the listed cells.** -/
theorem noted_ok (h : Named W I M Y T D) {s t : ℕ} (h1 : I.D₀ ≤ s) (h2 : s ≤ t) (h3 : t ≤ D) {lay : ℕ → Layer} (hlay : ∀ g ∈ M.G.V (I.loc W s), ∀ C ∈ g.terms, ∀ (γ : ℕ) (l : StandLayer), (T.stand C)[γ]? = some l → lay (T.tag C γ) = layOf Y C l s t)
    {R : RawS ℕ} (hR : ∀ z ∈ R.high, ∃ C, (∃ g ∈ M.G.V (I.loc W s), g ∈ M.G.V (I.loc W t) ∧ C ∈ g.terms) ∧ (serveT T s t C).val = .high z) {b : Bool} {x j : ℤ} {a : Notes ℕ} (ha : M.note (if b then t else s) x j a) : NoteOk R (I.raw W s t) lay W.Q b x j a := by
  have dt : I.D₀ ≤ (if b then t else s) ∧ (if b then t else s) ≤ D := by cases b; exacts [⟨h1, h2.trans h3⟩, ⟨h1.trans h2, h3⟩]
  obtain ⟨n1, n2⟩ := h.note _ dt.1 dt.2 x j a ha
  refine ⟨n1, fun z hz hx => ?_⟩
  obtain ⟨C, ⟨g, g1, g2, hC⟩, e⟩ := hR z hz
  have hi : T.high C = true := by
    by_contra c
    simp only [serveT, val_bind, c, if_false, val_pure, Bool.false_eq_true] at e
    cases e
  have e' : (serveT T s t C).val = .high ⟨C.dom, (layersT (T.tag C) s t 0 (T.stand C)).val, edgesT C.dom (T.stand C) s t⟩ := by simp only [serveT, val_bind, hi, if_true, val_pure]
  rw [e'] at e
  injection e with e
  subst e
  obtain ⟨-, len, get⟩ := layersT_spec (T.tag C) s t (T.stand C) 0
  have gb : g ∈ M.G.V (I.loc W (if b then t else s)) := by cases b; exacts [g1, g2]
  obtain ⟨m1, m2⟩ := n2 g gb C hC hi hx
  constructor
  · intro l hl q hq
    obtain ⟨i, hi', el⟩ := List.getElem_of_mem hl
    have i' : i < (T.stand C).length := len ▸ hi'
    have ge := get i i'
    rw [List.getElem?_eq_getElem hi', Option.some.injEq, el, Nat.zero_add] at ge
    have hn : l.name = T.tag C i := by rw [ge]
    rw [hn] at hq ⊢
    rw [hlay g g1 C hC i _ (List.getElem?_eq_getElem i')]
    have key := m1 i _ (List.getElem?_eq_getElem i') q hq
    have hx' : (C.dom.r₁ ≤ x ∧ x ≤ C.dom.r₂) ∧ C.dom.c₁ ≤ j ∧ j ≤ C.dom.c₂ := hx
    have se : {p | (layOf Y C (T.stand C)[i] s t).Hits (I.raw W s t) b x j p} = {q | ((T.stand C)[i].p₀ ≤ q ∧ q ≤ (T.stand C)[i].p₁) ∧ Y.A C (T.stand C)[i] (if b then t else s) x q + Y.C C (T.stand C)[i] (if b then t else s) q j = I.score W (if b then t else s) x j} := by
      ext p
      exact ⟨fun f => ⟨f.1.1.2, f.2⟩, fun f => ⟨⟨⟨hx'.1, f.1⟩, f.1, hx'.2⟩, f.2⟩⟩
    rw [se]; exact key
  · show 20 * Nat.card {γ : Fin (layersT (T.tag C) s t 0 (T.stand C)).val.length // List.lookup ((layersT (T.tag C) s t 0 (T.stand C)).val.get γ).name a = none} ≤ (layersT (T.tag C) s t 0 (T.stand C)).val.length
    rw [card_get fun l : LegS ℕ => List.lookup l.name a = none]
    have nm : (layersT (T.tag C) s t 0 (T.stand C)).val.map LegS.name = (List.range (T.stand C).length).map (T.tag C) := by
      refine List.ext_getElem (by rw [List.length_map, List.length_map, len, List.length_range]) fun i i1 i2 => ?_
      rw [List.length_map, List.length_range] at i2
      rw [List.length_map] at i1
      have ge := get i i2
      rw [List.getElem?_eq_getElem i1, Option.some.injEq, Nat.zero_add] at ge
      rw [List.getElem_map, List.getElem_map, List.getElem_range, ge]
    have c1 : (layersT (T.tag C) s t 0 (T.stand C)).val.countP (fun l => decide (List.lookup l.name a = none)) = ((layersT (T.tag C) s t 0 (T.stand C)).val.map LegS.name).countP fun ν => decide (List.lookup ν a = none) := by rw [List.countP_map]; rfl
    rw [c1, nm, List.countP_map, len]
    exact m2

end RangeLIS.Curve.Ind
