module

public import RangeLIS.BelowHalf.PieceAOwn

/-!
# Part 7, the geometry of a small piece: the common invariant, and the three operations as statements

* **`Inv`**: both tables are right, each term has its indices for the points of its span (`Own`), at most `age` own edits old. `Inv.at'`: what the readers give for a term.
  `Inv.shows`: so all scores are read right.
* `geo_of_parts`: together they are `GeoGood`.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Piece

open Steps WaveLIS Store
open DynLIS.CubeOuter (lg Price)
open DynLIS.CubeBlock.K3 (Cheap one_le_lg)

variable {σs σl : Type} {A : Setup} {K : Inner σs σl} {V : Keep σs σl} {PL PS : Price}

/-- **A version of the geometry**, `age` edits after the installation, for the points `Z`. `F`, `F'`: what the two tables hold; `m`: the last place. -/
structure Inv (V : Keep σs σl) (A : Setup) (s : Inst σs σl) (g : Geo σs σl) (Z : List Point) (age : ℕ) : Prop where
  holds : A.q.Holds Z
  tabs : ∃ (m : ℕ) (F : ℤ → Option (TermSt × TermGeo σs σl)) (F' : ℤ → Option (TermGeo σs σl)), lg m + 2 ≤ 30 * lg A.q.n ∧ Table.Is 0 (m : ℤ) s.birth F ∧ Table.Is 0 (m : ℤ) g F' ∧
    ∀ e ∈ s.p.entries, e.id ≤ m ∧ ∃ B, F e.id = some B ∧ Own V A.q e.term e.pts.length (band Z e.term.l e.term.w) age B.1 ((F' e.id).getD B.2)

/-- The numbers of the terms are different. -/
theorem ids_nodup (q : Spot) (Z : List Point) : ((q.part Z).entries.map Entry.id).Nodup := by
  rw [Spot.part, (next_eq q.B q.T q.T _ q.a q.b 0 Z).1]; exact List.nodup_range'

/-- What the readers give for one term. -/
theorem Inv.at' {s : Inst σs σl} {g : Geo σs σl} {Z : List Point} {age : ℕ} (h : Inv V A s g Z age) {e : Entry} (he : e ∈ s.p.entries) : ∃ B G, (s.birth.get e.id).val = some B ∧
    (geoAt s g e.id).val = some G ∧ (s.birth.get e.id).cost ≤ 30 * lg A.q.n ∧ (geoAt s g e.id).cost ≤ 60 * lg A.q.n ∧ Own V A.q e.term e.pts.length (band Z e.term.l e.term.w) age B.1 G := by
  obtain ⟨m, F, F', hm, h1, h2, h3⟩ := h.tabs
  obtain ⟨i, B, hB, hO⟩ := h3 e he
  obtain ⟨⟨a1, a2⟩, -⟩ := (tab_spec (m := m)).2.2 _ _ h1 e.id i
  obtain ⟨⟨b1, b2⟩, -⟩ := (tab_spec (m := m)).2.2 _ _ h2 e.id i
  rw [hB] at a1
  refine ⟨B, _, a1, ?_, a2.trans hm, ?_, hO⟩ <;> simp only [geoAt, val_bind, cost_bind]
  · rw [b1]; cases F' e.id with
    | none => simp [a1]
    | some G => rfl
  · rw [b1]; cases F' e.id with
    | none => simp only [cost_bind, cost_pure]; omega
    | some G => simp only [cost_pure]; omega

/-- **Every version reads the scores of its points.** -/
theorem Inv.shows (H : Imported K V PL PS) (hA : A.Good) {κ κ' : ℕ} (hκ : PL.unit A.q.n 0 + PS.unit A.q.n 0 + 60 * lg A.q.n ≤ κ') {s : Inst σs σl} {g : Geo σs σl} {Z : List Point}
    {age : ℕ} (hs : Laidout K A κ s) (h : Inv V A s g Z age) : Shows K A κ' s g Z := fun e he => by
  obtain ⟨B, G, h1, h2, -, h4, h5⟩ := h.at' he
  refine ⟨h4.trans (by omega), G, h2, fun B' hB' => ?_⟩
  obtain rfl : B = B' := Option.some.inj (h1.symm.trans hB')
  have st := seat_of hA.spot hA.holds (by rw [← hs.part]; exact he)
  obtain ⟨-, B', e1, -, fx⟩ := hs.births e he
  obtain rfl : B = B' := Option.some.inj (h1.symm.trans e1)
  exact own_eyes H hA.spot.scale.1 st.takes (by omega) (rims_of hA.holds st fx) h5

/-! ### The three operations -/

/-- One unit times the square for the words. -/
def BuildGood (K : Inner σs σl) (V : Keep σs σl) (P : Price) : Prop := ∀ (A : Setup) (κ : ℕ), A.Good → P.unit A.q.n A.κ ≤ κ → let r := build K A.q A.I A.Z₀
  Laidout K A κ r.val.1 ∧ Inv V A r.val.1 r.val.2 A.Z₀ 0 ∧ r.cost ≤ A.q.unit P A.κ * (A.Z₀.length + A.q.T)

def RawGood (K : Inner σs σl) (V : Keep σs σl) (P : Price) : Prop := ∀ (A : Setup) (κ : ℕ) (s : Inst σs σl) (g : Geo σs σl) (Z : List Point) (age : ℕ), A.Good → Laidout K A κ s →
  Inv V A s g Z age → Covered A.q A.Z₀ Z → ∀ i j, A.q.a ≤ i → i ≤ j → j ≤ A.q.b → let r := raw K A.q s g i j
    r.val = strip Z A.q.x₀ A.q.x₁ i j ∧ r.cost ≤ A.q.unit P 0 * (A.Z₀.length / A.q.T + 1)

def EditGood (K : Inner σs σl) (V : Keep σs σl) (P : Price) : Prop := ∀ (A : Setup) (κ₀ κ : ℕ) (s : Inst σs σl) (g : Geo σs σl) (Z : List Point) (age : ℕ), A.Good → P.unit A.q.n 0 ≤ κ →
  Laidout K A κ₀ s → Inv V A s g Z age → ∀ z up Z', age < A.q.T → Turns up z Z Z' → A.q.Holds Z' → let r := edit K A.q s g z up
    (Inv V A s r.val.1 Z' (age + 1) ∧ Brings K A κ s r.val.2 up Z Z') ∧ r.cost ≤ A.q.unit P 0 * (A.q.T + A.Z₀.length / A.q.T)

theorem spot_unit_mono (q : Spot) {P Q : Price} {κ κ' : ℕ} (h : P.unit q.n κ ≤ Q.unit q.n κ') : q.unit P κ ≤ q.unit Q κ' := Nat.mul_le_mul_right _ h

/-- **The three parts together.** -/
def geo_of_parts (PL PS P₁ P₂ P₃ : Price) : {P : Price // ∀ {σs σl : Type} (K : Inner σs σl) (V : Keep σs σl), Imported K V PL PS → BuildGood K V P₁ → RawGood K V P₂ → EditGood K V P₃ →
    GeoGood K (Inv V) P} := by
  obtain ⟨P, hP⟩ : Cheap fun n κ => P₁.unit n κ + P₂.unit n 0 + P₃.unit n 0 + (PL.unit n 0 + PS.unit n 0 + 60 * lg n) := by cheap
  have hP' : ∀ n κ, P₁.unit n κ + P₂.unit n 0 + P₃.unit n 0 + (PL.unit n 0 + PS.unit n 0 + 60 * lg n) ≤ P.unit n κ := hP
  refine ⟨P, fun K V H h₁ h₂ h₃ A hA => ?_⟩
  have p := hP' A.q.n A.κ
  obtain ⟨a1, a2, a3⟩ := h₁ A (P.unit A.q.n A.κ) hA (by omega)
  refine ⟨⟨⟨a1, a2⟩, a3.trans (Nat.mul_le_mul_right _ (spot_unit_mono _ (by omega)))⟩, fun s g Z age hs hi => ⟨⟨hi.holds, hi.shows H hA (by omega) hs⟩, fun hc i j h1 h2 h3 => ?_,
    fun z up Z' h1 h2 h3 => ?_⟩⟩
  · obtain ⟨b1, b2⟩ := h₂ A _ s g Z age hA hs hi hc i j h1 h2 h3
    exact ⟨b1, b2.trans (Nat.mul_le_mul_right _ (spot_unit_mono _ (by omega)))⟩
  · obtain ⟨b1, b2⟩ := h₃ A _ (P.unit A.q.n A.κ) s g Z age hA (by omega) hs hi z up Z' h1 h2 h3
    exact ⟨b1, b2.trans (Nat.mul_le_mul_right _ (spot_unit_mono _ (by omega)))⟩

end RangeLIS.BelowHalf.Piece
