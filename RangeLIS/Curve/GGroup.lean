import RangeLIS.Curve.GWeights

/-!
# One group: the group of a call satisfies what H asks (`Group.Ok`)

**Paper:** `thm:ordered-maxima`.

`At`: the layer with the number `c`, with its cell.  `ask_at`: what is known of a request.  `group_ok`: `Group.Ok`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.One

open RangeLIS.BelowHalf.Meet (Shape Mat Rising)
open RangeLIS.Curve.High (mx First Legs low low_rising high_rising sumL)
open RangeLIS.Curve.Pass (Probe)

variable {σ τ : Type} {N : Nums} {V : View σ τ} {G : Stand σ τ} {Φ : Family} {M : Mat} {n k r q miss κ B : ℕ} {L : List Probe} {C : Call σ τ} {t : ℕ} {Ds : List (CellS σ τ)}

/-- The layer `c` of the call is the layer `Y.lay` of the visited cell `D`. -/
structure At (Φ : Family) (V : View σ τ) (G : Stand σ τ) (M : Mat) (C : Call σ τ) (Ds : List (CellS σ τ)) (c : ℕ) (Y : Seen σ τ) (D : CellS σ τ) : Prop where
  at_ : C.A[c]? = some Y
  cell : Ds[Y.cell]? = some D
  mem : D ∈ G.cells
  same : Y.box = D.box
  lay : Y.lay ∈ D.layers
  box : (groupOf Φ G M V C).box c = ⟨D.box.r₁, D.box.r₂, D.box.c₁, D.box.c₂, Y.lay.p₀, Y.lay.p₁, Y.a, Y.e⟩
  leg : (groupOf Φ G M V C).leg c = G.leg Y.lay.name
  num : (groupOf Φ G M V C).cell c = Y.cell

theorem at_of (hc : Called N G Φ n r L C t Ds) {c : ℕ} {Y : Seen σ τ} (h : C.A[c]? = some Y) : ∃ D, At Φ V G M C Ds c Y D := by
  obtain ⟨D, d1, d2, d3⟩ := hc.seen c Y h
  exact ⟨D, h, d1, hc.sub.subset (List.mem_of_getElem? d1), d2, d3, by simp only [groupOf, Call.box, h, d2], by simp only [groupOf, h, Option.elim], by simp only [groupOf, h, Option.elim]⟩

theorem vis_at (hc : Called N G Φ n r L C t Ds) {c : ℕ} (h : c ∈ (groupOf Φ G M V C).vis) : ∃ Y D, At Φ V G M C Ds c Y D := by
  have : c < C.A.size := List.mem_range.1 h
  obtain ⟨D, hD⟩ := at_of (Φ := Φ) (V := V) (M := M) hc (Array.getElem?_eq_getElem this)
  exact ⟨_, D, hD⟩

theorem At.vis {c : ℕ} {Y : Seen σ τ} {D : CellS σ τ} (h : At Φ V G M C Ds c Y D) : c ∈ (groupOf Φ G M V C).vis := by
  have := h.at_
  rw [Array.getElem?_eq_some_iff] at this
  exact List.mem_range.2 this.1

/-- What is known of the request `i`. -/
theorem ask_at (hL : Listed Φ M L) (hc : Called N G Φ n r L C t Ds) {i : ℤ} (h1 : 0 ≤ i) (h2 : i < (groupOf Φ G M V C).b) : C.req i ∈ L ∧ Φ.Asked M (C.req i) ∧ i < L.length := by
  have : i < L.length := by have := hc.size; change i < ((C.J.size : ℕ) : ℤ) at h2; omega
  have := List.mem_of_getElem? (hc.get i h1 this)
  exact ⟨this, hL.asked _ this, by assumption⟩

/-- The requests are in order. -/
theorem ask_up (hL : Listed Φ M L) (hc : Called N G Φ n r L C t Ds) {i i' : ℤ} (h1 : 0 ≤ i) (h : i < i') (h2 : i' < L.length) : (C.req i).i ≤ (C.req i').i ∧ (C.req i).j ≤ (C.req i').j := by
  obtain ⟨_, a⟩ := List.getElem?_eq_some_iff.1 (hc.get i h1 (by omega))
  obtain ⟨_, b⟩ := List.getElem?_eq_some_iff.1 (hc.get i' (by omega) h2)
  rw [← a, ← b]
  exact List.pairwise_iff_getElem.1 hL.order i.toNat i'.toNat (by omega) (by omega) (by omega)

theorem ask_mono (hL : Listed Φ M L) (hc : Called N G Φ n r L C t Ds) {i i' : ℤ} (h1 : 0 ≤ i) (h : i ≤ i') (h2 : i' < L.length) : (C.req i).i ≤ (C.req i').i ∧ (C.req i).j ≤ (C.req i').j := by
  rcases h.lt_or_eq with h | rfl
  · exact ask_up hL hc h1 h h2
  · exact ⟨le_rfl, le_rfl⟩

/-- The box of a cell, in the labels of the group. -/
theorem cell_box (hB : Base N V G Φ M n k r q miss κ B) {D : CellS σ τ} (hD : D ∈ G.cells) : (V.d ≤ D.box.r₁ ∧ D.box.r₁ ≤ D.box.r₂) ∧ (D.box.r₂ ≤ D.box.c₁ ∧ D.box.c₁ ≤ D.box.c₂) ∧ D.box.c₂ ≤ V.e ∧ D.box.r₂ - D.box.r₁ ≤ n := by
  have a := hB.view.cells D hD
  have b := hB.family.small
  have c := hB.ends
  refine ⟨a.1, ⟨a.2.1, a.2.2.1⟩, a.2.2.2, by omega⟩

/-- The inputs at one date have increasing differences on all labels. -/
theorem family_rising (hB : Base N V G Φ M n k r q miss κ B) {F : Mat} (hF : Rising Φ.dom F) (st : ∀ i x, Φ.Name i → Φ.l i ≤ x → x < Φ.e → F i (x + 1) - F i x ≤ Φ.Λ) :
    Rising (full Φ.a Φ.n₁ Φ.d Φ.e) (low Φ.l Φ.Λ F) :=
  low_rising (fun s t h1 h2 h3 => (hB.family.clip s t h1 h2 h3).2.1) hF (fun s x h1 h2 h3 h4 => st s x ⟨h1, h2⟩ h3 h4) fun s h1 h2 => (hB.family.clip s s h1 le_rfl h2).2.2

theorem group_rising (hL : Listed Φ M L) (hc : Called N G Φ n r L C t Ds) {F : Mat} (hF : Rising (full Φ.a Φ.n₁ Φ.d Φ.e) F) : Rising (full 0 ((groupOf Φ G M V C).b - 1) Φ.d Φ.e) fun i x => F (C.req i).i x :=
  rising_full.2 fun s t j k h1 h2 h3 h4 h5 h6 => by
    have a := ask_at hL hc (V := V) h1 (show s < (groupOf Φ G M V C).b by omega)
    have b := ask_at hL hc (V := V) (show 0 ≤ t by omega) (show t < (groupOf Φ G M V C).b by omega)
    exact rising_full.1 hF _ _ j k a.2.1.name.1 (ask_mono hL hc h1 h2 b.2.2).1 b.2.1.name.2 h4 h5 h6

/-- The raw scores at the requested exits, with the steep continuation. -/
theorem raw_rising (hB : Base N V G Φ M n k r q miss κ B) (hL : Listed Φ M L) (hc : Called N G Φ n r L C t Ds) :
    Rising (full 0 ((groupOf Φ G M V C).b - 1) Φ.d Φ.e) fun i x => tail Φ.Λ M x (C.req i).j := by
  have ext : ∀ i, 0 ≤ i → i ≤ (groupOf Φ G M V C).b - 1 → Φ.d ≤ (C.req i).j ∧ (C.req i).j ≤ Φ.e ∧ i < L.length := fun i h1 h2 => by
    have a := ask_at hL hc (V := V) h1 (show i < (groupOf Φ G M V C).b by omega)
    have b := hB.family.clip _ _ a.2.1.name.1 le_rfl a.2.1.name.2
    have := a.2.1.pair
    exact ⟨by omega, this.2, a.2.2⟩
  have := high_rising (a := 0) (b := (groupOf Φ G M V C).b - 1) (c := Φ.d) (d := Φ.e) (u := fun i => (C.req i).j) (Λ := Φ.Λ + 1) (M := fun i x => M x (C.req i).j)
    (fun s t h1 h2 h3 => (ask_mono hL hc h1 h2 (ext t (by omega) h3).2.2).2)
    (fun s t x h1 h2 h3 h4 h5 => by
      have a := ext s h1 (by omega)
      have b := ext t (by omega) h3
      have o := (ask_mono hL hc h1 h2 b.2.2).2
      have := hB.raw x (x + 1) (C.req s).j (C.req t).j ⟨h4, by show x < Φ.e + 1; omega⟩ (by omega) ⟨⟨by show Φ.d ≤ x + 1; omega, by show x + 1 < Φ.e + 1; omega⟩, by show x + 1 ≤ _; omega, by show _ < Φ.e + 1; omega⟩ o (by show _ < Φ.e + 1; omega)
      omega)
    (fun s x h1 h2 h3 h4 => by
      have a := ext s h1 h2
      have := hB.unit x (C.req s).j h3 h4 a.2.1
      have := hB.family.steep
      omega)
  refine rising_full.2 fun s t j k h1 h2 h3 h4 h5 h6 => ?_
  have key := rising_full.1 this s t j k h1 h2 h3 h4 h5 h6
  have e : ∀ i x, High.high (fun i => (C.req i).j) (Φ.Λ + 1) (fun i x => M x (C.req i).j) i x = tail Φ.Λ M x (C.req i).j := fun i x => by
    unfold High.high tail
    by_cases h : (C.req i).j < x
    · rw [if_pos h, if_neg (by omega)]
    · rw [if_neg h, if_pos (by omega)]
  rw [e, e, e, e] at key
  exact key

/-- The least winner of a request in the group. -/
theorem win_iff (hB : Base N V G Φ M n k r q miss κ B) (hL : Listed Φ M L) (hc : Called N G Φ n r L C t Ds) {i x : ℤ} (h1 : 0 ≤ i) (h2 : i < (groupOf Φ G M V C).b) :
    (groupOf Φ G M V C).Win i x ↔ First (Φ.l (C.req i).i) (C.req i).j (Φ.goal M (C.req i).i (C.req i).j) x := by
  have a := (ask_at hL hc h1 h2).2.1
  rw [← goal_first hB.family hB.unit a.name a.pair, ← hB.ends.1, ← hB.ends.2]
  exact Iff.rfl

theorem win_in (hB : Base N V G Φ M n k r q miss κ B) (hL : Listed Φ M L) (hc : Called N G Φ n r L C t Ds) {i x : ℤ} (h1 : 0 ≤ i) (h2 : i < (groupOf Φ G M V C).b) (h : (groupOf Φ G M V C).Win i x) :
    Φ.l (C.req i).i ≤ x ∧ x ≤ (C.req i).j := ((win_iff hB hL hc h1 h2).1 h).1.1

/-- The number of layers with a property. -/
theorem vis_count (hc : Called N G Φ n r L C t Ds) (P : Seen σ τ → Prop) [DecidablePred P] (Q : ℕ → Prop) [DecidablePred Q] (h : ∀ c Y, C.A[c]? = some Y → (Q c ↔ P Y)) :
    ((groupOf Φ G M V C).vis.filter fun c => decide (Q c)).length = C.A.toList.countP fun Y => decide (P Y) := by
  have := range_count P Q (L := C.A.toList) fun c Y hY => h c Y (by simpa using hY)
  rw [Array.length_toList] at this
  exact this

theorem group_ok (hB : Base N V G Φ M n k r q miss κ B) (hL : Listed Φ M L) (hc : Called N G Φ n r L C t Ds) : (groupOf Φ G M V C).Ok t := by
  have hE := hB.ends
  have de : (groupOf Φ G M V C).d = Φ.d ∧ (groupOf Φ G M V C).e = Φ.e := hE
  constructor
  · rw [de.1, de.2]; exact hB.family.small.2.1
  · intro i i' h1 h2 h3
    exact (ask_mono hL hc h1 h2 (ask_at hL hc (V := V) (by omega) h3).2.2).2
  · rw [de.1, de.2]; exact group_rising hL hc (family_rising hB hB.family.way.last fun i x h1 h2 h3 => (hB.family.steps i x h1 h2 h3).2)
  · rw [de.1, de.2]; exact group_rising hL hc (family_rising hB hB.family.way.first fun i x h1 h2 h3 => (hB.family.steps i x h1 h2 h3).1)
  · rw [de.1, de.2]; exact raw_rising hB hL hc
  · intro c h
    obtain ⟨Y, D, a⟩ := vis_at hc h
    obtain ⟨c', -, -, p⟩ := (hB.view.good D a.mem Y.lay a.lay).first.path
    rw [a.box, a.leg]; exact ⟨p.rising.2, p.rising.1⟩
  · intro c h
    obtain ⟨Y, D, a⟩ := vis_at hc h
    obtain ⟨c', -, -, p⟩ := (hB.view.good D a.mem Y.lay a.lay).path
    rw [a.box, a.leg]; exact ⟨p.rising.2, p.rising.1⟩
  · intro i x h1 h2 h
    exact (ask_at hL hc h1 h2).2.1.holds x ((win_iff hB hL hc h1 h2).1 h)
  · intro c h
    obtain ⟨Y, D, a⟩ := vis_at hc h
    have b := cell_box hB a.mem
    rw [a.box]; exact ⟨b.1.1, b.1.2, by show D.box.r₂ ≤ V.e; omega⟩
  · intro c h c' h' e
    obtain ⟨Y, D, a⟩ := vis_at hc h
    obtain ⟨Y', D', a'⟩ := vis_at hc h'
    rw [a.num, a'.num] at e
    have : D = D' := Option.some.inj (a.cell.symm.trans (e ▸ a'.cell))
    rw [a.box, a'.box, this]; exact ⟨rfl, rfl, rfl, rfl⟩
  · intro c h i x p hin p0 p1
    obtain ⟨Y, D, a⟩ := vis_at hc h
    unfold High.Group.In at hin
    rw [a.box] at hin p0 p1
    have b := cell_box hB a.mem
    rw [a.leg]
    have : x ≤ (C.req i).j := by have h1 := hin.2.1; have h2 := hin.2.2.1; change x ≤ D.box.r₂ at h1; change D.box.c₁ ≤ (C.req i).j at h2; omega
    change _ ≤ tail Φ.Λ M x (C.req i).j
    rw [tail_eq this]
    exact hB.view.below D a.mem Y.lay a.lay x _ p ⟨⟨hin.1, hin.2.1⟩, hin.2.2⟩ p0 p1
  · intro c h
    obtain ⟨Y, D, a⟩ := vis_at hc h
    obtain ⟨b1, b2, b3, b4⟩ := hc.range c Y a.at_
    have e : (groupOf Φ G M V C).b = L.length := by show ((C.J.size : ℕ) : ℤ) = _; rw [hc.size]
    rw [a.box, e]
    rw [a.same] at b4
    exact ⟨b1, b2, b3, b4⟩
  · exact List.nodup_range
  · intro i h1 h2
    have a := ask_at hL hc h1 h2
    refine (le_of_eq ?_).trans (hc.incident _ a.1)
    have := vis_count (Φ := Φ) (V := V) (M := M) hc (fun Y => exit (C.req i).j Y.box = true) (fun c => ((groupOf Φ G M V C).box c).a ≤ i ∧ i < ((groupOf Φ G M V C).box c).e) fun c Y hY => by
      obtain ⟨D, b⟩ := at_of (Φ := Φ) (V := V) (M := M) hc hY
      rw [b.box, exit_iff]
      exact (hc.range c Y hY).2.2.2 i h1 a.2.2
    simp only [Bool.decide_eq_true] at this
    convert this using 2

end RangeLIS.Curve.One
