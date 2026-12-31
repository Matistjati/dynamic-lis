import RangeLIS.Curve.CInvG

/-!
# The invariant, eighth part: the state at every clock reading

**Paper:** `thm:levels`.

`Logs … mk`: what `LogOk` says of the logs, for the generations `mk`.  `Track m s H`: the state `s` at the clock reading `m` is the table `H` of the lives of all generations so far, with the logs of `m`.  `Track.event`: one more event.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Comp

open Steps
open RangeLIS.PaperText.Below (Ev bits)
open Place (own_split own_self loc_add loc_mono loc_birth date_spec date_le date_mono date_birth)
open WaveLIS (Point)

variable {T : Tools} {A A' : Maker} {W : Truth} {I : Place} {N : Num} {B now K K₂ m : ℕ} {Z : List Point} {mk : ℕ → List Gen}

/-- A height that `g` does not see leaves it in use. -/
theorem Event.unseen {y : ℤ} {s : ℕ} {V V' : List Gen} (h : Event y s V V') {g : Gen} (hg : g ∈ V) (hy : ¬ g.dom.Sees y) : g ∈ V' := by
  induction h with
  | nil => exact hg
  | stay g' _ ih => rcases List.mem_cons.1 hg with rfl | h; exacts [List.mem_cons_self, List.mem_cons_of_mem _ (ih h)]
  | stop g' hs _ _ _ ih => rcases List.mem_cons.1 hg with rfl | h; exacts [absurd hs hy, List.mem_append_right _ (ih h)]

section
variable (T N W I now Z mk)

abbrev fxOf : Fix := ⟨N, W.seed, bits W.n, I⟩
/-- The logs at the clock reading `m`. -/
abbrev logX (m : ℕ) : T.log.St := T.log.at (fxOf W I N) Z (I.dated W I.D₀ now) mk m
/-- The regions born at the clock reading `m`. -/
abbrev plansX (m : ℕ) : List Plan := T.log.plans (fxOf W I N) Z (I.dated W I.D₀ now) mk m
abbrev outX (m : ℕ) : List Gen × List (Gen × List Plan) := T.log.out (fxOf W I N) Z (I.dated W I.D₀ now) mk m
/-- The generations in use at the clock reading `m`. -/
noncomputable abbrev actX (m : ℕ) : List Gen := (logG (T.log.kit (logX T W I N now Z mk m)) W I (I.date W m)).V m

/-- **The logs**, as far as the invariant needs them; `K` for the terms, `K₂` for the logs. -/
structure Logs (K K₂ : ℕ) : Prop where
  first : ∀ q ∈ plansX T W I N now Z mk 0, PlanOk W I N now 0 I.D₀ q
  good : ∀ m ≤ I.loc W now, Named N.S K mk (plansX T W I N now Z mk) m → (logG (T.log.kit (logX T W I N now Z mk m)) W I (I.date W m)).Good K₂
  new : ∀ m ≤ I.loc W now, Named N.S K mk (plansX T W I N now Z mk) m → ∀ g, g ∈ actX T W I N now Z mk m ∧ g.birth = m ↔ g ∈ mk m
  same : ∀ m ≤ I.loc W now, Named N.S K mk (plansX T W I N now Z mk) m → ∀ m' ≤ m, ∀ s ≤ m', (logG (T.log.kit (logX T W I N now Z mk m')) W I (I.date W m')).V s = (logG (T.log.kit (logX T W I N now Z mk m)) W I (I.date W m)).V s
  next : ∀ m ≤ I.loc W now, Named N.S K mk (plansX T W I N now Z mk) m → ∀ v, (I.dated W I.D₀ now)[m]? = some v →
    (outX T W I N now Z mk m).1 = (actX T W I N now Z mk m).filter (fun g => decide (g.dom.Sees v.2.c.2)) ∧ ((outX T W I N now Z mk m).2.map Prod.fst).Sublist (outX T W I N now Z mk m).1 ∧ ∀ q ∈ plansX T W I N now Z mk (m + 1), PlanOk W I N now (m + 1) v.1 q
  close : ∀ m ≤ I.loc W now, Named N.S K mk (plansX T W I N now Z mk) m → ∀ v, (I.dated W I.D₀ now)[m]? = some v → Named N.S K mk (plansX T W I N now Z mk) (m + 1) →
    ∀ g ∈ (outX T W I N now Z mk m).1, g ∈ (outX T W I N now Z mk m).2.map Prod.fst ↔ g ∉ (logG (T.log.kit (logX T W I N now Z mk (m + 1))) W I v.1).V (m + 1)

/-- **The life of one entry until the clock reading `m`**: in use, or closed at the clock reading `c ≤ m`. -/
def LifeTo (m : ℕ) (E : Entry T) : Prop :=
  (E.b.g ∈ actX T W I N now Z mk m ∧ E.shut = none ∧ E.evs = heard E.b.g.dom (I.dated W E.b.D (I.date W m))) ∨
  ∃ c, (E.b.g.birth < c ∧ c ≤ m) ∧ E.b.g ∉ actX T W I N now Z mk m ∧ (∃ X, E.b.g ∈ X ∧ X = (logG (T.log.kit (logX T W I N now Z mk m)) W I (I.date W m)).V (c - 1)) ∧ E.b.g ∉ (logG (T.log.kit (logX T W I N now Z mk m)) W I (I.date W m)).V c ∧
    E.shut = some (I.date W c) ∧ E.evs = heard E.b.g.dom (I.dated W E.b.D (I.date W c))

/-- **The state at the clock reading `m`.** -/
structure Track (K m : ℕ) (s : GroupSt T A A') (H : ℕ → Option (Entry T)) : Prop where
  inv : Inv (fxOf W I N) s H
  flat : Flat s
  clock : s.clock = m
  logs : s.logs = logX T W I N now Z mk m
  all : (bases s).map Base.g = (List.range (m + 1)).flatMap mk
  src : ∀ b ∈ bases s, PlanOk W I N now b.g.birth (I.date W b.g.birth) b.P ∧ b.D = I.date W b.g.birth ∧ b.g.birth ≤ m
  named : Named N.S K mk (plansX T W I N now Z mk) m
  life : ∀ i E, H i = some E → LifeTo T W I N now Z mk m E
end

variable {s : GroupSt T A A'} {H : ℕ → Option (Entry T)}

/-- The entry of a generation in use. -/
theorem Track.entry (h : Track T W I N now Z mk K m s H) (hL : Logs T W I N now Z mk K K₂) (hm : m ≤ I.loc W now) {t : ℕ} (ht : t ≤ m) {g : Gen} (hg : g ∈ (logG (T.log.kit (logX T W I N now Z mk m)) W I (I.date W m)).V t) :
    ∃ E, H g.name = some E ∧ E.b.g = g := by
  have good := hL.good m hm h.named
  have hb := good.birth_le hg
  have nb : ∀ t' ≤ m, Named N.S K mk (plansX T W I N now Z mk) t' := fun t' ht' => by
    have h' := h.named
    have sub : ∃ L, (List.range (m + 1)).flatMap mk = (List.range (t' + 1)).flatMap mk ++ L := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht'
      rw [show t' + k + 1 = (t' + 1) + k by omega, List.range_add, List.flatMap_append]; exact ⟨_, rfl⟩
    obtain ⟨L, hsub⟩ := sub
    have pre : ∀ {α : Type} (f : α → ℕ) (X Y : List α), (X ++ Y).map f = List.range (X ++ Y).length → X.map f = List.range X.length := fun f X Y e => by
      have := congrArg (List.take X.length) e
      rw [List.map_append, List.take_left' (List.length_map ..), List.take_range, List.length_append, min_eq_left (Nat.le_add_right _ _)] at this
      exact this
    refine ⟨fun s hs => h'.fits s (hs.trans ht'), ?_, ?_⟩
    · have a := h'.names; rw [hsub] at a; exact pre _ _ _ a
    · have a := h'.terms; rw [hsub, List.flatMap_append] at a; exact pre _ _ _ a
  have g0 : g ∈ actX T W I N now Z mk g.birth := by
    unfold actX
    rw [hL.same m hm h.named g.birth (hb.trans ht) g.birth le_rfl]
    exact good.since hg le_rfl hb
  have g1 := (hL.new g.birth ((hb.trans ht).trans hm) (nb _ (hb.trans ht)) g).1 ⟨g0, rfl⟩
  have g2 : g ∈ (bases s).map Base.g := by
    rw [h.all]; exact List.mem_flatMap.2 ⟨g.birth, List.mem_range.2 (by omega), g1⟩
  obtain ⟨b, b1, b2⟩ := List.mem_map.1 g2
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 b1
  rw [h.inv.base] at hi
  obtain ⟨E, e1, e2⟩ := Option.map_eq_some_iff.1 hi
  have := (h.inv.ok i E e1).1.1
  rw [e2, b2] at this
  exact ⟨E, by rw [this]; exact e1, by rw [e2, b2]⟩

/-- In use now: the entry is open. -/
theorem LifeTo.isOpen {E : Entry T} (h : LifeTo T W I N now Z mk m E) (hg : E.b.g ∈ actX T W I N now Z mk m) : E.shut = none ∧ E.evs = heard E.b.g.dom (I.dated W E.b.D (I.date W m)) := by
  rcases h with ⟨-, h⟩ | ⟨c, -, h, -⟩
  · exact h
  · exact absurd hg h

/-- The table of names, from the state. -/
theorem names_of (hi : Inv (fxOf W I N) s H) (hf : Flat s) : ((bases s).map Base.g).map Gen.name = List.range ((bases s).map Base.g).length ∧
    (((bases s).map Base.g).flatMap Gen.terms).map Term.name = List.range (((bases s).map Base.g).flatMap Gen.terms).length := by
  constructor
  · refine List.ext_getElem? fun i => ?_
    rw [List.getElem?_map, List.getElem?_map, hi.base, List.length_map, bases_len]
    rcases hE : H i with _ | E
    · have := hi.gens i
      rw [hE] at this
      rw [List.getElem?_eq_none (by rw [List.length_range]; exact Array.getElem?_eq_none_iff.1 this)]; rfl
    · rw [List.getElem?_range (hi.get hE).2]
      exact congrArg some (hi.ok i E hE).1.1
  · have e : ((bases s).map Base.g).flatMap Gen.terms = (bases s).flatMap fun b => b.g.terms := by rw [List.flatMap_map]
    have l := congrArg List.length hf
    rw [List.length_map, List.length_range] at l
    rw [e, l]; exact hf

end RangeLIS.Curve.Ind.Comp
