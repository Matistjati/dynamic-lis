module

public import RangeLIS.CubeBlock.WaveCost

/-!
# One change passes one strip: the contract

**Proved here:** `waveGood`: the programs of `WaveDefs.lean` satisfy `WaveGood` with the price
`100 · lg² n · (κ + 1)`, from `StripStmt` and `UnitStmt`.

* A change that arrives at `P` (`pass`): `pass_gains`.
* A new point between `P` and `Q` (`edit`): `edit_gains`, for each source with the same look-up. If there are no sources, nothing is known about the
  grid, but then nothing is claimed either, except for the steps; these need only that the moves are distinct.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock

open WaveLIS DirectLIS CubeOuter

namespace K7

open RangeLIS Steps

variable {S : Shelf} {n i : ℕ} {hi : Grid} {z p : Point}

/-- One source after an edit of the strip. -/
theorem edit_gains (h₁ : StripStmt) (h₂ : UnitStmt) (g : S.Good n) {pr : ℤ → ℤ → ℤ → Steps (Option ℤ)} {q : ℤ → Steps ℤ}
    (hq : ∀ t, (q t).val = S.Q t) (hz : z ∈ hi) (hs : S.src[i]? = some p) (fr : S.From i hi) (far : Past S.P z) {mv : List (ℤ × ℤ × ℤ)}
    (hm : IsMoves S.X S.Y S.P S.Q (between S.P S.Q (hi.erase z)) S.Z mv) (hpr : ∀ t a b, IsV S.X S.Y t → S.Best i t a b (pr t a b).val) :
    Gains S.X S.Y S.Q (hi.erase z) hi p (locateS S.X S.Y pr p q (lookS S.Y (bothS mv).val.1 (bothS mv).val.2)).val := by
  obtain ⟨hb, yp, ne⟩ := source_box g hs
  have zb := fr.1.box z hz
  have hzb : InBox S.X S.Y z := ⟨by omega, by omega, by omega, by omega⟩
  rw [← fr.2.1] at hm
  have sc : Scene (strip S.X S.Y S.P S.Q hi z p) S.X S.Y S.Q p pr q :=
    ⟨g.cutQ, strip_regular g.cutP g.cutQ ne fr.1, fun c w hw => live_rows c hw, fun c hc => strip_reach g.cutP g.cutQ g.under hb yp hc,
      fun c a b hc => peak_of_best h₁ g hs fr hc (hpr c a b hc), hq⟩
  refine gains_of sc (edit_leads h₁ h₂ g.cutP g.cutQ g.under fr.1 hz ne fun e c c' => moves_mat hm) fun t ht le => ⟨?_, ?_⟩
  · exact value_score g.cutP g.cutQ g.under fr.1 hb yp ht le fun w hw => high_eq ((mem_live ht).mp hw).1 ht
  · refine value_score g.cutP g.cutQ g.under (erase_grid fr.1 z) hb yp ht le fun w hw => ?_
    have vw := ((mem_live ht).mp hw).1
    rw [low_eq vw ht, score_near g.cutP fr.1 hzb far vw]

theorem eachS_val {X Y : ℤ} {pr : ℕ → ℤ → ℤ → ℤ → Steps (Option ℤ)} {q : ℤ → Steps ℤ} {look : ℤ → Steps Guide} : ∀ (src : List Point) (k : ℕ),
    (eachS X Y pr q look k src).val.length = src.length ∧ ∀ i p, src[i]? = some p →
      (eachS X Y pr q look k src).val[i]? = some (locateS X Y (pr (k + i)) p q look).val := by
  intro src
  induction src with
  | nil => exact fun k => ⟨rfl, fun i p h => by simp at h⟩
  | cons p src ih =>
    intro k
    obtain ⟨a, b⟩ := ih (k + 1)
    simp only [eachS, val_bind, val_pure, List.length_cons]
    refine ⟨by rw [a], fun i p' h => ?_⟩
    cases i with
    | zero =>
      obtain rfl : p = p' := by simpa using h
      rfl
    | succ i =>
      rw [List.getElem?_cons_succ] at h ⊢
      rw [b i p' h, show k + 1 + i = k + (i + 1) by ring]

end K7

open K7 in
def waveGood (h₁ : StripStmt) (h₂ : UnitStmt) : {R // WaveGood waveOps R} := by
  refine ⟨⟨100, 2⟩, ?_⟩
  rintro n κ S pr q lo hi z g hq hz rfl
  have qv := fun t => (hq t).1
  have qc := fun t => (hq t).2
  constructor
  · intro i p a b hs fr _ _ _ near ga hpr
    exact ⟨pass_gains h₁ g qv hz hs fr near ga fun t a b ht => (hpr t a b ht).1, passS_cost g.size.1 qc (fun t a b ht => (hpr t a b ht).2) a b⟩
  · intro mv fr far _ hm hpr
    obtain ⟨len, each⟩ := eachS_val (X := S.X) (Y := S.Y) (pr := pr) (q := q) (look := lookS S.Y (bothS mv).val.1 (bothS mv).val.2) S.src 0
    refine ⟨len, fun i p o hs ho => ?_, editS_cost hm g.size.1 qc fun i t a b hi ht => (hpr i t a b hi ht).2⟩
    have hi := (List.getElem?_eq_some_iff.mp hs).1
    obtain rfl := Option.some.inj ((each i p hs).symm.trans ho)
    rw [Nat.zero_add]
    exact edit_gains h₁ h₂ g qv hz hs (fr i hi) far hm fun t a b ht => (hpr i t a b hi ht).1

end DynLIS.CubeBlock
