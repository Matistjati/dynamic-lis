import RangeLIS.PaperText.TLeafGood
import RangeLIS.PaperText.IGeneral
import RangeLIS.PaperText.IText

/-!
# The build of the structure of one level takes `Õ(m+1)` steps (a section of an earlier version of the text, "What a term keeps")

`nest_new` (`TLeafNest.lean`) has the bound `Õ(m+S)` for the same program `nestNew`.  The summand `S` comes only from the contract `Imported` for a short transfer; the program itself is faster: `lem:general` (a) says "can be built in `Õ(m+1)` time", and `lem_general_a_full` proves it.

* `SharpShort`: this bound for the short transfers of a kit; `innerT_sharp`: those of the text have it.
* `mass_one`: "`the spans have Õ(m) points together`", with one more for each term.
* `node_sharp`: one term in `Õ(m_*+1)` steps, for a leaf, a low and a high rectangle.
* **`nest_sharp`**: "So all this is built in `Õ(m+1)` time."
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.PaperText.Below.Trade
open RangeLIS.Steps RangeLIS.BelowHalf RangeLIS.BelowHalf.Store
open WaveLIS (Point Sorted)
open RangeLIS.BelowHalf.Piece (Spot Setup Seat Keep Imported winOf winOf_pts lot_of part_is tab_spec fill_spec fillAll_eq fillAll ids_nodup parts_few fit_lg massC perNode_bound sum_mul build_price sum_add hitC nearC)
open DynLIS.CubeOuter (Price lg)
open DynLIS.CubeBlock.K3 (Cheap)

variable {σs σl τ : Type} {K : BelowHalf.Piece.Inner σs σl} {O : PickOps σl τ} {V : Keep σs σl} {inv : RowInvQ σl τ} {PL PS PB R : Price} {A : Setup} {e : Entry}

/-- "a structure for `T` can be built in `Õ(m+1)` time" (`lem:general` (a)). -/
def SharpShort (K : BelowHalf.Piece.Inner σs σl) (PB : Price) : Prop := ∀ (q : Spot) (w : DynLIS.CubeOuter.Win) (Y : DirectLIS.Grid), Sorted Y → DynLIS.CubeBlock.Small q.n q.x₀ q.x₁ Y → w.k = 0 → DynLIS.CubeBlock.Low q.T w Y q.x₀ q.x₁ →
  ((K.shorts q).build w (w.pts Y q.x₀ q.x₁)).cost ≤ PB.unit q.n 0 * ((w.pts Y q.x₀ q.x₁).length + 1)

theorem innerT_sharp : ∃ PB, SharpShort innerT PB := by
  obtain ⟨_, R, _, good⟩ := short_parts
  obtain ⟨Q, hQ⟩ := DynLIS.CubeBlock.K9.unit_bound R 2 2
  obtain ⟨W, hW⟩ : Cheap fun n κ => Q.unit n κ + 0 := by cheap
  refine ⟨W, fun q w Y h1 h2 h3 h4 => ?_⟩
  have b := (good q.T q.n q.x₀ q.x₁).2.1 w Y h1 h2 h3 h4
  have u : R.unit (DynLIS.CubeBlock.K9.size q.n) 1 + 2 ≤ W.unit q.n 0 := by
    have h1 := hQ q.n; have h2 := hW q.n 0; have h3 := DynLIS.CubeBlock.K3.unit_eq R (DynLIS.CubeBlock.K9.size q.n) 1
    beta_reduce at h2
    omega
  rw [innerT_short]
  refine b.trans ?_
  generalize (w.pts Y q.x₀ q.x₁).length = m at *
  generalize R.unit (DynLIS.CubeBlock.K9.size q.n) 1 = v at *
  calc m + 2 + v * (m + 1) ≤ (v + 2) * (m + 1) := by ring_nf; omega
    _ ≤ _ := Nat.mul_le_mul_right _ u

/-- The points of all terms, and one for each term. -/
theorem mass_one (hA : A.Good) : ((A.q.part A.Z₀).entries.map fun e => e.pts.length + 1).sum ≤ massC A.q.n * (A.Z₀.length + 1) := by
  have hq := hA.spot
  have m := (part_is hq hA.holds).mass_le (Nat.le_add_left 1 _) _ (fit_lg hq)
  rw [hA.holds.band] at m
  have c := (parts_few hA).count
  have Qb := perNode_bound hq.bins.2
  rw [sum_add]
  set N := (A.q.part A.Z₀).entries.length
  set Q := BelowHalf.perNode A.q.B A.q.n
  unfold massC
  set z := A.Z₀.length
  set g := lg A.q.n
  calc _ ≤ Q * (g + 1) * z + ((Q + 1) * (g * z) + 1) := Nat.add_le_add m (by rw [Nat.mul_one]; exact c)
    _ ≤ (Q + 1) * (2 * g + 1) * (z + 1) := by
        have e : (Q + 1) * (2 * g + 1) * (z + 1) = Q * (g + 1) * z + ((Q + 1) * (g * z) + 1) + (g * z + z + 2 * (Q * g) + Q + 2 * g) := by ring
        omega
    _ ≤ _ := by have : Q + 1 ≤ (400 * (g + 1)) ^ 2 + 2 := by omega
                gcongr

/-- The price of one term. -/
def nodeS (PL PS PB R : Price) (n : ℕ) : ℕ := 2 * nodeU PL PS R n + PB.unit n 0

/-- **One term**: `Õ(m_*+1)` steps for a span with `m_*` points.  In a high rectangle `S ≤ Λ ≤ m_*`. -/
theorem node_sharp (H : Imported K V PL PS) (hB : SharpShort K PB) (hO : LayerPick O inv R) (hA : A.Good) (hs : Seat A.q A.Z₀ e) (hx : e.term.kind = .high → e.term.h < e.term.v) :
    (nodeNew K O A.q e).cost ≤ nodeS PL PS PB R A.q.n * ((A.q.ws.length + 1) * (e.pts.length + 1)) := by
  have hq := hA.spot
  by_cases hk : e.term.kind = .high
  · have c := (node_new H hO hA hs hx).2
    change (nodeNew K O A.q e).cost ≤ nodeU PL PS R A.q.n * _ at c
    have big := hs.high hk
    have L1 : A.q.T ≤ e.pts.length := by
      have a : DynLIS.lis (e.pts.map Prod.snd) ≤ e.pts.length := (DynLIS.lis_le_length _).trans (by rw [List.length_map])
      exact ((Nat.le_mul_of_pos_left _ (by have := hq.bins.1; omega)).trans big).trans a
    calc _ ≤ nodeU PL PS R A.q.n * ((A.q.ws.length + 1) * (2 * (e.pts.length + 1))) := c.trans (by gcongr; omega)
      _ = 2 * nodeU PL PS R A.q.n * ((A.q.ws.length + 1) * (e.pts.length + 1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  · have L := lot_of hq hA.holds e.term.l e.term.w
    have wp := winOf_pts hA.holds e.term 0
    rw [← hs.pts] at L wp
    have low : DynLIS.CubeBlock.Low A.q.T (winOf e.term 0) e.pts A.q.x₀ A.q.x₁ := by
      unfold DynLIS.CubeBlock.Low; rw [wp]; have := hs.short hk; simpa [winOf] using this
    have b := hB A.q (winOf e.term 0) e.pts L.sorted L.small rfl low
    rw [wp] at b
    simp only [nodeNew, if_neg (mt Kind.isHigh_iff.1 hk), cost_bind, cost_pure]
    exact b.trans (Nat.mul_le_mul (Nat.le_add_left _ _) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))

/-- The price of the build without the square for the number of layers. -/
def nestS (PL PS PB R : Price) (n : ℕ) : ℕ :=
  (8 * ((400 * (lg n + 1)) ^ 2 + 1) + 60 * lg n) * (3 * lg n + 2) + nodeS PL PS PB R n * massC n + (30 * lg n + 5) * (((400 * (lg n + 1)) ^ 2 + 1 + 1) * lg n + 1) + 60 * lg n + 2

/-- **"So all this is built in `Õ(m+1)` time."** -/
theorem nest_sharp (H : Imported K V PL PS) (hB : SharpShort K PB) (hO : LayerPick O inv R) (hA : A.Good) :
    (nestNew K O A.q A.Z₀).cost ≤ nestS PL PS PB R A.q.n * (A.q.ws.length + 1) ^ 2 * (A.Z₀.length + 1) := by
  have hq := hA.spot
  have few := parts_few hA
  obtain ⟨n1, n2⟩ := next_eq A.q.B A.q.T A.q.T ((A.q.b - A.q.a).toNat + 1) A.q.a A.q.b 0 A.Z₀
  have cost := partS_cost (P := A.q.T) hq.bins.1 hq.scale.1 hA.holds.sorted (fun z hz => (hA.holds.inside z hz).1) hA.holds.size ((A.q.b - A.q.a).toNat + 1) A.q.a A.q.b 0 _ hq.heights.2.1
    (Nat.lt_succ_self _) (fit_lg hq)
  rw [hA.holds.band] at cost
  change _ ≤ BelowHalf.nodeCost A.q.B A.q.n * (2 * (A.q.part A.Z₀).splits + 1 + (lg A.q.n + 1) * A.Z₀.length) at cost
  change (A.q.part A.Z₀).entries.map Entry.id = List.range' 0 (A.q.part A.Z₀).entries.length at n1
  change _ = 0 + (A.q.part A.Z₀).entries.length at n2
  rw [Nat.zero_add] at n2
  have ids : ∀ e ∈ (A.q.part A.Z₀).entries, e.id ≤ (A.q.part A.Z₀).entries.length := fun e he => by
    have := List.mem_map_of_mem (f := Entry.id) he
    rw [n1, List.mem_range'_1] at this; omega
  have one := fun e (he : e ∈ (A.q.part A.Z₀).entries) => node_sharp (e := e) H hB hO hA (nest_seat hA he).1 (nest_seat hA he).2
  obtain ⟨t1, t2, -⟩ := tab_spec (α := NodeQ σs σl τ) (m := (A.q.part A.Z₀).entries.length)
  obtain ⟨F, f1, f2, -, f4⟩ := fill_spec (nodeNew K O A.q) (A.q.part A.Z₀).entries _ _ t1 ids (ids_nodup _ _)
  obtain ⟨g1, g2⟩ := fillAll_eq (nodeNew K O A.q) (A.q.part A.Z₀) (Table.start 0 ((A.q.part A.Z₀).entries.length : ℤ)).val
  have runC : (nestNew K O A.q A.Z₀).cost = (partS A.q.B A.q.T A.q.T ((A.q.b - A.q.a).toNat + 1) A.q.a A.q.b 0 A.Z₀).cost + ((Table.start (α := NodeQ σs σl τ) 0 ((A.q.part A.Z₀).entries.length : ℤ)).cost +
      (fillAll (nodeNew K O A.q) (A.q.part A.Z₀) (Table.start 0 ((A.q.part A.Z₀).entries.length : ℤ)).val).cost) := by
    simp only [nestNew, cost_bind, cost_pure, Nat.add_zero, n2]; rfl
  have sum := sum_mul (fun e => (nodeNew K O A.q e).cost) (fun e => e.pts.length + 1) (nodeS PL PS PB R A.q.n * (A.q.ws.length + 1)) (A.q.part A.Z₀).entries fun e he => by
    rw [Nat.mul_assoc]; exact one e he
  have sum := sum.trans (Nat.mul_le_mul_left _ (mass_one hA))
  have big := build_price (g := lg A.q.n) (Q := (400 * (lg A.q.n + 1)) ^ 2 + 1) (N := (A.q.part A.Z₀).entries.length) (C := 8 * ((400 * (lg A.q.n + 1)) ^ 2 + 1) + 60 * lg A.q.n) (tN := 0)
    (M := massC A.q.n) (p := (A.q.part A.Z₀).splits) (z := A.Z₀.length) (x := A.Z₀.length + 1) (U := nodeS PL PS PB R A.q.n) (tF := (fillAll (nodeNew K O A.q) (A.q.part A.Z₀) (Table.start 0 ((A.q.part A.Z₀).entries.length : ℤ)).val).cost)
    (by omega) (Nat.le_add_right _ _) (Eq.refl (A.q.ws.length + 1)) few.splits
    (few.count.trans (by have := perNode_bound hq.bins.2; gcongr)) few.deep (cost.trans (by unfold BelowHalf.nodeCost; have := perNode_bound hq.bins.2; gcongr)) (by omega) (le_refl (nestS PL PS PB R A.q.n))
  rw [runC]
  omega

/-- **One price for the build, an event and a query.** -/
theorem nestS_price (PL PS PB R : Price) : ∃ P : Price, ∀ n, nestS PL PS PB R n ≤ P.unit n 0 ∧ nestEditU PL PS R n ≤ P.unit n 0 ∧ nestAskU PL PS R n ≤ P.unit n 0 := by
  obtain ⟨P, hP⟩ : Cheap fun n _ => nestS PL PS PB R n + nestEditU PL PS R n + nestAskU PL PS R n := by
    unfold nestS nestEditU nestAskU nodeE nodeS nodeU pickU massC hitC nearC
    cheap
  exact ⟨P, fun n => by have := hP n 0; beta_reduce at this; omega⟩

end RangeLIS.PaperText.Below.Trade
