import RangeLIS.Curve.KPickLayers
import RangeLIS.Curve.THClose
import RangeLIS.Curve.IInduct

/-!
# D4, one high cell: the simple facts

**Paper:** `lem:high-step`.

* **`geoOk`**: the points and the pivots, as `HighTerm.geo` asks for them.
* `adopt_date`: the adoption dates as the programs give them are those of the history.
* **`deepOk`**: what `depthOf` reads off the programs is the truth.
* **`Tall.sameOk`**: what stays the same in later states, for `Frame.same`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RangeLIS.Curve.Ind.Tall

open WaveLIS (Point Sorted score)
open RangeLIS.PaperText.Below (bits)
open RangeLIS.BelowHalf.Sel (Marks)
open RangeLIS.Curve.Little (Log Lay)
open Comp

variable {A : Maker} {Z : Spec A} {W : Truth} {p : Par} {k : ℕ × ℕ} {κ₀ B b κ : ℕ} {I : Place} {q : Plot} {N : Num} {c : Cell A} {L : Layer A} {D v γ : ℕ}

/-! ### The programs of the kit -/

theorem mark_val (h : c.lays[γ]? = some L) (x : ℤ) : ((kit A).mark c γ x).val = L.lay.pt x ∧ ((kit A).mark c γ x).cost ≤ c.lays.length + 2 := by
  obtain ⟨a, b⟩ := Little.nth_spec c.lays γ
  simp only [kit, Steps.val_bind, Steps.cost_bind, Steps.val_pure, Steps.cost_pure, Steps.cost_tick, Steps.val_tick, a, h, Option.map_some, Option.getD_some]
  exact ⟨rfl, by omega⟩

theorem slope_eq (hs : Site W I N q v) : slope q.fx = 4 * W.n + 4 := by rw [hs.fix]; rfl

/-- Pivots in a list are pivots by number. -/
theorem pt_get (l : Lay) {x : ℤ} (h0 : 0 ≤ x) (h1 : x ≤ l.last) : ∃ h : x.toNat < l.ps.toList.length, l.pt x = l.ps.toList[x.toNat] := by
  have h : x.toNat < l.ps.size := by unfold Lay.last at h1; omega
  refine ⟨by rwa [Array.length_toList], ?_⟩
  unfold Lay.pt
  simp [Array.getD_eq_getD_getElem?, h]

theorem lay_rise {a₁ b₁ : ℤ} {z : Box} {n : ℕ} (h : LayGood L.lay a₁ b₁ z n) {x y : ℤ} (h0 : 0 ≤ x) (h1 : x < y) (h2 : y ≤ L.lay.last) : (L.lay.pt y).1 < (L.lay.pt x).1 ∧ (L.lay.pt x).2 < (L.lay.pt y).2 := by
  obtain ⟨i, e⟩ := pt_get L.lay h0 (h1.le.trans h2)
  obtain ⟨j, e'⟩ := pt_get L.lay (h0.trans h1.le) h2
  rw [e, e']
  exact List.pairwise_iff_getElem.1 h.strict _ _ i j (by omega)

theorem lay_marks {a₁ b₁ : ℤ} {z : Box} {n : ℕ} (h : LayGood L.lay a₁ b₁ z n) : Marks a₁ b₁ 0 L.lay.last L.lay.pt := by
  refine ⟨fun x h0 h1 => ?_, fun x y hx hy hxy => ?_⟩
  · obtain ⟨i, e⟩ := pt_get L.lay h0 h1
    rw [e]; exact (h.inside _ (List.getElem_mem i)).1
  · rcases hxy.eq_or_lt with rfl | l
    · exact ⟨le_rfl, le_rfl⟩
    · have := lay_rise h hx.1 l hy.2; exact ⟨this.1.le, this.2.le⟩

/-- **`HighTerm.geo`**, the pivots and the points. -/
theorem geoOk (B : ℕ) : GeoOk B := by
  refine ⟨0, fun e _ => ?_⟩
  obtain ⟨b, walk⟩ := walk_paid B e
  refine ⟨b, fun p st k κ₀ K K₁ K' A Z W I q now E c G => ?_⟩
  have hW := E.truth.1
  have walk := walk p st k κ₀ K K₁ K' A Z W I q now E c _ _ G
  have up : small W e ≤ K' := by omega
  refine ⟨fun t h1 h2 => ?_, fun γ L hL => ?_⟩
  · obtain ⟨e1, e2⟩ := G.points t h1 h2
    obtain ⟨a, -, m⟩ := row_spec hW I q t
    rw [e1]
    exact ⟨m, a, e2.trans (Nat.mul_le_mul_right _ up)⟩
  · have g := (G.each L (List.mem_of_getElem? hL)).lay
    have mk : (fun x => ((kit A).mark c γ x).val) = L.lay.pt := funext fun x => (mark_val hL x).1
    refine ⟨by rw [mk]; exact lay_marks g, fun x h0 h1 => ?_⟩
    simp only [(mark_val hL _).1]
    refine ⟨(mark_val hL x).2.trans (by omega), ?_, fun l => (lay_rise g h0 (by omega) l).2⟩
    obtain ⟨i, e⟩ := pt_get L.lay h0 h1
    rw [e]; exact (g.inside _ (List.getElem_mem i)).2

/-! ### The adoption dates -/

/-- The versions of a layer, with their dates, and the dates that have come. -/
theorem lay_log {T : ℕ → ℕ} (h : L.Good Z W p k κ₀ B κ I q T D) (two : Bool) : (∃ ver, (L.side two).log.Is W.n T ver) ∧ T 0 = q.D ∧ D ≤ W.es.length ∧ ∀ i, T i ≤ D ↔ i ≤ (L.side two).log.size := by
  have g := (h.legs two).1
  refine ⟨g.log, ?_, g.place.2.2, g.dates.2⟩
  rw [g.dates.1]
  cases two
  · exact congrArg Place.D₀ h.linked.one.1
  · exact congrArg Place.D₀ h.linked.two.1

/-- **The dates that the programs give**: those of the history until the last adoption, and numbers above the file after it. -/
theorem adopt_date {T : ℕ → ℕ} (h : L.Good Z W p k κ₀ B κ I q T D) (fx : Fix) (γ i : ℕ) :
    adoptAt (L.stand fx γ) W.es.length i = if i ≤ L.one.log.size then T i else W.es.length + (i - L.one.log.size) := by
  obtain ⟨⟨ver, l⟩, -, hE, hd⟩ := lay_log h false
  change L.one.log.Is W.n T ver at l
  change ∀ i, T i ≤ D ↔ i ≤ L.one.log.size at hd
  obtain ⟨-, get, -, find, -⟩ := (Log.price₂.2 Ver W.n).2 L.one.log T ver l
  have fs : (L.one.log.find W.es.length).val = L.one.log.size := by
    rw [(find W.es.length (((hd 0).2 (Nat.zero_le _)).trans hE)).1.2]
    exact le_antisymm (Nat.findGreatest_le _) (Nat.le_findGreatest le_rfl (((hd _).2 le_rfl).trans hE))
  have fs' : ((L.stand fx γ).A.find W.es.length).val = L.one.log.size := fs
  unfold adoptAt
  simp only [fs']
  split_ifs with hi
  · show (do let v ← L.one.log.get i; return (v.map Prod.fst).getD 0 : Steps ℕ).val = T i
    simp only [Steps.val_bind, Steps.val_pure, (get i hi).1, Option.map_some, Option.getD_some]
  · rfl

/-- The two kinds of dates agree at all dates until the present one. -/
theorem adopt_same {T : ℕ → ℕ} (h : L.Good Z W p k κ₀ B κ I q T D) (fx : Fix) (γ i : ℕ) :
    (adoptAt (L.stand fx γ) W.es.length i ≤ D ↔ T i ≤ D) ∧ (T i ≤ D → adoptAt (L.stand fx γ) W.es.length i = T i) := by
  obtain ⟨-, -, hE, hd⟩ := lay_log h false
  change ∀ i, T i ≤ D ↔ i ≤ L.one.log.size at hd
  rw [adopt_date h, hd]
  split_ifs with hi
  · exact ⟨iff_of_true ((hd i).2 hi) hi, fun _ => rfl⟩
  · exact ⟨iff_of_false (by omega) hi, fun h => absurd h hi⟩

/-! ### The meaning of the programs -/

/-- **What `depthOf` reads off the programs is the truth.** -/
theorem deepOk (B : ℕ) : DeepOk B := by
  refine ⟨0, fun e _ => ⟨e, fun p st k κ₀ K K₁ K' A Z W I q now E c G C γ L hL => ?_⟩⟩
  have hs := E.site
  have g := G.each L (List.mem_of_getElem? hL)
  have mk : (fun x => ((kit A).mark c γ x).val) = L.lay.pt := funext fun x => (mark_val hL x).1
  refine ⟨fun t h1 h2 => ?_, fun x => ?_, fun i => adopt_same g q.fx γ i⟩
  · have e1 : ((kit A).pts c t).val = row W I q t := (G.points t h1 h2).1
    constructor
    · show legFirst ((kit A).pts c t).val I.a (fun x => ((kit A).mark c γ x).val) (4 * W.n + 4) = legFirst (row W I q t) I.a L.lay.pt (slope q.fx)
      rw [e1, mk, slope_eq hs]
    · show legSecond ((kit A).pts c t).val I.b (fun x => ((kit A).mark c γ x).val) (4 * W.n + 4) = legSecond (row W I q t) I.b L.lay.pt (slope q.fx)
      rw [e1, mk, slope_eq hs]
  · show ((kit A).mark c γ x).val.2 = L.lay.ht x
    rw [(mark_val hL x).1]; rfl

/-! ### Later states -/

/-- **For `Frame.same`.** -/
theorem sameOk (B : ℕ) : SameOk B := by
  refine ⟨0, fun e _ => ⟨e, fun p st k κ₀ K K₁ K' A Z W I q now E c c' u C hu G G' => ?_⟩⟩
  have ps : c'.lays.map (fun L => L.lay.ps.toList) = c.lays.map fun L => L.lay.ps.toList := G'.lays.trans G.lays.symm
  have len : c'.lays.length = c.lays.length := by have := congrArg List.length ps; rwa [List.length_map, List.length_map] at this
  have at_ : ∀ {γ : ℕ} {L L' : Layer A}, c.lays[γ]? = some L → c'.lays[γ]? = some L' → L'.lay.ps = L.lay.ps := fun {γ L L'} h h' => by
    have := congrArg (fun l : List (List Point) => l[γ]?) ps
    simp only [List.getElem?_map, h, h', Option.map_some, Option.some_inj] at this
    exact Array.toList_inj.1 this
  have st : ∀ (c : Cell A) (γ : ℕ), ((kit A).stand c)[γ]? = c.lays[γ]?.map fun L => L.stand c.fx γ := fun c γ => List.getElem?_mapIdx
  constructor
  · show ((kit A).stand c').map _ = ((kit A).stand c).map _
    refine List.ext_getElem? fun γ => ?_
    rw [List.getElem?_map, List.getElem?_map, st, st]
    rcases h : c.lays[γ]? with _ | L
    · have h' : c'.lays[γ]? = none := List.getElem?_eq_none_iff.2 (len ▸ List.getElem?_eq_none_iff.1 h)
      rw [h']; rfl
    · obtain ⟨i, -⟩ := List.getElem?_eq_some_iff.1 h
      have h' := List.getElem?_eq_getElem (l := c'.lays) (len ▸ i)
      have e := at_ h h'
      rw [h']
      simp only [Option.map_some, Layer.stand, Lay.last, e]
  · intro γ l l' hl hl'
    change ((kit A).stand c)[γ]? = some l at hl
    change ((kit A).stand c')[γ]? = some l' at hl'
    rw [st] at hl hl'
    obtain ⟨L, h, rfl⟩ := Option.map_eq_some_iff.1 hl
    obtain ⟨L', h', rfl⟩ := Option.map_eq_some_iff.1 hl'
    have e := at_ h h'
    refine ⟨fun x _ _ => ?_, fun i hi => ?_⟩
    · show ((kit A).mark c' γ x).val = ((kit A).mark c γ x).val
      rw [(mark_val h x).1, (mark_val h' x).1]
      unfold Lay.pt; rw [e]
    · have g := G.each L (List.mem_of_getElem? h)
      have g' := G'.each L' (List.mem_of_getElem? h')
      have a := adopt_same g c.fx γ i
      have a' := adopt_same g' c'.fx γ i
      have t : tms W I q i ≤ u := by
        rcases hi with hi | hi
        · exact a.1.1 hi
        · rw [← a'.2 (a'.1.1 (hi.trans hu))]; exact hi
      rw [a.2 t, a'.2 (t.trans hu)]

end RangeLIS.Curve.Ind.Tall
