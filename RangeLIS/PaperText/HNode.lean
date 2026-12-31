import RangeLIS.PaperText.HEntries

/-!
# One node of the outer partition (a section of an earlier version of the text, proof of `lem:terms` (d), *One node*)

The node has the interval `[α,β]`, and `μ = mid α β`. `X` is the list of all points by slots, `band X α β` are the points of the node in the same order. `tr P a b x z` is `T₀(x,z)`.

* `ends_count`: "When all points with heights up to `z` have been read, there are `T₀(μ,z)` entries"; `ends_same`: "between the heights of two points this number stays the same".
* `starts_count`: "When those with heights above `x` have been read, there are `T₀(x,μ)` entries" (after a half turn).
* `ends_T`, `starts_T`: "So one pass gives all intervals of ends"; the same for the starts, and the steps of a pass.
* `node_T`: "for each of them we find the span in one pass over the points of the node. Such passes also give the lists of the two children."

The time for all nodes together is in `lem_terms_d`.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Below

open DynLIS (patience lis)
open DynLIS.CubeOuter.O2 (Keyed)
open RangeLIS.BelowHalf (band binsS crossS entriesS partS Part strip upTo upTo_eq sorted_band mem_band strip_band turnP turn sorted_turn score_turn turnV sides Runs)
open RangeLIS.Steps
open RangeLIS.PaperText.E (OnePer mid Cls)

variable {P : Finset E.Pt} {X K : List E.Pt} {a b α β μ x z : ℤ} {p V : ℕ}

/-! ### The number of entries -/

/-- `K`: the points with heights in `(μ,β]` by increasing height. **"When all points with heights up to `z` have been read, there are `T₀(μ,z)` entries"**. -/
theorem ends_count (hX : WaveLIS.Sorted X) (hm : ∀ c, c ∈ X ↔ c ∈ P) (hP : OnePer P) (hK : Keyed K) (hk : ∀ c, c ∈ K ↔ c ∈ E.pts P a b μ β) (hz : z ≤ β)
    (inside : ∀ c ∈ X, a < c.1 ∧ c.1 ≤ b) : (patience ((K.filter fun c => decide (c.2 ≤ z)).map Prod.fst)).card = E.tr P a b μ z := by
  have mem : ∀ c, c ∈ K ↔ c ∈ band X μ β := fun c => by
    rw [hk, E.pts, Finset.mem_filter, mem_band, hm]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, inside c ((hm c).2 h.1), h.2⟩⟩
  have h := upTo_eq (x₀ := a) (x₁ := b) (c := μ) hK (sorted_band hX μ β) mem (fun c hc => by
    have m := mem_band.1 hc
    exact ⟨(inside c m.1).1, (inside c m.1).2, m.2.1⟩) z
  rw [strip_band le_rfl hz, E.strip_tr hX hm hP] at h
  rw [entries_len]; exact h

/-- **"between the heights of two points this number stays the same"** -/
theorem ends_same {z' : ℤ} (h : z ≤ z') (none : ∀ c ∈ P, μ < c.2 → ¬ (z < c.2 ∧ c.2 ≤ z')) : E.tr P a b μ z' = E.tr P a b μ z :=
  E.ch_congr fun c => ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3.1, by by_contra n; exact none c h1 h2.2 ⟨not_le.1 n, h3.2⟩⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3.1, h3.2.trans h⟩⟩

/-- A turned point has been read at the start `x` if and only if the point has a height above `x`; a greater height is read earlier, and the slots are reversed. -/
theorem turned_read (c d : E.Pt) : ((turnP 0 0 c).2 ≤ -x ↔ x < c.2) ∧ ((turnP 0 0 c).2 < (turnP 0 0 d).2 ↔ d.2 < c.2) ∧ ((turnP 0 0 c).1 < (turnP 0 0 d).1 ↔ d.1 < c.1) := by
  simp only [turnP]; omega

/-- **The same for the starts, after a half turn.** `K`: the turned points of `(α,μ]` by increasing height, so the points by decreasing height. "When those with heights above `x` have been read, there are `T₀(x,μ)` entries." -/
theorem starts_count (hX : WaveLIS.Sorted X) (hm : ∀ c, c ∈ X ↔ c ∈ P) (hP : OnePer P) (hK : Keyed K) (hk : ∀ d, d ∈ K ↔ ∃ c ∈ E.pts P a b α μ, turnP 0 0 c = d) (hx : α ≤ x)
    (inside : ∀ c ∈ X, a < c.1 ∧ c.1 ≤ b) : (patience ((K.filter fun c => decide (c.2 ≤ -x)).map Prod.fst)).card = E.tr P a b x μ := by
  have mem : ∀ d, d ∈ K ↔ d ∈ turn 0 0 (band X α μ) := fun d => by
    rw [hk, turn, List.mem_reverse, List.mem_map]
    refine exists_congr fun c => and_congr_left fun _ => ?_
    rw [E.pts, Finset.mem_filter, mem_band, hm]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, inside c ((hm c).2 h.1), h.2⟩⟩
  have h := upTo_eq (x₀ := -b) (x₁ := -a) (c := -μ) hK (sorted_turn 0 0 (sorted_band hX α μ)) mem (fun d hd => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hd)
    have m := mem_band.1 hc
    have := inside c m.1
    simp only [turnP]; omega) (-x)
  have t := score_turn 0 0 (band X α μ) (a, x) (b, μ)
  simp only [turnV, zero_sub] at t
  rw [show strip (turn 0 0 (band X α μ)) (-b) (-a) (-μ) (-x) = strip (band X α μ) a b x μ from t, strip_band hx le_rfl, E.strip_tr hX hm hP] at h
  rw [entries_len]; exact h

/-! ### The intervals -/

/-- **"So one pass gives all intervals of ends."** The pass `binsS` over the points above `μ` gives intervals that cover `[μ,β]`. Each of them consists of all ends with values in one of the intervals of values
of the text. For at most `N` points in the node it takes `26 lg N` steps for each point. -/
theorem ends_T (hX : WaveLIS.Sorted X) (hm : ∀ c, c ∈ X ↔ c ∈ P) (hP : OnePer P) (inside : ∀ c ∈ X, a < c.1 ∧ c.1 ≤ b) (hV : 1 ≤ V) (hα : α < β) {N : ℕ} (hN : (band X (mid α β) β).length ≤ N) :
    let J := binsS 256 V (mid α β) β (band X (mid α β) β)
    (∀ z, mid α β ≤ z → z ≤ β → ∃ i ∈ J.val, i.lo ≤ z ∧ z ≤ i.hi) ∧
      (∀ i ∈ J.val, (mid α β ≤ i.lo ∧ i.lo ≤ i.hi ∧ i.hi ≤ β) ∧ ∃ f k, ∀ z, mid α β ≤ z → z ≤ β → (i.lo ≤ z ∧ z ≤ i.hi ↔ Cls V f k (E.tr P a b (mid α β) z))) ∧
      J.cost ≤ 26 * DynLIS.CubeOuter.lg N * ((band X (mid α β) β).length + 1) := by
  intro J
  have mb := E.mid_bounds hα
  have r := (sides (B := 256) (S := V) (by norm_num) hV hX inside mb.1 mb.2).2
  refine ⟨r.cover, fun i hi => ⟨(r.mem i hi).1, ?_⟩, BelowHalf.binsS_cost _ _ _ hN⟩
  obtain ⟨f, k, c⟩ := Cls.exists_of hV (E.tr P a b (mid α β) i.lo)
  refine ⟨f, k, fun z h1 h2 => ?_⟩
  rw [← E.runs_max r i hi z h1 h2, ← E.binNo_iff hV c, BelowHalf.keyUp, BelowHalf.keyUp, E.strip_tr hX hm hP, E.strip_tr hX hm hP]

/-- **"For the starts we do the same after a half turn."** The interval `i` of the turned pass has the starts `[-i.hi, -i.lo]`. -/
theorem starts_T (hX : WaveLIS.Sorted X) (hm : ∀ c, c ∈ X ↔ c ∈ P) (hP : OnePer P) (inside : ∀ c ∈ X, a < c.1 ∧ c.1 ≤ b) (hV : 1 ≤ V) (hα : α < β) {N : ℕ} (hN : (band X α (mid α β)).length ≤ N) :
    let A := binsS 256 V (1 - mid α β) (-α) ((band X α (mid α β)).map (turnP 0 0))
    (∀ x, α ≤ x → x < mid α β → ∃ i ∈ A.val, -i.hi ≤ x ∧ x ≤ -i.lo) ∧
      (∀ i ∈ A.val, (α ≤ -i.hi ∧ -i.hi ≤ -i.lo ∧ -i.lo < mid α β) ∧ ∃ f k, ∀ x, α ≤ x → x < mid α β → (-i.hi ≤ x ∧ x ≤ -i.lo ↔ Cls V f k (E.tr P a b x (mid α β)))) ∧
      A.cost ≤ 26 * DynLIS.CubeOuter.lg N * ((band X α (mid α β)).length + 1) := by
  intro A
  have mb := E.mid_bounds hα
  have r := (sides (B := 256) (S := V) (by norm_num) hV hX inside mb.1 mb.2).1
  refine ⟨fun x h1 h2 => ?_, fun i hi => ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨i, hi, h3, h4⟩ := r.cover (-x) (by omega) (by omega)
    exact ⟨i, hi, by omega, by omega⟩
  · have := (r.mem i hi).1; omega
  · obtain ⟨f, k, c⟩ := Cls.exists_of hV (E.tr P a b (-i.lo) (mid α β))
    refine ⟨f, k, fun x h1 h2 => ?_⟩
    have m := E.runs_max r i hi (-x) (by omega) (by omega)
    simp only [neg_neg, BelowHalf.keyDown, E.strip_tr hX hm hP] at m
    rw [← E.binNo_iff hV c, m]
    omega
  · have := BelowHalf.binsS_cost (B := 256) (S := V) (1 - mid α β) (-α) ((band X α (mid α β)).map (turnP 0 0)) (N := N) (by rwa [List.length_map])
    rwa [List.length_map] at this

/-! ### The node -/

/-- **One node that is divided.** The program lists the rectangles from the points of the two halves (`crossS`; its two passes are those of `ends_T` and `starts_T`), then it gives every rectangle its span, in the order of
the slots, by one pass over the points of the node for each (`entriesS`: `m' + 2` steps for a rectangle), and the two children get the lists of their own points. -/
theorem node_T (X : List E.Pt) (hα : α < β) (f id : ℕ) (big : p < (band X α β).length) :
    ∃ id' id'', (partS 256 V p (f + 1) α β id (band X α β)).val.1 = .node (mid α β) (entriesS (band X α β) id (crossS 256 V α (mid α β) β (band X α (mid α β)) (band X (mid α β) β)).val).val
        (partS 256 V p f α (mid α β - 1) id' (band X α (mid α β - 1))).val.1 (partS 256 V p f (mid α β) β id'' (band X (mid α β) β)).val.1 ∧
      ∀ ts, (entriesS (band X α β) id ts).val.map BelowHalf.Entry.term = ts ∧ (∀ e ∈ (entriesS (band X α β) id ts).val, e.pts = band (band X α β) e.term.l e.term.w) ∧
        (entriesS (band X α β) id ts).cost = ts.length * ((band X α β).length + 2) + 1 := by
  have mb := E.mid_bounds hα
  have fold : (α + β + 1) / 2 = mid α β := rfl
  have h : ¬ (band X α β).length ≤ p := not_le.2 big
  simp only [partS, val_bind, val_lenL, h, ite_false, val_pure, val_filterL, fold, BelowHalf.band_upto X mb.2, BelowHalf.band_from X mb.1.le,
    BelowHalf.band_upto X (by omega : mid α β - 1 ≤ mid α β)]
  refine ⟨_, _, rfl, fun ts => ?_⟩
  obtain ⟨h1, -, h2, h3⟩ := BelowHalf.entriesS_spec (band X α β) ts id
  exact ⟨h1, h2, h3⟩

end RangeLIS.PaperText.Below
