import RangeLIS.PaperText.NSearch
import RangeLIS.CubeBlock.LegsEnter

/-! # The strip of the point, 2: the search (A) finds the change of `d(i,·)`

* `columnsT_val`: the two columns `t₀`, `t₁`.
* `searchA`: for any rows (all feasible ones, or the single row `s_i`) the search returns the interval `H_i` of the columns that gain, a proper interval of columns.
* `later_search`: strips `ν₀ ≥ 2`, with the selector. `first_search`: strip 1, with the row `s_i` alone. `far_none`: sources that are not `< c`.

The rows with changed values, `[r₀(t),r₁(t)]`, are read from the changed values of `π` in both cases (`K7.both_covers`). -/

set_option linter.style.longLine false

namespace RangeLIS.PaperText.Cube.Layer

open RangeLIS.Steps WaveLIS DirectLIS DynLIS.CubeOuter DynLIS.CubeBlock DynLIS.CubeBlock.K7

variable {X Y : ℤ} {P Q : ℤ → ℤ} {hi : Grid} {z p : Point} {q : ℤ → Steps ℤ} {A B : Runs} {T : Transfer} {pr pr' : ℤ → ℤ → ℤ → Steps (Option ℤ)}

theorem columnsT_val (hQ : IsCut X Y Q) (hq : ∀ t, (q t).val = Q t) (hz : 1 ≤ z.1 ∧ z.1 ≤ X ∧ 1 ≤ z.2 ∧ z.2 ≤ Y) (un : ¬ Past Q z) :
    -X ≤ (columnsT X Y z q).val.1 ∧ (columnsT X Y z q).val.2 ≤ Y ∧ (columnsT X Y z q).val.1 ≤ (columnsT X Y z q).val.2 ∧
      ∀ t, IsV X Y t → ((columnsT X Y z q).val.1 ≤ t ∧ t ≤ (columnsT X Y z q).val.2 ↔ z ≤ vertex Q t) := by
  have len : -X + ((X + Y + 1).toNat : ℤ) = Y + 1 := by omega
  obtain ⟨a1, _, a3⟩ := firstS_spec (fun t => do
    tick
    let x ← q t
    return decide (z.2 ≤ x + t)) (-X) (X + Y + 1).toNat fun t u l1 l2 l3 h => by
      simp only [val_bind, val_pure, hq, decide_eq_true_eq] at h ⊢
      have := cut_mono hQ l1 l2 (by omega); omega
  obtain ⟨_, b2, b3⟩ := firstS_spec (fun t => do
    tick
    let x ← q t
    return decide (x < z.1)) (-X) (X + Y + 1).toNat fun t u l1 l2 l3 h => by
      simp only [val_bind, val_pure, hq, decide_eq_true_eq] at h ⊢
      have := cut_mono hQ l1 l2 (by omega); omega
  simp only [columnsT, val_bind, val_pure]
  simp only [val_bind, val_pure, hq, decide_eq_true_eq] at a3 b3
  generalize (firstS _ (-X) (X + Y + 1).toNat).val = a at a1 a3 ⊢
  generalize (firstS _ (-X) (X + Y + 1).toNat).val = b at b2 b3 ⊢
  have all : ∀ t, IsV X Y t → (a ≤ t ∧ t ≤ b - 1 ↔ z ≤ vertex Q t) := fun t ht => by
    have h1 := a3 t ht.1 (by have := ht.2; omega)
    have h2 := b3 t ht.1 (by have := ht.2; omega)
    rw [Prod.le_def]; simp only [vertex]; omega
  have mid := (all (z.2 - z.1) ⟨by omega, by omega⟩).2 (by unfold Past at un; rw [Prod.le_def]; simp only [vertex]; omega)
  exact ⟨a1, by omega, mid.1.trans mid.2, all⟩

/-- The search (A) for one source, for any set of rows with the values of the text. -/
theorem searchA (hP : IsCut X Y P) (hQ : IsCut X Y Q) (hh : InGrid X Y hi) (hz : z ∈ hi) (un : ¬ Past Q z) (dom : p.1 < z.1 ∧ p.2 < z.2)
    (CA : Covers X Y A (First X Y (Uses P Q hi z))) (CB : Covers X Y B (Last X Y (Uses P Q hi z))) (hq : ∀ t, (q t).val = Q t)
    (h : Scene T X Y Q p pr' q) (hp : PeaksT T X Y pr) (rows : ∀ w t, IsV X Y t → w ∈ T.live t → (T.low w t < T.high w t ↔ Uses P Q hi z w t))
    (tops : ∀ t, IsV X Y t → p ≤ vertex Q t → T.top t = score hi p (vertex Q t) ∧ T.bottom t = score (hi.erase z) p (vertex Q t)) :
    K8.SpanAt X Y Q (hi.erase z) hi p (searchT X Y (columnsT X Y z q).val.1 (columnsT X Y z q).val.2 pr (lookS Y A B)).val := by
  have s := shape hP hQ hh hz
  obtain ⟨c1, c2, c3, c4⟩ := columnsT_val hQ hq (hh.box z hz) un
  have hg := look_leads s CA CB h.reg.unit (fun c w hw => h.rows c w hw) rows
  generalize (columnsT X Y z q).val.1 = t₀ at *
  generalize (columnsT X Y z q).val.2 = t₁ at *
  have r : RangeT T X Y t₀ t₁ Q p fun t => (lookS Y A B t).val := by
    refine ⟨c1, c2, by omega, fun t h0 h1 => ?_, fun t h0 h1 near => ?_, fun t h0 h1 lt near => ?_, fun t ht no hr d => ?_⟩
    · exact le_trans ⟨dom.1.le, dom.2.le⟩ ((c4 t ⟨by omega, by omega⟩).1 ⟨h0, h1⟩)
    · rcases lookS_val s CA CB (t := t) ⟨by omega, by omega⟩ rfl with ⟨v, _, F, _⟩ | f
      · exact ((c4 _ v).2 (uses_dom hh F.2.2).2).2
      · omega
    · have vt : IsV X Y t := ⟨by omega, by omega⟩
      have vt' : IsV X Y (t + 1) := ⟨by omega, by omega⟩
      rcases lookS_val s CA CB vt rfl with ⟨v, _, F, L, next⟩ | f
      · rcases lookS_val s CA CB vt' rfl with ⟨v', g', F', L', next'⟩ | f'
        · have e1 := next' _ _ v (by omega) (edge_right F.1) F.2.2
          have e2 := next _ _ v' (by omega) (edge_right F'.1) F'.2.2
          have e := le_antisymm e1 e2
          have m1 := first_anti s v' v e.le F' F
          have m2 := first_anti s v v' e.ge F F'
          have m3 := last_anti s v' v e.le L' L
          have m4 := last_anti s v v' e.ge L L'
          exact Prod.ext e (Prod.ext (by omega) (by omega))
        · exact absurd F.2.2 (f'.2 _ _ v (by omega) (edge_right F.1))
      · omega
    · obtain ⟨e1, e2⟩ := tops t ht ((h.reach t ht).1 hr)
      have : score (hi.erase z) p (vertex Q t) = score hi p (vertex Q t) :=
        same_of_not hh fun c => no ((c4 t ht).2 (changed_dom hh.sorted c).2)
      unfold Transfer.Drop at d; omega
  obtain ⟨m1, m2⟩ := searchT_val h hp hg r
  refine ⟨fun I hI => ?_, fun t ht le => ?_⟩
  · have := m2 I hI
    unfold IsV; omega
  · have hr := (h.reach t ht).mpr le
    obtain ⟨e1, e2⟩ := tops t ht le
    have d := m1 t ht hr
    have u := T.unit_out h.reg.unit hr
    unfold Transfer.Drop at d
    rw [← e1, ← e2]
    split_ifs with c
    · have := d.mpr c; omega
    · have := mt d.mp c; omega

/-- "for all other `i`: `H_i := ∅`". -/
theorem far_none (hh : InGrid X Y hi) (no : ¬ (p.1 < z.1 ∧ p.2 < z.2)) : K8.SpanAt X Y Q (hi.erase z) hi p none :=
  ⟨by simp, fun t _ _ => by
    rw [same_of_not hh fun c => no (changed_dom hh.sorted c).1]; simp⟩

/-- Strips `ν₀ ≥ 2`: the rows are the feasible rows with the weights `d_{ν₀-1}(i,·)`. -/
theorem later_search {S : Shelf} {n i : ℕ} (h₁ : StripStmt) (g : S.Good n) (hz : z ∈ hi) (hs : S.src[i]? = some p) (fr : S.From i hi) (far : Past S.P z)
    (un : ¬ Past S.Q z) (dom : p.1 < z.1 ∧ p.2 < z.2) (hq : ∀ t, (q t).val = S.Q t) (CA : Covers S.X S.Y A (First S.X S.Y (Uses S.P S.Q hi z)))
    (CB : Covers S.X S.Y B (Last S.X S.Y (Uses S.P S.Q hi z))) (hpr : ∀ t a b, IsV S.X S.Y t → S.Best i t a b (pr t a b).val) :
    K8.SpanAt S.X S.Y S.Q (hi.erase z) hi p (searchT S.X S.Y (columnsT S.X S.Y z q).val.1 (columnsT S.X S.Y z q).val.2 pr (lookS S.Y A B)).val := by
  obtain ⟨hb, yp, ne⟩ := source_box g hs
  have zb := fr.1.box z hz
  have hzb : InBox S.X S.Y z := ⟨by omega, by omega, by omega, by omega⟩
  have sc : Scene (strip S.X S.Y S.P S.Q hi z p) S.X S.Y S.Q p pr q :=
    ⟨g.cutQ, strip_regular g.cutP g.cutQ ne fr.1, fun c w hw => live_rows c hw, fun c hc => strip_reach g.cutP g.cutQ g.under hb yp hc,
      fun c a b hc => peak_of_best h₁ g hs fr hc (hpr c a b hc), hq⟩
  refine searchA g.cutP g.cutQ fr.1 hz un dom CA CB hq sc (fun c a b hc _ => sc.peak c a b hc) (fun w t ht hw => ?_) fun t ht le => ⟨?_, ?_⟩
  · rw [low_eq (live_rows t hw) ht, high_eq (live_rows t hw) ht, add_lt_add_iff_left]; exact Iff.rfl
  · exact value_score g.cutP g.cutQ g.under fr.1 hb yp ht le fun w hw => high_eq ((mem_live ht).mp hw).1 ht
  · refine value_score g.cutP g.cutQ g.under (erase_grid fr.1 z) hb yp ht le fun w hw => ?_
    have vw := ((mem_live ht).mp hw).1
    rw [low_eq vw ht, score_near g.cutP fr.1 hzb far vw]

/-- Strip 1: the row `s_i` alone, with the value `K₁(s_i,t)`. -/
theorem first_search (h₁ : StripStmt) (hP : IsCut X Y P) (hQ : IsCut X Y Q) (hh : InGrid X Y hi) (hz : z ∈ hi) (un : ¬ Past Q z)
    (on : vertex P (p.2 - p.1) = p) (vp : IsV X Y (p.2 - p.1)) (dom : p.1 < z.1 ∧ p.2 < z.2) (hq : ∀ t, (q t).val = Q t)
    (CA : Covers X Y A (First X Y (Uses P Q hi z))) (CB : Covers X Y B (Last X Y (Uses P Q hi z))) {K : ℤ → ℤ → Steps ℤ}
    (hK : ∀ t, IsV X Y t → (K (p.2 - p.1) t).val = mat P Q hi (p.2 - p.1) t) :
    K8.SpanAt X Y Q (hi.erase z) hi p (searchT X Y (columnsT X Y z q).val.1 (columnsT X Y z q).val.2 (oneT K p) (lookS Y A B)).val := by
  classical
  have ne : -X ≤ Y := vp.1.trans vp.2
  let T := edit hi z {p.2 - p.1} (hold X Y P) (hold X Y Q) fun _ => 0
  have live : ∀ w t, IsV X Y t → (w ∈ T.live t ↔ w = p.2 - p.1 ∧ p ≤ vertex Q t) := fun w t ht => by
    simp only [T, edit, Finset.mem_filter, Finset.mem_singleton, hold_eq Q ht]
    constructor
    · rintro ⟨rfl, h⟩; rw [hold_eq P vp, on] at h; exact ⟨rfl, h⟩
    · rintro ⟨rfl, h⟩; exact ⟨rfl, by rw [hold_eq P vp, on]; exact h⟩
  have high : ∀ t, IsV X Y t → T.high (p.2 - p.1) t = score hi p (vertex Q t) := fun t ht => by
    simp only [T, edit, hold_eq P vp, hold_eq Q ht, on, zero_add]
  have low : ∀ t, IsV X Y t → T.low (p.2 - p.1) t = score (hi.erase z) p (vertex Q t) := fun t ht => by
    simp only [T, edit, hold_eq P vp, hold_eq Q ht, on, zero_add]
  have reach : ∀ t, IsV X Y t → (T.Reach t ↔ p ≤ vertex Q t) := fun t ht =>
    ⟨fun ⟨w, hw⟩ => ((live w t ht).1 hw).2, fun h => ⟨_, (live _ t ht).2 ⟨rfl, h⟩⟩⟩
  have peaks : PeaksT T X Y (oneT K p) := fun t a b ht hr => by
    have le := (reach t ht).1 hr
    have e : (K (p.2 - p.1) t).val = T.high (p.2 - p.1) t := by
      rw [hK t ht, high t ht]
      have le' : vertex P (p.2 - p.1) ≤ vertex Q t := on.symm ▸ le
      rw [K2.mat_of_le le', ← h₁ X Y P Q hi _ t hh hP hQ vp ht le', on]
    simp only [oneT, val_bind, val_ite, val_pure]
    split_ifs with c
    · refine ⟨⟨_, (live _ t ht).2 ⟨rfl, le⟩, c, e.symm⟩, fun w hw _ => ?_⟩
      rw [((live w t ht).1 hw).1, e]
    · intro w hw h
      rw [((live w t ht).1 hw).1] at h; exact c h
  let pr' : ℤ → ℤ → ℤ → Steps (Option ℤ) := fun c a b => if T.Reach c then oneT K p c a b else pure none
  have sc : Scene T X Y Q p pr' q :=
    ⟨hQ, edit_regular hh.sorted z _ (hold_stair hP ne) (hold_stair hQ ne) _, fun c w hw => by
      have := T.sub c hw
      rw [show w = p.2 - p.1 from Finset.mem_singleton.1 this]; exact vp, reach, fun c a b hc => by
        by_cases hr : T.Reach c
        · simp only [pr', hr, ite_true]; exact peaks c a b hc hr
        · simp only [pr', hr, ite_false, val_pure]; exact fun w hw => absurd ⟨w, hw⟩ hr, hq⟩
  have one : ∀ (t : ℤ) (ht : IsV X Y t) (le : p ≤ vertex Q t) (f : ℤ → ℤ), value (T.live t) f = f (p.2 - p.1) := fun t ht le f => by
    obtain ⟨w, hw, e⟩ := attained f ⟨_, (live _ t ht).2 ⟨rfl, le⟩⟩
    rw [← e, ((live w t ht).1 hw).1]
  refine searchA hP hQ hh hz un dom CA CB hq sc peaks (fun w t ht hw => ?_) fun t ht le => ⟨?_, ?_⟩
  · obtain ⟨rfl, _⟩ := (live w t ht).1 hw
    rw [high t ht, low t ht, Uses, Changed, on]
  · exact (one t ht le _).trans (high t ht)
  · exact (one t ht le _).trans (low t ht)

end RangeLIS.PaperText.Cube.Layer
