import RangeLIS.Curve.ERightRun
import RangeLIS.Curve.ERightStatements

/-!
# E3, first change: the question to one layer, and the layers of a high cell

**Paper:** `lem:right`.

* **`cell_near`**: `Fast.nearT` at any date of the life: the largest sum over the eligible pivots, for `≲ 1 + min(D, r)`.
* **`cell_layered`**: "Every sum is feasible by physical concatenation and a layer attaining the pair is present by B3."
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Few

open Steps WaveLIS
open RangeLIS.BelowHalf (band layersS mem_band sorted_band)
open RangeLIS.BelowHalf.Piece (Turns Keep Imported winOf score_band mark_of)
open RangeLIS.BelowHalf.Meet (Mat)
open RangeLIS.Curve.Little
open RangeLIS.Curve.Rates (Selector buildT eventT Largest SelectorGood)
open DynLIS.CubeOuter (Price)

variable {σs σl : Type} {K : Kit σs σl} {V : Keep σs σl} {PL PS P : Price} {q : Site} {e : Item} {c : High σl} {E : Fast} {Z : ℕ → List Point} {act : ℕ → Act} {s₀ now k : ℕ}
  {date : ℕ → ℕ} {ver : ℕ → List (LayVer σl)} {sel : ℕ → List Selector}

/-- The version as of a date of the life. -/
theorem track_at {α : Type} {n : ℕ} {L : Log α} {ev : ℕ → ℕ} {s₀ now : ℕ} {date : ℕ → ℕ} {ver : ℕ → α} (h : Track n L ev s₀ now date ver) {s : ℕ} (h1 : s₀ ≤ s) (h2 : s ≤ now) :
    (L.at_ s).val = some (ver (evs ev s₀ s)) ∧ (L.at_ s).cost ≤ Log.price₂.1.unit n 0 := by
  obtain ⟨⟨-, a⟩, -, b, d⟩ := ((Log.price₂.2 α n).2 L date ver h.is).2.2.2.1 s (h.zero ▸ h1)
  rw [a, h.find h1 h2] at b
  exact ⟨b, d⟩

theorem largest_on {F : ℤ → Prop} {f f' : ℤ → ℤ} {o : Option ℤ} (h : Largest F f o) (hf : ∀ p, F p → f p = f' p) : Largest F f' o := by
  rcases o with _ | v
  · exact h
  · exact ⟨h.1.imp fun p hp => ⟨hp.1, (hf p hp.1).symm.trans hp.2⟩, fun p hp => hf p hp ▸ h.2 p hp⟩

/-- **The question to a layer.** -/
theorem cell_near (hP : SelectorGood P) (hK : Imported K V PL PS) (hq : q.Good) (hs : Story q Z act s₀ now) (hl : evs (evAll act) s₀ now ≤ q.quota) (T : Fit q (Z s₀) e c) (hn : (Z s₀).length ≤ q.n)
    (H : HighIs V q c Z act s₀ now k date ver) (F : FastIs K q e c E act s₀ now date ver sel) {γ : ℕ} {l : Lay} (hγ : c.lays[γ]? = some l) {s : ℕ} (h1 : s₀ ≤ s) (h2 : s ≤ now) {x j : ℤ} (hx : c.t.Has x j) :
    let o := E.nearT K q c s γ x j
    Largest (fun p => (1 ≤ p ∧ p ≤ (l.ps.size : ℤ)) ∧ x ≤ hOf l p ∧ hOf l p ≤ j) (fun p => firstOf q l (Z s) x p + secondOf q l (Z s) p j) o.val ∧
      o.cost ≤ 2 * Log.price₂.1.unit q.n 0 + 3 * (c.lays.length + 1) + P.unit q.n (PL.unit q.n 0 + 1) * (1 + min E.D l.ps.size) := by
  obtain ⟨-, -, all⟩ := layer_life hP hK hq hs hl T hn H F hγ
  obtain ⟨a1, a2⟩ := track_at H.track h1 h2
  obtain ⟨b1, b2⟩ := track_at F.track h1 h2
  have hi : evs (evT c.t act) s₀ s ≤ c.log.size := H.track.size ▸ evs_mono _ h1 h2
  have sp := H.span hs h1 h2
  generalize evs (evT c.t act) s₀ s = i at *
  obtain ⟨v, u, v1, u1, ask⟩ := all i hi
  have m1 : (c.layT γ).val = c.lays[γ]? := c.arr_at γ
  have m2 : (c.layT γ).cost ≤ c.lays.length + 1 := Nat.le_add_left _ _
  obtain ⟨n1, n2⟩ := nth_spec (ver i) γ
  obtain ⟨o1, o2⟩ := nth_spec (sel i) γ
  rw [H.len i hi] at n2
  rw [F.len H i hi] at o2
  have A := ask x j hx
  simp only [Fast.nearT, val_bind, cost_bind, a1, b1, Option.getD_some, m1, n1, o1, hγ, v1, u1]
  refine ⟨largest_on A.1 fun p hp => ?_, by have := A.2; omega⟩
  obtain ⟨g1, g2⟩ := List.getElem?_eq_some_iff.1 hγ
  have L1 := (T.layer l (g2 ▸ List.getElem_mem g1)).1
  have i2 := (inside L1 hp.1.1 hp.1.2).2
  rw [← T.term] at i2
  rw [sp]
  congr 1
  · exact score_band (p := (q.a, x)) (r := l.pt (p - 1)) hx.1 i2.2
  · exact score_band (p := l.pt (p - 1)) (r := (q.b, j)) i2.1.le hx.2.2.2.1

/-! ### The layers -/

/-- The eligible pivots of a layer, by increasing number. -/
def elig (l : Lay) (x j : ℤ) : List ℤ := ((List.range l.ps.size).map fun i : ℕ => (i : ℤ) + 1).filter fun p => decide (x ≤ hOf l p ∧ hOf l p ≤ j)

theorem mem_elig {l : Lay} {x j p : ℤ} : p ∈ elig l x j ↔ (1 ≤ p ∧ p ≤ (l.ps.size : ℤ)) ∧ x ≤ hOf l p ∧ hOf l p ≤ j := by
  unfold elig
  rw [List.mem_filter, List.mem_map, decide_eq_true_eq]
  refine and_congr_left fun _ => ⟨?_, fun h => ⟨(p - 1).toNat, List.mem_range.2 (by omega), by omega⟩⟩
  rintro ⟨i, hi, rfl⟩
  have := List.mem_range.1 hi
  omega

theorem elig_sorted (l : Lay) (x j : ℤ) : (elig l x j).Pairwise (· < ·) :=
  List.Pairwise.filter _ (List.pairwise_map.2 (List.pairwise_lt_range.imp fun h => by omega))

/-- The same for the layer number `γ` of the cell. -/
def pivots (B : List Lay) (x j : ℤ) (γ : ℕ) : List ℤ := (B[γ]?.map fun l => elig l x j).getD []
def firsts (q : Site) (B : List Lay) (Y : List Point) (γ : ℕ) : Mat := (B[γ]?.map fun l => firstOf q l Y).getD fun _ _ => 0
def seconds (q : Site) (B : List Lay) (Y : List Point) (γ : ℕ) : Mat := (B[γ]?.map fun l => secondOf q l Y).getD fun _ _ => 0

theorem nums_spec : ∀ (n γ : ℕ), (numsT n γ).val = List.range' γ n ∧ (numsT n γ).cost = n + 1
  | 0, _ => by simp [numsT]
  | n + 1, γ => by
    obtain ⟨a, b⟩ := nums_spec n (γ + 1)
    simp only [numsT, val_bind, val_pure, cost_bind, cost_tick, cost_pure, a, b, List.range'_succ]
    exact ⟨trivial, by omega⟩

/-- **The layers of a high term at a pair.**  `hit`: some drawn layer has a contact. -/
theorem cell_layered (hq : q.Good) (T : Fit q (Z s₀) e c) {Y : List Point} (hY : Sorted Y) {x j : ℤ} (hx : e.term.Has x j) (hit : ∃ L ∈ (layersS q.M q.ws e.pts).val.2, Contact q Y L x j) :
    Rates.Layered (List.range' 0 c.lays.length) (pivots c.lays x j) (firsts q c.lays Y) (seconds q c.lays Y) x j (trans Y q.a q.b x j) := by
  have _ := hq
  have at' : ∀ γ ∈ List.range' 0 c.lays.length, ∃ l ∈ c.lays, c.lays[γ]? = some l := fun γ hγ => by
    have h : γ < c.lays.length := by have := List.mem_range'_1.1 hγ; omega
    exact ⟨c.lays[γ], List.getElem_mem h, List.getElem?_eq_getElem h⟩
  have xj : x ≤ j := hx.2.2.2.2
  refine ⟨fun γ hγ => ?_, fun γ hγ p hp => ?_, ?_⟩
  · obtain ⟨l, -, h⟩ := at' γ hγ
    simp only [pivots, h, Option.map_some, Option.getD_some]; exact elig_sorted l x j
  · obtain ⟨l, hl, h⟩ := at' γ hγ
    simp only [pivots, firsts, seconds, h, Option.map_some, Option.getD_some] at hp ⊢
    obtain ⟨p1, p2, p3⟩ := mem_elig.1 hp
    have i := inside (T.layer l hl).1 p1.1 p1.2
    unfold trans
    rw [if_pos xj]
    exact score_join hY (p := (q.a, x)) (u := l.pt (p - 1)) (q := (q.b, j)) ⟨i.1.1.le, p2⟩ ⟨i.1.2, p3⟩
  · obtain ⟨L, hL, v, hv, ⟨v1, v2⟩, hsum⟩ := hit
    obtain ⟨l, hl, rfl⟩ := T.all L hL (List.ne_nil_of_mem hv)
    obtain ⟨γ, g1, g2⟩ := List.getElem_of_mem hl
    obtain ⟨i, i1, i2⟩ := List.getElem_of_mem hv
    obtain ⟨m1, m2⟩ := mark_of (List.getElem?_eq_some_iff.2 ⟨i1, i2⟩)
    have h : c.lays[γ]? = some l := List.getElem?_eq_some_iff.2 ⟨g1, g2⟩
    have e1 : l.pt ((i : ℤ) + 1 - 1) = v := by rw [Int.add_sub_cancel]; exact m2
    refine ⟨γ, List.mem_range'_1.2 ⟨Nat.zero_le _, by omega⟩, (i : ℤ) + 1, ?_, ?_⟩
    · simp only [pivots, h, Option.map_some, Option.getD_some]
      refine mem_elig.2 ⟨⟨by omega, by omega⟩, ?_⟩
      unfold hOf; rw [e1]; exact ⟨v1, v2⟩
    · simp only [firsts, seconds, h, Option.map_some, Option.getD_some, firstOf, secondOf, e1]
      exact hsum

/-- B3 gives a contact. -/
theorem hit_of (hG : Given q Z act s₀ now) {e : Item} (he : e ∈ (partOf q (Z s₀)).entries) (hk : e.term.kind = .high) (hY : Sorted e.pts) {s : ℕ} (h1 : s₀ ≤ s) (h2 : s ≤ now) {x j : ℤ} (hx : e.term.Has x j) :
    ∃ L ∈ (layersS q.M q.ws e.pts).val.2, Contact q (Z s) L x j := by
  have D := hG.dense e he hk s h1 h2 x j hx
  have len : (layersS q.M q.ws e.pts).val.2.length = q.ws.length := by rw [(BelowHalf.layersS_spec hY q.ws).2, List.length_map]
  by_contra no
  have no : ∀ γ : Fin (layersS q.M q.ws e.pts).val.2.length, ¬ Contact q (Z s) ((layersS q.M q.ws e.pts).val.2.get γ) x j := fun γ h => no ⟨_, List.get_mem _ _, h⟩
  have all : Nat.card {γ : Fin (layersS q.M q.ws e.pts).val.2.length // ¬ Contact q (Z s) ((layersS q.M q.ws e.pts).val.2.get γ) x j} = (layersS q.M q.ws e.pts).val.2.length := by
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv no), Nat.card_eq_fintype_card, Fintype.card_fin]
  simp only at D
  rw [all, len] at D
  have := hG.site.sample
  have := hG.site.words.1
  nlinarith

end RangeLIS.Curve.Few
