import RangeLIS.Short.ColdDefs
import RangeLIS.Curve.RBLegs
import RangeLIS.CubeBlock.FaceTurn

/-!
# The short proof, §12.6: lem:cold-desk, what both parts share

**Paper:** `lem:cold-desk`.

* `edgesOf_spec`: the runs of rows are found from the kept rows in `≲ 1 + m_*`;
* `span_score`: only the points of the span count;
* `Profiles.names`: a family of profiles as inputs of the library's selectors;
* `siteOld_good`: the live maxima with sites as rows start in `≲ 1` time, from the best rows for the first weights.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open RangeLIS.Steps
open RangeLIS.Curve
open WaveLIS
open RangeLIS.BelowHalf.Meet (Mat Rising)
open RangeLIS.BelowHalf.Store (Vec)
open RangeLIS.BelowHalf.Sel (edges edges_does Names)
open OldRow (Old)
open Pass (Term mx)
open DynLIS.CubeOuter (Price lg)

/-! ### The runs of rows -/

theorem edgesOf_eq : ∀ R : List ℤ, (edgesOf R).val = R.dropLast.map (· + 1) ∧ (edgesOf R).cost = max 1 R.length
  | [] => ⟨rfl, rfl⟩
  | [_] => ⟨rfl, rfl⟩
  | x :: y :: R => by
    obtain ⟨h1, h2⟩ := edgesOf_eq (y :: R)
    rw [edgesOf]
    simp only [val_bind, cost_bind, cost_tick, val_pure, cost_pure, h1, h2, List.length_cons, List.dropLast_cons₂, List.map_cons, true_and]
    omega

theorem mem_dropLast_of {R : List ℤ} {m : ℤ} (h : R.Pairwise (· < ·)) (hm : m ∈ R) (top : ∀ x ∈ R, x ≤ m) (x : ℤ) : x ∈ R.dropLast ↔ x ∈ R ∧ x ≠ m := by
  have ne : R ≠ [] := List.ne_nil_of_mem hm
  have e := List.dropLast_append_getLast ne
  have h' := h
  rw [← e, List.pairwise_append] at h'
  obtain ⟨-, -, h3⟩ := h'
  have el : R.getLast ne = m := by
    refine le_antisymm (top _ (List.getLast_mem ne)) ?_
    rw [← e, List.mem_append, List.mem_singleton] at hm
    rcases hm with k | k
    · exact (h3 m k _ (List.mem_singleton_self _)).le
    · exact k.le
  constructor
  · intro k
    exact ⟨List.dropLast_subset _ k, fun a => by have := h3 x k _ (List.mem_singleton_self _); omega⟩
  · rintro ⟨k1, k2⟩
    rw [← e, List.mem_append, List.mem_singleton] at k1
    rcases k1 with k | k
    · exact k
    · exact absurd (k.trans el) k2

variable {Z : List Point} {t : Term} {rows : List ℤ}

theorem span_mem {c : Point} : c ∈ coldSpan Z t ↔ c ∈ Z ∧ t.X₀ < c.2 ∧ c.2 ≤ t.C₁ := by unfold coldSpan; rw [List.mem_filter, decide_eq_true_eq]

theorem span_sorted (h : Sorted Z) : Sorted (coldSpan Z t) := List.Pairwise.sublist List.filter_sublist h

theorem span_nodup (h : (Z.map Prod.snd).Nodup) : ((coldSpan Z t).map Prod.snd).Nodup := h.sublist (List.filter_sublist.map _)

/-- Only the points of the span count. -/
theorem span_score {u v : Point} (h1 : t.X₀ ≤ u.2) (h2 : v.2 ≤ t.C₁) : score (coldSpan Z t) u v = score Z u v :=
  DynLIS.CubeBlock.K9.score_filter fun z _ h => by
    simp only [WaveLIS.interior, decide_eq_true_eq] at h ⊢
    omega

/-- **The runs of rows, from the kept rows.** -/
theorem edgesOf_spec {n : ℕ} (hZ : Sorted Z) (hd : (Z.map Prod.snd).Nodup) (hn : (coldSpan Z t).length ≤ n) (hX : t.X₀ ≤ t.X₁) (hC : t.X₁ ≤ t.C₁) (hR : RowsOf Z t.X₀ t.X₁ rows) :
    (edgesOf rows).val = (edges t.X₀ t.X₁ (coldSpan Z t)).val ∧ (edgesOf rows).cost ≤ (coldSpan Z t).length + 1 := by
  obtain ⟨r1, r2⟩ := hR
  obtain ⟨e1, e2, e3, -⟩ := edges_does (span_sorted (t := t) hZ) (span_nodup hd) hn t.X₀ t.X₁
  obtain ⟨v1, v2⟩ := edgesOf_eq rows
  have mX : t.X₁ ∈ rows := (r2 _).2 ⟨⟨hX, le_rfl⟩, .inl rfl⟩
  have dl := mem_dropLast_of r1 mX fun x hx => ((r2 x).1 hx).1.2
  have eq : (edgesOf rows).val = (edges t.X₀ t.X₁ (coldSpan Z t)).val := by
    rw [v1]
    refine List.Pairwise.eq_of_mem_iff (List.pairwise_map.2 ((r1.sublist (List.dropLast_sublist _)).imp fun h => by omega)) e1 fun x => ?_
    rw [e2, List.mem_map]
    constructor
    · rintro ⟨y, y1, rfl⟩
      obtain ⟨y1, y2⟩ := (dl y).1 y1
      obtain ⟨⟨a1, a2⟩, a3⟩ := (r2 y).1 y1
      obtain ⟨c, c1, c2⟩ := a3.resolve_left y2
      exact ⟨by omega, c, span_mem.2 ⟨c1, by omega, by omega⟩, c2⟩
    · rintro ⟨⟨a1, a2⟩, c, c1, c2⟩
      exact ⟨x - 1, (dl _).2 ⟨(r2 _).2 ⟨by omega, .inr ⟨c, (span_mem.1 c1).1, by omega⟩⟩, by omega⟩, by omega⟩
  refine ⟨eq, ?_⟩
  have l1 : (edgesOf rows).val.length = rows.length - 1 := by rw [v1, List.length_map, List.length_dropLast]
  have : 1 ≤ rows.length := List.length_pos_of_mem mX
  rw [v2]; rw [← eq] at e3; omega

/-! ### Profiles -/

variable {i₀ i₁ X₀ X₁ Ω : ℤ} {F : Mat}

theorem Profiles.far (h : Profiles i₀ i₁ X₀ X₁ Ω F) {i x : ℤ} (hi : i₀ ≤ i ∧ i ≤ i₁) (hx : X₀ ≤ x) : ∀ y, x ≤ y → y ≤ X₁ → F i x ≤ F i y ∧ F i y ≤ F i x + Ω * (y - x) := fun y hy => by
  induction y, hy using Int.leInduction with
  | base => intro _; simp
  | succ y hy ih =>
    intro k
    obtain ⟨a1, a2⟩ := ih (by omega)
    obtain ⟨b1, b2⟩ := h.grow i y hi.1 hi.2 (hx.trans hy) (by omega)
    have : Ω * (y + 1 - x) = Ω * (y - x) + Ω := by ring
    omega

/-- The family as inputs of the selectors, all with all sites. -/
theorem Profiles.names (h : Profiles i₀ i₁ X₀ X₁ Ω F) (c₀ c₁ : ℤ) (d : ℕ) : Names i₀ i₁ X₀ X₁ (weightMat ⟨i₀, i₁, X₀, X₁, c₀, c₁, d⟩ F) fun _ => X₀ :=
  ⟨fun i z => ⟨fun k => ⟨(feas_full.1 k).1, (feas_full.1 k).2, (feas_full.1 k).2.1⟩, fun k => feas_full.2 ⟨k.1, k.2.1⟩⟩, fun _ _ _ _ _ => le_rfl,
    fun i t j k it jk o1 o2 => by
      have o1' := feas_full.1 o1; have o2' := feas_full.1 o2
      exact ⟨⟨feas_full.2 ⟨o1'.1, o2'.2⟩, feas_full.2 ⟨o2'.1, o1'.2⟩⟩, rising_full.1 h.ord i t j k o1'.1.1 it o2'.1.2 o2'.2.1 jk o1'.2.2⟩,
    fun i z o1 o2 => (h.grow i z (feas_full.1 o1).1.1 (feas_full.1 o1).1.2 (feas_full.1 o1).2.1 (by have : z + 1 ≤ X₁ := (feas_full.1 o2).2.2; omega)).1⟩

theorem scoreT_sum {f a : Entry} {S S' : BelowHalf.Meet.Shape} {A : Mat} {κ : ℕ} (hf : f.Reads S F κ) (ha : a.Reads S' A κ) {i p x : ℤ} (h1 : S.Feas i x) (h2 : S'.Feas x p) :
    (scoreT f a i p x).val = F i x + A x p ∧ (scoreT f a i p x).cost ≤ 2 * κ := by
  obtain ⟨a1, a2⟩ := hf i x h1
  obtain ⟨b1, b2⟩ := ha x p h2
  simp only [scoreT, val_bind, cost_bind, val_pure, cost_pure, a1, b1, true_and]; omega

/-! ### Live maxima with sites as rows -/

/-- The best rows for the first weights are found for every name, column and interval of sites. -/
def PickOk (pick : Pick) (i₀ i₁ X₀ X₁ c₀ c₁ : ℤ) (F A : Mat) (κ : ℕ) : Prop := ∀ i p s s', i₀ ≤ i → i ≤ i₁ → c₀ ≤ p → p ≤ c₁ → X₀ ≤ s → s ≤ s' → s' ≤ X₁ →
  IsLeast (Winners s s' fun x => F i x + A x p) (pick i p s s').val.1 ∧ IsGreatest (Winners s s' fun x => F i x + A x p) (pick i p s s').val.2 ∧ (pick i p s s').cost ≤ κ

/-- **They start in `≲ 1` time.** -/
theorem siteOld_good : ∃ P : Price, ∀ (n κ d : ℕ) (pick : Pick) (i₀ i₁ X₀ X₁ c₀ c₁ : ℤ) (F A : Mat) (f a : Entry), PickOk pick i₀ i₁ X₀ X₁ c₀ c₁ F A κ → X₀ ≤ X₁ → X₁ - X₀ ≤ n → X₁ - X₀ < 2 ^ d → d ≤ lg n + 1 →
    c₀ ≤ c₁ → c₁ - c₀ ≤ n → Rising (full i₀ i₁ X₀ X₁) F → Rising (full X₀ X₁ c₀ c₁) A → f.Reads (full i₀ i₁ X₀ X₁) F κ → a.Reads (full X₀ X₁ c₀ c₁) A κ →
    ∃ I, (siteOld pick d X₀ X₁ c₀ c₁ f a).Good X₀ X₁ c₀ c₁ i₀ i₁ F A I (P.unit n κ) := by
  obtain ⟨P₀, hP₀⟩ := lineGood
  obtain ⟨P, hP⟩ : DynLIS.CubeBlock.K3.Cheap fun n κ => P₀.unit n κ + κ := by cheap
  refine ⟨P, fun n κ d pick i₀ i₁ X₀ X₁ c₀ c₁ F A f a hp x1 x2 x3 x4 c1 c2 hF hA hf ha => ?_⟩
  have pr := hP n κ
  beta_reduce at pr
  have key : ∀ i, ∃ I : Vec × Sw → (ℤ → ℤ) → Prop, i₀ ≤ i → i ≤ i₁ →
      (lineSolver pick ⟨i, i, X₀, X₁, c₀, c₁, d⟩ f a .nil i X₀ X₁ c₀ c₁).Good (full X₀ X₁ c₀ c₁) A (P₀.unit n κ) I ∧ I (lineStart X₀ X₁).val (F i) ∧ (lineStart X₀ X₁).cost ≤ P₀.unit n κ := fun i => by
    by_cases hi : i₀ ≤ i ∧ i ≤ i₁
    · have sub : Rising (full i i X₀ X₁) F := rising_full.2 fun u v b c h1 h2 h3 h4 h5 h6 => rising_full.1 hF u v b c (hi.1.trans h1) h2 (h3.trans hi.2) h4 h5 h6
      have rf : f.Reads (full i i X₀ X₁) F κ := fun u x k => by
        have k := feas_full.1 k
        exact hf u x (feas_full.2 ⟨⟨hi.1.trans k.1.1, k.1.2.trans hi.2⟩, k.2⟩)
      obtain ⟨I, h⟩ := hP₀ n κ ⟨i, i, X₀, X₁, c₀, c₁, d⟩ pick F A F A f a .nil ⟨⟨le_rfl, by simp⟩, ⟨x1, x2, x3⟩, ⟨c1, c2⟩, x4⟩
        (fun u p s s' k => hp u p s s' (hi.1.trans k.1.1) (k.1.2.trans hi.2) k.2.1.1 k.2.1.2 k.2.2.1 k.2.2.2.1 k.2.2.2.2) sub hA (fun _ _ _ _ _ _ => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩) sub hA rf ha
        i X₀ X₁ c₀ c₁ ⟨⟨le_rfl, le_rfl⟩, ⟨le_rfl, c1⟩, le_rfl, x1, le_rfl⟩ le_rfl c1 le_rfl
      exact ⟨I, fun _ _ => h⟩
    · exact ⟨fun _ _ => True, fun h1 h2 => absurd ⟨h1, h2⟩ hi⟩
  choose I hI using key
  refine ⟨I, ⟨fun i h1 h2 => ?_, fun i h1 h2 => ?_, fun i s h1 h2 h3 h4 => ?_, fun s z h1 h2 h3 h4 => ?_⟩⟩
  · obtain ⟨g, -⟩ := hI i h1 h2
    exact ⟨fun s w G h hG j hj => by obtain ⟨a1, a2, a3, a4⟩ := g.ask s w G h hG j hj; exact ⟨a1, a2, a3, a4.trans (by omega)⟩,
      fun s w h up v v' => by obtain ⟨a1, a2⟩ := g.shift s w h up v v'; exact ⟨a1, a2.trans (by omega)⟩⟩
  · obtain ⟨-, g1, g2⟩ := hI i h1 h2
    exact ⟨g1, g2.trans (by omega)⟩
  · obtain ⟨g1, g2⟩ := hf i s (feas_full.2 ⟨⟨h1, h2⟩, h3, h4⟩)
    exact ⟨g1, g2.trans (by omega)⟩
  · obtain ⟨g1, g2⟩ := ha s z (feas_full.2 ⟨⟨h1, h2⟩, h3, h4⟩)
    exact ⟨g1, g2.trans (by omega)⟩

end RangeLIS.Short
