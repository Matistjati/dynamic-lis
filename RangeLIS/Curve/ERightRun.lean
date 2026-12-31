import RangeLIS.Curve.ERightCell

/-!
# E3, first change: one layer of a small high cell through its life

**Paper:** `lem:right`.

`split`: the scores of a version are those of its date.  **`layer_life`**: (36) for a layer: the birth of its selector, the sum of all its events so far, and the question to any version, for `≲ 1 + min(D, r)`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Few

open Steps WaveLIS
open RangeLIS.BelowHalf (band layersS mem_band sorted_band)
open RangeLIS.BelowHalf.Piece (Turns Keep Imported winOf)
open RangeLIS.Curve.Little
open RangeLIS.Curve.Rates (Selector buildT eventT Largest SelectorGood)
open DynLIS.CubeOuter (Price)

variable {σs σl : Type} {K : Kit σs σl} {V : Keep σs σl} {PL PS P : Price} {q : Site} {e : Item} {c : High σl} {E : Fast} {Z : ℕ → List Point} {act : ℕ → Act} {s₀ now k : ℕ}
  {date : ℕ → ℕ} {ver : ℕ → List (LayVer σl)} {sel : ℕ → List Selector}

theorem holds_band {Y : List Point} (h : q.spot.Holds Y) (l w : ℤ) : q.spot.Holds (band Y l w) :=
  ⟨sorted_band h.sorted _ _, h.heights.sublist (List.filter_sublist.map _), fun z hz => h.inside z (mem_band.1 hz).1, (List.length_filter_le _ _).trans h.size⟩

theorem HighIs.date_in (H : HighIs V q c Z act s₀ now k date ver) {i : ℕ} (hi : i ≤ c.log.size) : s₀ ≤ date i ∧ date i ≤ now :=
  ⟨H.track.zero ▸ H.track.is.mono.monotone (Nat.zero_le _), H.track.past i hi⟩

theorem HighIs.holds (H : HighIs V q c Z act s₀ now k date ver) (hs : Story q Z act s₀ now) {i : ℕ} (hi : i ≤ c.log.size) : q.spot.Holds (spanAt Z c.t date i) :=
  holds_band (hs.holds (H.date_in hi).1 (H.date_in hi).2) _ _

/-- The longest chain of a version. -/
theorem HighIs.short (H : HighIs V q c Z act s₀ now k date ver) (hs : Story q Z act s₀ now) (T : Fit q (Z s₀) e c) (hq : evs (evAll act) s₀ now ≤ q.quota) {i : ℕ} (hi : i ≤ c.log.size) :
    DynLIS.lis ((band (spanAt Z c.t date i) c.t.l c.t.w).map Prod.snd) ≤ 2 * lam e := by
  obtain ⟨d1, d2⟩ := H.date_in hi
  have a := span_life hs c.t d1 d2
  have b := evs_le (evT_le c.t act) s₀ (date i)
  have b' := evs_mono (evAll act) d1 d2
  have g : DynLIS.lis ((band (Z s₀) c.t.l c.t.w).map Prod.snd) = lam e := by unfold lam; rw [T.pts, T.term]
  have := T.scale.2.1
  unfold spanAt
  rw [band_twice]
  omega

theorem FastIs.len (F : FastIs K q e c E act s₀ now date ver sel) (H : HighIs V q c Z act s₀ now k date ver) : ∀ i ≤ c.log.size, (sel i).length = c.lays.length := by
  intro i
  induction i with
  | zero => intro _; rw [F.first]; exact (starts_val K q c.t E.D c.lays (ver 0) (H.len 0 (Nat.zero_le _))).1
  | succ i ih => intro hi; rw [F.next i (by omega)]; exact (turns_spec K q c.t E.D c.lays (ver (i + 1)) (sel i) (H.len _ hi) (ih (by omega))).1

/-- The entry of a list of the right length. -/
theorem entry {α : Type} {L : ℕ → List α} {N len γ : ℕ} (h : ∀ i ≤ N, (L i).length = len) (hγ : γ < len) : ∃ f : ℕ → α, ∀ i ≤ N, (L i)[γ]? = some (f i) := by
  have a₀ := (L 0)[γ]'(by rw [h 0 (Nat.zero_le _)]; exact hγ)
  refine ⟨fun i => (L i)[γ]?.getD a₀, fun i hi => ?_⟩
  have : γ < (L i).length := by rw [h i hi]; exact hγ
  simp [List.getElem?_eq_getElem this]

/-- **One layer.** -/
theorem layer_life (hP : SelectorGood P) (hK : Imported K V PL PS) (hq : q.Good) (hs : Story q Z act s₀ now) (hl : evs (evAll act) s₀ now ≤ q.quota) (T : Fit q (Z s₀) e c) (hn : (Z s₀).length ≤ q.n)
    (H : HighIs V q c Z act s₀ now k date ver) (F : FastIs K q e c E act s₀ now date ver sel) {γ : ℕ} {l : Lay} (hγ : c.lays[γ]? = some l) :
    let u := P.unit q.n (PL.unit q.n 0 + 1); let r := l.ps.size; let N := c.log.size
    (∀ v, (ver 0)[γ]? = some v → (buildT E.D (legsOf K q l v.st) (geoOf c.t l)).cost ≤ u * (1 + r + 2 * lam e)) ∧
    ∑ i ∈ Finset.range N, turnCost K q c.t E.D c.lays[γ]? (ver (i + 1))[γ]? (sel i)[γ]? ≤ N * (2 * r + 3) + u * (N * (1 + r) + N / E.D * (1 + r + 2 * lam e)) ∧
    ∀ i ≤ N, ∃ v s, (ver i)[γ]? = some v ∧ (sel i)[γ]? = some s ∧ ∀ x j, c.t.Has x j → let o := s.askT E.D (legsOf K q l v.st) (geoOf c.t l) x j
      Largest (fun p => (1 ≤ p ∧ p ≤ (r : ℤ)) ∧ x ≤ hOf l p ∧ hOf l p ≤ j) (fun p => firstOf q l (spanAt Z c.t date i) x p + secondOf q l (spanAt Z c.t date i) p j) o.val ∧
        o.cost ≤ u * (1 + min E.D r) := by
  intro u r N
  obtain ⟨g1, g2⟩ := List.getElem?_eq_some_iff.1 hγ
  obtain ⟨L1, L2⟩ := T.layer l (g2 ▸ List.getElem_mem g1)
  rw [← T.term] at L1
  have R : Room q c.t := T.term ▸ T.room
  have S1 : 1 ≤ q.S := by have := hq.bins; omega
  obtain ⟨t1, t2, t3, t4⟩ := T.scale
  obtain ⟨⟨d1, d2⟩, -⟩ := few_numbers S1 (show 1 ≤ q.M by have := hq.bins; omega) F.D t1 t3 L2
  obtain ⟨v, hv⟩ := entry H.len g1
  obtain ⟨s, hs'⟩ := entry (F.len H) g1
  have st0 := starts_val K q c.t E.D c.lays (ver 0) (H.len 0 (Nat.zero_le _))
  obtain ⟨p1, p2, p3⟩ := life (P := P) hP (n := q.n) (κ := PL.unit q.n 0 + 1) (D := E.D) (ℓ := 2 * lam e) (N := N) (g := geoOf c.t l) (h := hOf l) (A := fun i => firstOf q l (spanAt Z c.t date i))
    (C := fun i => secondOf q l (spanAt Z c.t date i)) (a := fun i => (spreadT r 0 (v (i + 1)).VA).val) (c := fun i => (spreadT r 0 (v (i + 1)).VC).val) (R := fun i => legsOf K q l (v i).st) (sel := s) d1
    (geo_ok L1 R) (Int.natCast_nonneg _) (fun i hi => scores_of L1 R (H.holds hs hi).sorted (H.short hs T hl hi))
    (fun i hi => by
      obtain ⟨a, -, h⟩ := H.state i hi γ l (v i) hγ (hv i hi)
      exact reads_of hK S1 L1 R (by rw [spanAt, band_twice]; exact h))
    (fun i hi => by
      obtain ⟨up, z, h⟩ := H.turned i hi
      exact change_of L1 (h γ l (v (i + 1)) hγ (hv (i + 1) hi)) (H.holds hs hi.le) (H.holds hs hi))
    (by have := st0.2 γ l (v 0) hγ (hv 0 (Nat.zero_le _)); rw [← F.first, hs' 0 (Nat.zero_le _)] at this; exact Option.some.inj this)
    (fun i hi => by
      have := (turns_spec K q c.t E.D c.lays (ver (i + 1)) (sel i) (H.len _ hi) (F.len H i hi.le)).2.1 γ l (v (i + 1)) (s i) hγ (hv (i + 1) hi) (hs' i hi.le)
      rw [← F.next i hi, hs' (i + 1) hi] at this; exact Option.some.inj this)
    ⟨by have := R.wide; have := R.Z; have := R.X; change c.t.h - c.t.l ≤ _; omega, by have := R.wide; have := R.Z; have := R.X; change c.t.w - c.t.v ≤ _; omega, show (l.ps.size : ℤ) ≤ q.n by exact_mod_cast L1.some.2⟩
    (d2.trans (t3.trans (t4.trans hn)))
  refine ⟨fun w hw => ?_, ?_, fun i hi => ⟨v i, s i, hv i hi, hs' i hi, fun x j hx => ?_⟩⟩
  · rw [hv 0 (Nat.zero_le _)] at hw
    obtain rfl := Option.some.inj hw
    exact p1
  · refine le_trans ?_ (Nat.add_le_add_left p2 _)
    rw [show N * (2 * r + 3) = ∑ _i ∈ Finset.range N, (2 * r + 3) by simp, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    obtain ⟨up, z, h⟩ := H.turned i hi
    have h := h γ l (v (i + 1)) hγ (hv (i + 1) hi)
    have c1 := h.one.marked.2.1
    have c2 := h.two.marked.2.1
    rw [hγ, hv (i + 1) hi, hs' i hi.le]
    change 1 + (_ + (_ + _)) ≤ (2 * l.ps.size + 3) + _
    simp only [r]
    generalize (eventT E.D (legsOf K q l (v (i + 1)).st) (geoOf c.t l) (s i) _ _).cost = w
    omega
  · obtain ⟨x1, x2, j1, j2, -⟩ := hx
    exact p3 i hi x j x1 x2 j1 j2

end RangeLIS.Curve.Few
