import RangeLIS.Curve.PCrossTest
import RangeLIS.Curve.QRawFinal

/-!
# lem:dates and thm:two-dates as one chain: **`dates_certified`**, **`dates_two_dates`**

**Paper:** `def:certified`, `lem:term-tests`, `lem:dates`.

`dates_certified`: the program of lem:dates (`gapT`), with its flags and its time, gives `Certified` (def:certified) for every box that it does not flag.  `dates_two_dates`: a product with the group as one factor, all others certified; if the test of the group passes and `g² - g¹` is the same at the feasible corners, it is constant on the box.

The proof follows `rawT_at` and `group_test_good`, but keeps the listed cell (`TestIn`).
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Text

open RangeLIS.BelowHalf.Meet (Mat Shape)
open DynLIS.CubeOuter (Price)
open Steps

variable {ι : Type}

/-- The listed high cells. -/
def Listed' (R : RawS ι) (lay : ι → Layer) (c : Cell) : Prop := ∃ h ∈ R.high, c = h.cell lay

theorem TestIn.mono {K K' : Cell → Prop} {f : Factor} {B : Bool → Box} (hK : ∀ c, K c → K' c) (h : TestIn K f B) : TestIn K' f B := by
  cases h with
  | plain h => exact .plain h
  | same c con h0 h1 h2 h3 h4 => exact .same c con (hK c h0) h1 h2 h3 h4
  | edge d c h0 h1 h2 h3 h4 h5 => exact .edge d c (hK c h0) h1 h2 h3 h4 (h5.imp id fun ⟨c', g, h⟩ => ⟨c', hK c' g, h⟩)

/-- The two results add up (`TestAt.add`), for the same cells. -/
theorem TestIn.add {K : Cell → Prop} {f : Factor} {m : Mat} {B : Bool → Box} (hZ : ∀ c, K c → ∀ x j, c.box.Has x j → m x j = 0) (hB : ∀ d, Ends f.F (B d)) (hm : ∀ d, FlatOn f.F m (B d))
    (h : TestIn K (f.less m) B) : TestIn K f B := by
  have e : ∀ x j, f.gain x j = (f.less m).gain x j + m x j := fun x j => by rw [less_gain]; ring
  cases h with
  | plain h => exact .plain fun d => (h d).add e (hm d)
  | same c con h0 h1 h2 h3 h4 =>
    have ag : ∀ d x j, c.box.Has x j → f.M d x j = (f.less m).M d x j := fun d x j hx => (less_at (hZ _ h0 x j hx) d).symm
    refine .same c con h0 (Cell.Good.agree (f := f.less m) (fun _ _ => Iff.rfl) ag h1) h2 ⟨fun d e γ s hs => ?_, h3.many⟩ h4
    have h5 := h3.right d e γ s hs
    have h6 : c.box.Has (if e then (B d).r₂ else (B d).r₁) (if e then (B d).c₂ else (B d).c₁) := by
      obtain ⟨⟨g1, g2⟩, g3, g4⟩ := hB d
      cases e
      · exact h2 d _ _ ⟨⟨le_rfl, g1⟩, le_rfl, g2⟩ g3
      · exact h2 d _ _ ⟨⟨g1, le_rfl⟩, g2, le_rfl⟩ g4
    simpa only [hits_agree (ag d _ _ h6)] using h5
  | edge d c h0 h1 h2 h3 h4 h5 =>
    refine .edge d c h0 h1 h2 h3 (h4.add e (hZ c h0) (hB d) h2) ?_
    rcases h5 with h5 | ⟨c', g0, g1, g2, g3, g4⟩
    · exact Or.inl (h5.add e (hm _))
    · exact Or.inr ⟨c', g0, g1, g2, g3, g4.add e (hZ c' g0) (hB _) g2⟩

variable [DecidableEq ι] {R : RawS ι} {f : Factor} {lay : ι → Layer} {κ q : ℕ} {φ P : UsualS → ℕ} {ψ e P' : HighS ι → ℕ}

/-- `test_of`, with the listed cell. -/
theorem test_in (hR : R.Good f lay κ q φ P ψ e P') {x : Case (Notes ι)} (S : Sound R f lay q x) (hu : ∀ z ∈ R.usual, ∀ d, meets (x.box d) z.box = true → within (x.box d) z.box = true ∧ FlatOn f.F f.gain (x.box d))
    (ha : ∀ h ∈ R.high, ∀ d, meets (x.box d) h.box = true → within (x.box d) h.box = true ∧ (within (x.box !d) h.box = false → Lines f.gain (x.box d) h.box))
    (hb : ∀ h ∈ R.high, (∀ d, within (x.box d) h.box = true) → ∀ l ∈ h.layers, ∀ s : Bool → Bool → ℤ, (∀ d e, List.lookup l.name (x.note d e) = some (s d e)) →
      ∀ d, FlatOn (lay l.name).FA (lay l.name).first.gain ⟨(x.box d).r₁, (x.box d).r₂, s d false, s d true⟩ ∧ FlatOn (lay l.name).FC (lay l.name).last.gain ⟨s d false, s d true, (x.box d).c₁, (x.box d).c₂⟩) : TestIn (Listed' R lay) f x.box := by
  have flat : ∀ d, (∀ h ∈ R.high, ¬ within (x.box d) h.box = true) → FlatOn f.F f.gain (x.box d) := fun d hd => by
    by_cases hz : ∃ z ∈ R.usual, meets (x.box d) z.box = true
    · obtain ⟨z, h1, h2⟩ := hz; exact (hu z h1 d h2).2
    · push Not at hz
      exact ⟨0, fun p j hx hF => hR.rest p j hF (fun z hz' => off_meets (hz z hz') hx) fun h hh => off_meets (fun g => hd h hh (ha h hh d g).1) hx⟩
  have fullc : ∀ h ∈ R.high, ∀ p j, h.box.Has p j → f.F p j := fun h hh => (hR.cells h hh).full
  by_cases both : ∃ h ∈ R.high, ∀ d, within (x.box d) h.box = true
  · obtain ⟨h, hh, hin⟩ := both
    have cor : ∀ d (e : Bool), h.box.Has (if e then (x.box d).r₂ else (x.box d).r₁) (if e then (x.box d).c₂ else (x.box d).c₁) := fun d e => by
      have h1 := hin d; have h2 := (S.ends d).1
      simp only [within, decide_eq_true_eq] at h1
      cases e
      · exact ⟨⟨h1.1.1, h2.1.trans h1.1.2⟩, h1.2.1, h2.2.trans h1.2.2⟩
      · exact ⟨⟨h1.1.1.trans h2.1, h1.1.2⟩, h1.2.1.trans h2.2, h1.2.2⟩
    refine .same (h.cell lay) (fun d e γ => List.lookup (h.layers.get γ).name (x.note d e)) ⟨h, hh, rfl⟩ (hR.cells h hh) (fun d => within_inside (hin d)) ⟨fun d e γ s hs => ?_, fun d e => ?_⟩ fun γ s hs d => ?_
    · exact ((S.note d e).2 h hh (cor d e)).1 _ (List.get_mem _ _) s hs
    · exact ((S.note d e).2 h hh (cor d e)).2
    · exact hb h hh hin _ (List.get_mem _ _) s hs d
  · push Not at both
    have side : ∀ d, ∀ h ∈ R.high, within (x.box d) h.box = true → Misses f.F (x.box !d) h.box ∧ Lines f.gain (x.box d) h.box := fun d h hh hin => by
      have out : ¬ within (x.box !d) h.box = true := fun g => by
        obtain ⟨d', hd'⟩ := both h hh
        rcases Bool.eq_or_eq_not d' d with e | e
        · exact hd' (e ▸ hin)
        · exact hd' (e ▸ g)
      exact ⟨fun p j hx _ => off_meets (fun g => out (ha h hh (!d) g).1) hx, (ha h hh d (within_meets (S.ends d).1 hin)).2 (by simpa using out)⟩
    by_cases h0 : ∃ h ∈ R.high, within (x.box false) h.box = true
    · obtain ⟨h, hh, hin⟩ := h0
      obtain ⟨h1, h2⟩ := side false h hh hin
      refine .edge false (h.cell lay) ⟨h, hh, rfl⟩ (fullc h hh) (within_inside hin) h1 h2 ?_
      by_cases h3 : ∃ h ∈ R.high, within (x.box true) h.box = true
      · obtain ⟨h', hh', hin'⟩ := h3
        exact Or.inr ⟨h'.cell lay, ⟨h', hh', rfl⟩, fullc h' hh', within_inside hin', side true h' hh' hin'⟩
      · push Not at h3; exact Or.inl (flat true h3)
    · push Not at h0
      by_cases h3 : ∃ h ∈ R.high, within (x.box true) h.box = true
      · obtain ⟨h', hh', hin'⟩ := h3
        obtain ⟨h1, h2⟩ := side true h' hh' hin'
        exact .edge true (h'.cell lay) ⟨h', hh', rfl⟩ (fullc h' hh') (within_inside hin') h1 h2 (Or.inl (flat false h0))
      · push Not at h3
        refine .plain fun d => ?_
        cases d
        · exact flat false h0
        · exact flat true h3

/-- `rawT_at`, with the listed cells: only that the answers are right. -/
theorem raw_in (hR : R.Good f lay κ q φ P ψ e P') {L : List (Case (Notes ι))} (ok : ∀ x ∈ L, Sound R f lay q x) (o : L.Pairwise Case.Before) :
    List.Forall₂ (fun x t => t = true → TestIn (Listed' R lay) f x.box) L (rawT R L).val := by
  have w : Whole L := fun x hx d => ((ok x hx).ends d).1
  rw [(rawT_val R L).1]
  refine List.forall₂_iff_get.2 ⟨by simp, fun i hi hi' ht => ?_⟩
  rw [List.get_eq_getElem, List.getElem_map, List.getElem_range', Nat.zero_add, Nat.one_mul] at ht
  have hn : i ∉ (failsT R L.toArray).val := fun g => by rw [ite_eq_left g] at ht; exact absurd ht Bool.false_ne_true
  simp only [failsT, val_bind, val_appendL, List.mem_append, not_or] at hn
  obtain ⟨n1, n2, n3, n4, n5⟩ := hn
  refine test_in hR (ok _ (List.getElem_mem hi)) (fun z hz d => ?_) (fun h hh d => ?_) fun h hh => (bothT_spec hR hh ok w o).2.2 i hi (gather_mem n5 h hh)
  · cases d
    · exact (usualT_spec hR hz w o false).2.2 i hi (gather_mem n1 z hz)
    · exact (usualT_spec hR hz w o true).2.2 i hi (gather_mem n2 z hz)
  · cases d
    · exact (aloneT_spec hR hh w o false).2.2 i hi (gather_mem n3 h hh)
    · exact (aloneT_spec hR hh w o true).2.2 i hi (gather_mem n4 h hh)

/-! ### lem:dates and thm:two-dates -/

/-- **What lem:dates is given** for the group as the factor `f` between two dates (the hypotheses of `MText.lem_dates`), and what the text knows of a high rectangle that lives at both dates (`CellText`: `Q ≥ 320`, dense for `η`). -/
structure Dated (f : Factor) (G : History) (Q : Services) (serve : Term → Steps (TermS ι)) (lay : ι → Layer) (η : ℝ) (w κ φ q n u t : ℕ) (PC : Term → ℕ) : Prop where
  good : G.Good w
  services : Q.Good G n κ φ PC
  le : u ≤ t
  between : Between f G u t
  terms : ∀ C, Lasting G u t C → (serve C).cost ≤ κ ∧ TermOk f lay κ φ q C (PC C) (G.count C.dom u t) (serve C).val
  range : 4 * (G.e - G.d) + 1 ≤ n
  events : seen G w u t ≤ n
  cells : ∀ C, Lasting G u t C → ∀ h, (serve C).val = .high h → CellText η f (h.cell lay)

variable {G : History} {Q : Services} {serve : Term → Steps (TermS ι)} {η : ℝ} {w φ n u t : ℕ} {PC : Term → ℕ}

/-- The answers of the program of lem:dates, with the cells. -/
theorem gap_in (H : Dated f G Q serve lay η w κ φ q n u t PC) {L : List (Case (Notes ι))} (ok : ∀ x ∈ L, x.Ok (fun _ => f) (fun _ => GroupNote Q serve G.y u t f lay q) 0) (o : L.Pairwise Case.Before) :
    List.Forall₂ (fun x s => s = true → TestIn (CellText η f) f x.box) L (gapT Q serve G.y u t L).val := by
  obtain ⟨Cs, ⟨n1, n2⟩, p1, -, p3, -⟩ := listedT_spec H.good H.services H.le H.events fun C hC => (H.terms C hC).1
  have hT := fun C hC => (H.terms C hC).2
  have g1 := raws_good H.good H.le H.between n1 n2 hT p1 p3
  have hF := H.between.dom
  have a1 := (quietT_spec H.good H.services H.le hF H.range H.events false (fun x hx => (ok x hx).ends false) o).1
  have b1 := (quietT_spec H.good H.services H.le hF H.range H.events true (fun x hx => (ok x hx).ends true) o).1
  have own : ∀ h ∈ (listedT Q serve G.y u t).val.high, ∃ C, Lasting G u t C ∧ (serve C).val = .high h := fun h hh => by
    obtain ⟨C, hC, hv⟩ := List.mem_map.1 (p1.mem_iff.1 ((mem_all.2 h).1 hh))
    exact ⟨C, (n2 C).1 hC, hv⟩
  have z0 : ∀ h ∈ (listedT Q serve G.y u t).val.high, ∀ x j, h.box.Has x j → G.lost u t x j = 0 := fun h hh x j hx => by
    obtain ⟨C, hl, hv⟩ := own h hh
    have ht : TermOk f lay κ φ q C (PC C) (G.count C.dom u t) (.high h) := hv ▸ hT C hl
    have hb : h.box = C.dom := ht.1
    have hf := ht.2.1.1.full x j hx
    exact lasting_lost H.good hl ⟨hb ▸ hx, ((hF x j).1 hf).2.1⟩
  have snd : ∀ x ∈ L, Sound (listedT Q serve G.y u t).val (f.less (G.lost u t)) lay q x := fun x hx => by
    have tr : ∀ d x' j con, NoteOk (listedT Q serve G.y u t).val f lay q d x' j con → NoteOk (listedT Q serve G.y u t).val (f.less (G.lost u t)) lay q d x' j con := fun d x' j con ⟨h1, h2⟩ =>
      ⟨h1, fun h hh hx' => ⟨fun l hl s hs' => by simpa only [hits_agree (less_at (z0 h hh x' j hx') d)] using (h2 h hh hx').1 l hl s hs', (h2 h hh hx').2⟩⟩
    refine ⟨(ok x hx).ends, fun d e => ?_⟩
    cases e
    · exact tr _ _ _ _ ((ok x hx).low d)
    · exact tr _ _ _ _ ((ok x hx).high d)
  have c1 := raw_in g1 snd o
  have ev : (gapT Q serve G.y u t L).val = List.zipWith (fun a b => a && b) (List.zipWith (fun a b => a && b) (quietT Q G.y u t false L).val (quietT Q G.y u t true L).val) (rawT (listedT Q serve G.y u t).val L).val := by
    rw [← (zipT_spec (fun a b : Bool => a && b) _ _).1, ← (zipT_spec (fun a b : Bool => a && b) _ _).1]; simp only [gapT, val_bind]
  have m1 := (both_forall a1 b1 c1).1
  rw [ev]
  refine List.forall₂_iff_get.2 ⟨m1.length_eq, fun i hi hi' ht => ?_⟩
  obtain ⟨h1, h2, h3⟩ := (List.forall₂_iff_get.1 m1).2 i hi hi' ht
  refine (h3.add ?_ (ok _ (List.get_mem L ⟨i, hi⟩)).ends fun d => ?_).mono ?_
  · rintro c ⟨h, hh, rfl⟩; exact z0 h hh
  · cases d
    · exact h1
    · exact h2
  · rintro c ⟨h, hh, rfl⟩
    obtain ⟨C, hl, hv⟩ := own h hh
    exact H.cells C hl h hv

/-- **lem:dates**, with def:certified itself: "Then all tests of def:certified for the group are made in `≲ 1 + ℓ + k + Σ P` time with `≲ k` flags."  A box that is not flagged is certified.  `η ≤ 1/343`, `Q ≥ 320`. -/
theorem dates_certified : ∃ P : Price, ∀ (ι : Type) [DecidableEq ι] (A : Shape) (τ : Bool → Mat) (G : History) (Q : Services) (serve : Term → Steps (TermS ι)) (lay : ι → Layer) (η : ℝ) (w κ φ q n u t : ℕ) (PC : Term → ℕ),
    η ≤ 1 / 343 → Dated ⟨A.Feas, τ⟩ G Q serve lay η w κ φ q n u t PC → ∀ L : List (Case (Notes ι)), (∀ x ∈ L, x.Ok (fun _ => ⟨A.Feas, τ⟩) (fun _ => GroupNote Q serve G.y u t ⟨A.Feas, τ⟩ lay q) 0) → L.Pairwise Case.Before →
      let r := gapT Q serve G.y u t L
      List.Forall₂ (fun x s => s = true → Certified A τ η x.box) L r.val ∧ r.val.countP (fun s => !s) ≤ 40 * (q + 1) * (φ + 1) * seen G w u t ∧
        r.cost ≤ P.unit n κ * (q + 1) ^ 2 * (L.length + 1) + P.unit n κ * (q + 1) ^ 2 * (seen G w u t + G.used PC u t u + G.used PC u t t + 1) := by
  refine ⟨groupTestGood.1, fun ι _ A τ G Q serve lay η w κ φ q n u t PC hη H L ok o => ⟨?_, ?_⟩⟩
  · have g := gap_in H ok o
    refine List.forall₂_iff_get.2 ⟨g.length_eq, fun i hi hi' hs => ?_⟩
    exact certified_of_test hη (ok _ (List.get_mem L ⟨i, hi⟩)).ends ((List.forall₂_iff_get.1 g).2 i hi hi' hs)
  · exact (groupTestGood.2 ι (fun _ => ⟨A.Feas, τ⟩) 0 G w κ φ q n u t PC Q serve lay H.good H.services H.le H.between H.terms H.range H.events L ok o).2

/-- **lem:dates and thm:two-dates in one chain.**  A product of `m` factors; the factor `k` is the group, the others are certified (a factor without events is, by).  If the program of lem:dates does not flag the box number `i`, whose corridor boxes at the factor `k` are those of the four least paths, and `g² - g¹` has the same value at all feasible corners, then it is constant on all feasible pairs of the box. -/
theorem dates_two_dates {A : ℕ → Shape} {σ : Bool → ℕ → Mat} {m k : ℕ} {b : Box} {lo hi : Bool → ℕ → ℤ} (h : Known A σ m b lo hi) (hη : η ≤ 1 / 343)
    (H : Dated ⟨(A k).Feas, fun d => σ d k⟩ G Q serve lay η w κ φ q n u t PC) (others : ∀ f < m, f ≠ k → Certified (A f) (fun d => σ d f) η (shade lo hi f))
    {L : List (Case (Notes ι))} (ok : ∀ x ∈ L, x.Ok (fun _ => ⟨(A k).Feas, fun d => σ d k⟩) (fun _ => GroupNote Q serve G.y u t ⟨(A k).Feas, fun d => σ d k⟩ lay q) 0) (o : L.Pairwise Case.Before)
    {i : ℕ} (hL : i < L.length) (box : L[i].box = shade lo hi k) (pass : (gapT Q serve G.y u t L).val[i]? = some true)
    (corners : ∃ c, ∀ i z, (i = b.r₁ ∨ i = b.r₂) → (z = b.c₁ ∨ z = b.c₂) → Feasible A m i z → grow A σ m i z = c) : ∃ c, ∀ i z, b.Has i z → Feasible A m i z → grow A σ m i z = c := by
  refine thm_two_dates (η := η) h (fun f hf => ?_) corners
  by_cases e : f = k
  · subst e
    obtain ⟨hi', ht⟩ := List.getElem?_eq_some_iff.1 pass
    have g := (List.forall₂_iff_get.1 (gap_in H ok o)).2 i hL hi' ht
    rw [List.get_eq_getElem, box] at g
    exact certified_of_test hη (fun d => h.ends hf d) g
  · exact others f hf e

end RangeLIS.Curve.Text
