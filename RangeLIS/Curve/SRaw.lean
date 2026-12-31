import RangeLIS.Curve.SRawLayer

/-!
# S4, one raw factor: all terms

**Paper:** `lem:flags`, `lem:term-tests`.

`bothT_spec`: "both date boxes in the same listed high cell".  `share`: "Each surviving box belongs to at most one listed cell per date in one factor", so the parts that are read add up to the length of the list.  `test_of`: a place that no term returns has passed.  `failsT_spec`: the number of failures (as in `raw_count`) and the price.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open RangeLIS.BelowHalf.Meet (Shape Mat)
open Steps

variable {ι : Type} [DecidableEq ι] {R : RawS ι} {f : Factor} {lay : ι → Layer} {κ q : ℕ} {φ P : UsualS → ℕ} {ψ e P' : HighS ι → ℕ}

/-! ### Both dates in one cell -/

theorem bothT_spec (hR : R.Good f lay κ q φ P ψ e P') {h : HighS ι} (hh : h ∈ R.high) {L : List (Case (Notes ι))} (ok : ∀ x ∈ L, Sound R f lay q x) (w : Whole L) (o : L.Pairwise Case.Before) :
    ((bothT L.toArray h).val.length ≤ h.layers.length * (4 * ψ h) ∧ (bothT L.toArray h).val.length ≤ q * (4 * L.countP (fun x => within (x.box false) h.box))) ∧
      (bothT L.toArray h).cost ≤ 8 * (Nat.log 2 (L.length + 1) + 2) + 2 * L.countP (fun x => within (x.box false) h.box) + 11 + q * (L.countP (fun x => within (x.box false) h.box) * (4 * q + 4 * κ + 20) + 4 * κ + 4 * P' h + 14) ∧
        ∀ (i : ℕ) (hi : i < L.length), i ∉ (bothT L.toArray h).val → (∀ d, within (L[i].box d) h.box = true) → ∀ l ∈ h.layers, ∀ s : Bool → Bool → ℤ, (∀ d e, List.lookup l.name (L[i].note d e) = some (s d e)) →
          ∀ d, FlatOn (lay l.name).FA (lay l.name).first.gain ⟨(L[i].box d).r₁, (L[i].box d).r₂, s d false, s d true⟩ ∧ FlatOn (lay l.name).FC (lay l.name).last.gain ⟨s d false, s d true, (L[i].box d).c₁, (L[i].box d).c₂⟩ := by
  obtain ⟨n1, n2⟩ := near_spec w o false h.box
  have n3 := near_len o false h.box
  have n5 := (part_len L false h.box fun x => within (x.box false) h.box && within (x.box true) h.box).trans (List.countP_mono_left (q := fun x => within (x.box false) h.box) fun x _ h => (Bool.and_eq_true _ _ ▸ h).1)
  simp only [bothT, val_bind, cost_bind]
  generalize rangeT L.toArray false h.box = r at n1 n2 ⊢
  generalize segT L.toArray r.val.1 (r.val.2 - r.val.1) = S at n1 n2 ⊢
  simp only [val_filterL, cost_filterL, n1]
  obtain ⟨W, hW⟩ : ∃ W, W = (nearL L false h.box).filter fun x => within (x.2.box false) h.box && within (x.2.box true) h.box := ⟨_, rfl⟩
  rw [← hW] at n5 ⊢
  have IB : InBoth R f lay q h.box W := by
    rw [hW]
    refine ⟨fun x hx => ok _ (enum_of (List.mem_filter.1 (List.mem_filter.1 hx).1).1), fun x hx d => ?_, ((enum_pair o).filter _).filter _⟩
    have := Bool.and_eq_true _ _ ▸ (List.mem_filter.1 hx).2
    cases d
    · exact this.1
    · exact this.2
  have T := fun l (hl : l ∈ h.layers) => layerT_spec hR hh hl IB
  have g1 := gather_len (g := layerT W) (Z := h.layers) (l := fun _ => 4 * ψ h) fun l hl => (T l hl).1.1
  have g2 := gather_len (g := layerT W) (Z := h.layers) (l := fun _ => 4 * W.length) fun l hl => (T l hl).1.2
  have g3 := gather_cost (g := layerT W) (Z := h.layers) (c := fun _ => W.length * (4 * q + 4 * κ + 16) + 4 * κ + 4 * P' h + 12 + 4 * W.length + 2) fun l hl => by have := (T l hl).1.2; have := (T l hl).2.1; omega
  have g4 := fun i => gather_mem (g := layerT W) (Z := h.layers) (i := i)
  generalize gatherT (layerT W) h.layers = G at g1 g2 g3 g4 ⊢
  rw [List.map_const', List.sum_replicate, smul_eq_mul] at g1 g2 g3
  generalize hw : L.countP (fun x => within (x.box false) h.box) = m at n3 n5 ⊢
  have few := hR.few h hh
  refine ⟨⟨g1, g2.trans (Nat.mul_le_mul few (by omega))⟩, ?_, fun i hi hn hin l hl => ?_⟩
  · have e1 : W.length * (4 * q + 4 * κ + 16) ≤ m * (4 * q + 4 * κ + 16) := Nat.mul_le_mul_right _ n5
    have e2 : m * (4 * q + 4 * κ + 20) = m * (4 * q + 4 * κ + 16) + 4 * m := by ring
    have e3 := Nat.mul_le_mul few (show W.length * (4 * q + 4 * κ + 16) + 4 * κ + 4 * P' h + 12 + 4 * W.length + 2 ≤ m * (4 * q + 4 * κ + 20) + 4 * κ + 4 * P' h + 14 by omega)
    omega
  · have hmem : (i, L[i]) ∈ W := by
      rw [hW]
      exact List.mem_filter.2 ⟨near_mem hi (within_meets (w _ (List.getElem_mem hi) false) (hin false)), by simp [hin false, hin true]⟩
    exact (T l hl).2.2 _ hmem (g4 i hn l hl)

/-! ### Disjoint terms -/

theorem count_swap {α β : Type} (p : β → α → Bool) (Z : List β) : ∀ L : List α, (Z.map fun z => L.countP (p z)).sum = (L.map fun x => Z.countP fun z => p z x).sum
  | [] => by simp
  | x :: L => by
    have ih := count_swap p Z L
    rw [List.map_cons, List.sum_cons, ← ih]
    clear ih
    induction Z with
    | nil => rfl
    | cons z Z ih =>
      simp only [List.map_cons, List.sum_cons, List.countP_cons] at ih ⊢
      omega

/-- "Each surviving box belongs to at most one listed cell per date in one factor." -/
theorem share {F : ℤ → ℤ → Prop} {Z : List Box} (ap : Z.Pairwise fun z z' => ∀ x j, F x j → z.Has x j → ¬ z'.Has x j) {L : List (Case (Notes ι))} (d : Bool) (hL : ∀ x ∈ L, Ends F (x.box d)) :
    (Z.map fun z => L.countP fun x => within (x.box d) z).sum ≤ L.length := by
  rw [count_swap (fun z (x : Case (Notes ι)) => within (x.box d) z)]
  have one : ∀ x ∈ L, Z.countP (fun z => within (x.box d) z) ≤ 1 := fun x hx => by
    have h := hL x hx
    have has : ∀ z, within (x.box d) z = true → z.Has (x.box d).r₁ (x.box d).c₁ := fun z hz => by
      have := h.1
      simp only [within, decide_eq_true_eq] at hz
      exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
    clear hL
    induction Z with
    | nil => simp
    | cons z Z ih =>
      rw [List.pairwise_cons] at ap
      rw [List.countP_cons]
      by_cases g : within (x.box d) z = true
      · have : Z.countP (fun z => within (x.box d) z) = 0 := List.countP_eq_zero.2 fun z' hz' g' => ap.1 z' hz' _ _ h.2.1 (has z g) (has z' g')
        rw [this, if_pos g]
      · rw [if_neg g]; exact ih ap.2
  have := List.sum_le_card_nsmul (L.map fun x => Z.countP fun z => within (x.box d) z) 1 fun y hy => by obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy; exact one x hx
  simpa using this

/-! ### A place that no term returns -/

theorem off_meets {b z : Box} (h : ¬ meets b z = true) {x j : ℤ} (hx : b.Has x j) : ¬ z.Has x j := fun hz => h (by
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hx; obtain ⟨⟨b1, b2⟩, b3, b4⟩ := hz
  simp only [meets, decide_eq_true_eq]; omega)

theorem within_inside {F : ℤ → ℤ → Prop} {b z : Box} (h : within b z = true) : Inside F b z := fun x j hx _ => by
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hx
  simp only [within, decide_eq_true_eq] at h
  exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩

/-- **It has passed**, in the sense of S2. -/
theorem test_of (hR : R.Good f lay κ q φ P ψ e P') {x : Case (Notes ι)} (S : Sound R f lay q x) (hu : ∀ z ∈ R.usual, ∀ d, meets (x.box d) z.box = true → within (x.box d) z.box = true ∧ FlatOn f.F f.gain (x.box d))
    (ha : ∀ h ∈ R.high, ∀ d, meets (x.box d) h.box = true → within (x.box d) h.box = true ∧ (within (x.box !d) h.box = false → Lines f.gain (x.box d) h.box))
    (hb : ∀ h ∈ R.high, (∀ d, within (x.box d) h.box = true) → ∀ l ∈ h.layers, ∀ s : Bool → Bool → ℤ, (∀ d e, List.lookup l.name (x.note d e) = some (s d e)) →
      ∀ d, FlatOn (lay l.name).FA (lay l.name).first.gain ⟨(x.box d).r₁, (x.box d).r₂, s d false, s d true⟩ ∧ FlatOn (lay l.name).FC (lay l.name).last.gain ⟨s d false, s d true, (x.box d).c₁, (x.box d).c₂⟩) : TestAt R.Lists f x.box := by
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
    refine TestAt.same (h.cell lay) (fun d e γ => List.lookup (h.layers.get γ).name (x.note d e)) ⟨h, hh, rfl⟩ (hR.cells h hh) (fun d => within_inside (hin d)) ⟨fun d e γ s hs => ?_, fun d e => ?_⟩ fun γ s hs d => ?_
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
      refine TestAt.edge false h.box ⟨h, hh, rfl⟩ (fullc h hh) (within_inside hin) h1 h2 ?_
      by_cases h3 : ∃ h ∈ R.high, within (x.box true) h.box = true
      · obtain ⟨h', hh', hin'⟩ := h3
        exact Or.inr ⟨h'.box, ⟨h', hh', rfl⟩, fullc h' hh', within_inside hin', side true h' hh' hin'⟩
      · push Not at h3; exact Or.inl (flat true h3)
    · push Not at h0
      by_cases h3 : ∃ h ∈ R.high, within (x.box true) h.box = true
      · obtain ⟨h', hh', hin'⟩ := h3
        obtain ⟨h1, h2⟩ := side true h' hh' hin'
        exact TestAt.edge true h'.box ⟨h', hh', rfl⟩ (fullc h' hh') (within_inside hin') h1 h2 (Or.inl (flat false h0))
      · push Not at h3
        refine TestAt.plain fun d => ?_
        cases d
        · exact flat false h0
        · exact flat true h3

/-! ### Sums over the listed terms -/

theorem sum_lin {α : Type} (Z : List α) (a b c : ℕ) (w p : α → ℕ) : (Z.map fun z => a + b * w z + c * p z).sum = Z.length * a + b * (Z.map w).sum + c * (Z.map p).sum := by
  induction Z with
  | nil => simp
  | cons z Z ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring

/-- The lists of numbers of the five passes, with their prices. -/
theorem failsT_spec (hR : R.Good f lay κ q φ P ψ e P') {L : List (Case (Notes ι))} (ok : ∀ x ∈ L, Sound R f lay q x) (o : L.Pairwise Case.Before) :
    ((failsT R L.toArray).val.length ≤ R.fails φ ψ e ∧ (failsT R L.toArray).val.length ≤ (10 + 4 * q) * L.length + 8 * R.terms) ∧
      (failsT R L.toArray).cost ≤ (2 * κ + 62 + q * (4 * q + 4 * κ + 24)) * L.length + (2 * κ + 119 + q * (4 * κ + 14)) * R.terms + 24 * R.terms * (Nat.log 2 (L.length + 1) + 2) + (16 + 4 * q) * R.allow P P' + 9 ∧
        ∀ (i : ℕ) (hi : i < L.length), i ∉ (failsT R L.toArray).val → TestAt R.Lists f L[i].box := by
  have w : Whole L := fun x hx d => ((ok x hx).ends d).1
  obtain ⟨ap1, ap2, -⟩ := List.pairwise_append.1 hR.apart
  have s1 := fun d => share ap1 d fun x hx => (ok x hx).ends d
  have s2 := fun d => share ap2 d fun x hx => (ok x hx).ends d
  simp only [List.map_map, Function.comp_def] at s1 s2
  have U := fun d z (hz : z ∈ R.usual) => usualT_spec hR hz w o d
  have V := fun d h (hh : h ∈ R.high) => aloneT_spec hR hh w o d
  have B := fun h (hh : h ∈ R.high) => bothT_spec hR hh ok w o
  obtain ⟨g, hg⟩ : ∃ g, g = Nat.log 2 (L.length + 1) := ⟨_, rfl⟩
  rw [← hg] at U V B ⊢
  -- ordinary terms
  have u1 := fun d => gather_len (g := fun z => usualT L.toArray z d) (Z := R.usual) (l := fun z => 4 + φ z) fun z hz => (U d z hz).1.1
  have u2 := fun d => gather_len (g := fun z => usualT L.toArray z d) (Z := R.usual) (l := fun z => 4 + 1 * L.countP (fun x => within (x.box d) z.box) + 0 * P z) fun z hz => by have := (U d z hz).1.2; omega
  have u3 := fun d => gather_cost (g := fun z => usualT L.toArray z d) (Z := R.usual) (c := fun z => (8 * (g + 2) + κ + 33) + (κ + 6) * L.countP (fun x => within (x.box d) z.box) + 1 * P z) fun z hz => by
    have := (U d z hz).1.2; have := (U d z hz).2.1
    have e1 : (κ + 6) * L.countP (fun x => within (x.box d) z.box) = (κ + 5) * L.countP (fun x => within (x.box d) z.box) + L.countP (fun x => within (x.box d) z.box) := by ring
    omega
  -- high cells, one date
  have v1 := fun d => gather_len (g := fun h => aloneT L.toArray h d) (Z := R.high) (l := fun h => 4 + 8 * e h) fun h hh => (V d h hh).1.1
  have v2 := fun d => gather_len (g := fun h => aloneT L.toArray h d) (Z := R.high) (l := fun h => 4 + 4 * L.countP (fun x => within (x.box d) h.box) + 0 * P' h) fun h hh => by have := (V d h hh).1.2; omega
  have v3 := fun d => gather_cost (g := fun h => aloneT L.toArray h d) (Z := R.high) (c := fun h => (8 * (g + 2) + 49) + 19 * L.countP (fun x => within (x.box d) h.box) + 8 * P' h) fun h hh => by have := (V d h hh).1.2; have := (V d h hh).2.1; omega
  -- high cells, both dates
  have b1 := gather_len (g := bothT L.toArray) (Z := R.high) (l := fun h => h.layers.length * (4 * ψ h)) fun h hh => (B h hh).1.1
  have b2 := gather_len (g := bothT L.toArray) (Z := R.high) (l := fun h => 0 + (4 * q) * L.countP (fun x => within (x.box false) h.box) + 0 * P' h) fun h hh => by
    have := (B h hh).1.2
    have e1 : 4 * q * L.countP (fun x => within (x.box false) h.box) = q * (4 * L.countP (fun x => within (x.box false) h.box)) := by ring
    omega
  have b3 := gather_cost (g := bothT L.toArray) (Z := R.high) (c := fun h => (8 * (g + 2) + 13 + q * (4 * κ + 14)) + (2 + q * (4 * q + 4 * κ + 24)) * L.countP (fun x => within (x.box false) h.box) + (4 * q) * P' h) fun h hh => by
    have h1 := (B h hh).1.2; have h2 := (B h hh).2.1
    generalize L.countP (fun x => within (x.box false) h.box) = m at h1 h2 ⊢
    have e1 : q * (m * (4 * q + 4 * κ + 20) + 4 * κ + 4 * P' h + 14) + q * (4 * m) = q * (4 * κ + 14) + q * (4 * q + 4 * κ + 24) * m + 4 * q * P' h := by ring
    have e2 : (2 + q * (4 * q + 4 * κ + 24)) * m = 2 * m + q * (4 * q + 4 * κ + 24) * m := by ring
    omega
  simp only [sum_lin] at u2 u3 v2 v3 b2 b3
  have m1 := fun d i => gather_mem (g := fun z => usualT L.toArray z d) (Z := R.usual) (i := i)
  have m2 := fun d i => gather_mem (g := fun h => aloneT L.toArray h d) (Z := R.high) (i := i)
  have m3 := fun i => gather_mem (g := bothT L.toArray) (Z := R.high) (i := i)
  have u1a := u1 false; have u1b := u1 true; have u2a := u2 false; have u2b := u2 true; have u3a := u3 false; have u3b := u3 true
  have v1a := v1 false; have v1b := v1 true; have v2a := v2 false; have v2b := v2 true; have v3a := v3 false; have v3b := v3 true
  have m1a := m1 false; have m1b := m1 true; have m2a := m2 false; have m2b := m2 true
  clear u1 u2 u3 v1 v2 v3 m1 m2
  simp only [failsT, val_bind, cost_bind, val_appendL, cost_appendL]
  generalize gatherT (fun z => usualT L.toArray z false) R.usual = a at u1a u2a u3a m1a ⊢
  generalize gatherT (fun z => usualT L.toArray z true) R.usual = b at u1b u2b u3b m1b ⊢
  generalize gatherT (fun h => aloneT L.toArray h false) R.high = c at v1a v2a v3a m2a ⊢
  generalize gatherT (fun h => aloneT L.toArray h true) R.high = d at v1b v2b v3b m2b ⊢
  generalize gatherT (bothT L.toArray) R.high = k at b1 b2 b3 m3 ⊢
  simp only [List.length_append]
  refine ⟨⟨?_, ?_⟩, ?_, fun i hi hn => ?_⟩
  · have e1 : ∀ Z : List UsualS, (Z.map fun z => 8 + 2 * φ z).sum = 2 * (Z.map fun z => 4 + φ z).sum := fun Z => by
      induction Z with
      | nil => rfl
      | cons z Z ih => simp only [List.map_cons, List.sum_cons, ih]; omega
    have e2 : ∀ Z : List (HighS ι), (Z.map fun h => 8 + 4 * h.layers.length * ψ h + 16 * e h).sum = 2 * (Z.map fun h => 4 + 8 * e h).sum + (Z.map fun h => h.layers.length * (4 * ψ h)).sum := fun Z => by
      induction Z with
      | nil => rfl
      | cons z Z ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    unfold RawS.fails
    rw [e1, e2]
    omega
  · have h1 := s1 false; have h2 := s1 true; have h3 := s2 false; have h4 := s2 true
    have e1 : (10 + 4 * q) * L.length = 10 * L.length + 4 * q * L.length := by ring
    have e2 := Nat.mul_le_mul_left (4 * q) h3
    unfold RawS.terms
    omega
  · have h1 := s1 false; have h2 := s1 true; have h3 := s2 false; have h4 := s2 true
    clear U V B b1 u1a u1b v1a v1b m1a m1b m2a m2b m3 s1 s2 ap1 ap2 hg
    unfold RawS.terms RawS.allow
    generalize (R.usual.map P).sum = p at *
    generalize (R.high.map P').sum = p' at *
    generalize (R.usual.map fun z => L.countP fun x => within (x.box false) z.box).sum = x1 at *
    generalize (R.usual.map fun z => L.countP fun x => within (x.box true) z.box).sum = x2 at *
    generalize (R.high.map fun z => L.countP fun x => within (x.box false) z.box).sum = x3 at *
    generalize (R.high.map fun z => L.countP fun x => within (x.box true) z.box).sum = x4 at *
    generalize R.usual.length = tu at *
    generalize R.high.length = th at *
    generalize L.length = n at *
    have k1 := Nat.mul_le_mul_left (κ + 6) h1
    have k2 := Nat.mul_le_mul_left (κ + 6) h2
    have k3 := Nat.mul_le_mul_left (2 + q * (4 * q + 4 * κ + 24)) h3
    have e1 : (2 * κ + 62 + q * (4 * q + 4 * κ + 24)) * n = 2 * ((κ + 6) * n) + (2 + q * (4 * q + 4 * κ + 24)) * n + 48 * n := by ring
    have e2 : (2 * κ + 119 + q * (4 * κ + 14)) * (tu + th) + 24 * (tu + th) * (g + 2) = 2 * (tu * (8 * (g + 2) + κ + 33)) + 2 * (th * (8 * (g + 2) + 49)) + th * (8 * (g + 2) + 13 + q * (4 * κ + 14)) + (tu * 53 + th * 8 + tu * (q * (4 * κ + 14)) + 8 * (tu * (g + 2)) + 2 * (κ * th)) := by ring
    have e3 : (16 + 4 * q) * (p + p') = 16 * p + 4 * q * p + 16 * p' + 4 * q * p' := by ring
    have : 0 ≤ 4 * q * p := Nat.zero_le _
    omega
  · simp only [List.mem_append, not_or] at hn
    obtain ⟨n1, n2, n3, n4, n5⟩ := hn
    refine test_of hR (ok _ (List.getElem_mem hi)) (fun z hz d => ?_) (fun h hh d => ?_) fun h hh => (B h hh).2.2 i hi (m3 i n5 h hh)
    · cases d
      · exact (U false z hz).2.2 i hi (m1a i n1 z hz)
      · exact (U true z hz).2.2 i hi (m1b i n2 z hz)
    · cases d
      · exact (V false h hh).2.2 i hi (m2a i n3 h hh)
      · exact (V true h hh).2.2 i hi (m2b i n4 h hh)

end RangeLIS.Curve
