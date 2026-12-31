import RangeLIS.Curve.SRawGood

/-!
# The assumed services of a raw factor exist

**Paper:** `thm:two-dates`.

`RawS.Good` is not contradictory: for all listed terms with the mathematical properties of S4 (disjoint, the difference is zero elsewhere, signed masks on the terms and the legs) there are such services (`raw_exists`), with twice the number of events as the number of flags.  This says nothing about their price: the steps are not counted here.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open RangeLIS.BelowHalf.Meet (Shape Mat)
open RangeLIS.BelowHalf.Store (Splits)

/-- Every function has its list of runs. -/
theorem runs_exist (g : ℤ → ℤ) (hi : ℤ) : ∀ (n : ℕ) (lo : ℤ), hi + 1 - lo = n → ∃ L, Runs g lo hi L
  | 0, lo, h => ⟨[], by simp only [Splits]; omega, List.isChain_nil⟩
  | n + 1, lo, h => by
    obtain ⟨L, h1, h2⟩ := runs_exist g hi n (lo + 1) (by push_cast at h; omega)
    cases L with
    | nil =>
      simp only [Splits] at h1
      exact ⟨[(lo, lo, g lo)], by simp only [Splits]; exact ⟨⟨trivial, le_rfl, by omega⟩, fun i a b => by rw [le_antisymm b a], by omega⟩, List.isChain_singleton _⟩
    | cons p L =>
      simp only [Splits] at h1
      obtain ⟨⟨p1, p2, p3⟩, p4, p5⟩ := h1
      by_cases e : g lo = p.2.2
      · refine ⟨(lo, p.2.1, p.2.2) :: L, by simp only [Splits]; exact ⟨⟨trivial, by omega, p3⟩, fun i a b => by
          rcases a.eq_or_lt with rfl | a
          · exact e
          · exact p4 i (by omega) b, p5⟩, ?_⟩
        cases L with
        | nil => exact List.isChain_singleton _
        | cons q L => rw [List.isChain_cons_cons] at h2 ⊢; exact h2
      · exact ⟨(lo, lo, g lo) :: p :: L, by simp only [Splits]; exact ⟨⟨trivial, le_rfl, by omega⟩, fun i a b => by rw [le_antisymm b a], ⟨⟨p1, p2, p3⟩, p4, p5⟩⟩, List.isChain_cons_cons.2 ⟨e, h2⟩⟩

open Classical in
/-- A screen without a price. -/
noncomputable def ideal (D : Mat) : Screen where
  points L := ⟨L.map fun x => D x.1 x.2, 0⟩
  test L := ⟨L.map fun b => if ∃ c, ∀ p j, b.Has p j → D p j = c then some (D b.r₁ b.c₁) else none, 0⟩

theorem ideal_good {S : Shape} {D : Mat} {k : ℕ} (h : Masks S k D) : (ideal D).Good S D 0 (2 * k) 0 := by
  classical
  refine ⟨fun L _ _ => ⟨rfl, Nat.zero_le _⟩, fun L hL o => ⟨?_, ?_, Nat.zero_le _⟩⟩
  · simp only [ideal]
    rw [List.forall₂_map_right_iff, List.forall₂_same]
    intro b hb c hc p j hp
    split_ifs at hc with g
    · obtain ⟨c', hc'⟩ := g
      rw [Option.mem_some_iff] at hc
      rw [← hc, hc' p j hp, hc' _ _ ⟨⟨le_rfl, (hL b hb).1.1⟩, le_rfl, (hL b hb).1.2⟩]
    · exact absurd hc (by simp)
  · have h1 := nonflat_two (B := fun i : Fin L.length => L.get i) h fun i i' hi => List.pairwise_iff_getElem.1 o i i' i.2 i'.2 hi
    refine le_trans ?_ h1
    rw [places_get L fun b => ¬ FlatOn S.Feas D b]
    simp only [ideal]
    rw [List.countP_map]
    refine List.countP_mono_left fun b hm hb => decide_eq_true fun ⟨c, hc⟩ => ?_
    simp only [Function.comp] at hb
    rw [if_pos ⟨c, fun p j hp => hc p j hp ((hL b hm).2 p j hp)⟩] at hb
    exact absurd hb (by simp)

theorem Screen.Good.weaken {Q : Screen} {S : Shape} {D : Mat} {φ ρ : ℕ} (h : Q.Good S D 0 φ 0) : Q.Good S D 0 φ ρ :=
  ⟨fun L a b => ⟨(h.points L a b).1, (h.points L a b).2.trans (by omega)⟩, fun L a b => ⟨(h.test L a b).1, (h.test L a b).2.1, (h.test L a b).2.2.trans (by omega)⟩⟩

/-- **The services exist.**  A listed high cell is given by its rectangle and its layers (name, first and last pivot). -/
theorem raw_exists {ι : Type} {f : Factor} (lay : ι → Layer) {U : List Box} {H : List (Box × List (ι × ℤ × ℤ))} {u v e : Box → ℕ}
    (rest : ∀ x j, f.F x j → (∀ z ∈ U, ¬ z.Has x j) → (∀ h ∈ H, ¬ h.1.Has x j) → f.gain x j = 0) (apart : (U ++ H.map Prod.fst).Pairwise fun z z' => ∀ x j, f.F x j → z.Has x j → ¬ z'.Has x j)
    (usual : ∀ z ∈ U, Masks (boxS z) (u z) (onF f.F f.gain)) (cells : ∀ h ∈ H, ∀ L : List (LegS ι), L.map (fun l => (l.name, l.p₀, l.p₁)) = h.2 → Cell.Good ⟨h.1, L.length, fun γ => lay (L.get γ).name⟩ f)
    (pivots : ∀ h ∈ H, ∀ l ∈ h.2, ∀ x p, (lay l.1).FA x p → l.2.1 ≤ p ∧ p ≤ l.2.2)
    (legs : ∀ h ∈ H, ∀ l ∈ h.2, Masks (full h.1.r₁ h.1.r₂ l.2.1 l.2.2) (v h.1) (onF (lay l.1).FA (lay l.1).first.gain) ∧ Masks (full l.2.1 l.2.2 h.1.c₁ h.1.c₂) (v h.1) (onF (lay l.1).FC (lay l.1).last.gain))
    (whole : ∀ h ∈ H, h.1.r₁ ≤ h.1.r₂ ∧ h.1.c₁ ≤ h.1.c₂) (lines : ∀ h ∈ H, Masks (boxS h.1) (e h.1) f.gain) :
    ∃ (R : RawS ι) (q : ℕ) (P' : HighS ι → ℕ), (R.usual.map UsualS.box = U ∧ R.high.map (fun h => (h.box, h.layers.map fun l => (l.name, l.p₀, l.p₁))) = H) ∧
      R.Good f lay 0 q (fun z => 2 * u z.box) (fun _ => 0) (fun h => 2 * v h.box) (fun h => e h.box) P' := by
  have ex : ∀ (z : Box) (a s : Bool), ∃ L, (sideOf a z).1 ≤ (sideOf a z).2 → Runs (lineAt f.gain z a s) (sideOf a z).1 (sideOf a z).2 L := fun z a s => by
    by_cases h : (sideOf a z).1 ≤ (sideOf a z).2
    · obtain ⟨L, hL⟩ := runs_exist (lineAt f.gain z a s) (sideOf a z).2 ((sideOf a z).2 + 1 - (sideOf a z).1).toNat (sideOf a z).1 (by omega)
      exact ⟨L, fun _ => hL⟩
    · exact ⟨[], fun g => absurd g h⟩
  choose run hrun using ex
  let mk : Box × List (ι × ℤ × ℤ) → HighS ι := fun h => ⟨h.1, h.2.map fun l => ⟨l.1, l.2.1, l.2.2, ideal (onF (lay l.1).FA (lay l.1).first.gain), ideal (onF (lay l.1).FC (lay l.1).last.gain)⟩, fun a s => ⟨run h.1 a s, 0⟩⟩
  have back : ∀ h : Box × List (ι × ℤ × ℤ), (mk h).layers.map (fun l => (l.name, l.p₀, l.p₁)) = h.2 := fun h => by simp [mk, List.map_map, Function.comp_def]
  have mem : ∀ {h}, h ∈ H.map mk → ∃ h' ∈ H, mk h' = h := fun h => List.mem_map.1 h
  refine ⟨⟨U.map fun z => ⟨z, ideal (onF f.F f.gain)⟩, H.map mk⟩, (H.map fun h => h.2.length).sum, fun h => ((h.edge false false).val.length + (h.edge false true).val.length) + ((h.edge true false).val.length + (h.edge true true).val.length), ⟨?_, ?_⟩, ?_⟩
  · simp [List.map_map, Function.comp_def]
  · rw [List.map_map]
    conv_rhs => rw [← List.map_id H]
    exact List.map_congr_left fun h _ => Prod.ext rfl (back h)
  · refine ⟨fun x j hF h1 h2 => rest x j hF (fun z hz => h1 _ (List.mem_map_of_mem hz)) fun h hh => h2 _ (List.mem_map_of_mem hh), ?_, fun z hz => ?_, fun h hh => ?_, fun h hh => ?_, fun h hh l hl => ?_, fun h hh l hl => ?_, fun h hh s => ?_, fun h hh => ?_⟩
    · simpa [List.map_map, Function.comp_def, mk] using apart
    · obtain ⟨z, hz', rfl⟩ := List.mem_map.1 hz; exact ideal_good (usual z hz')
    · obtain ⟨h, hh', rfl⟩ := mem hh; exact cells h hh' _ (back h)
    · obtain ⟨h, hh', rfl⟩ := mem hh
      have : (mk h).layers.length = h.2.length := List.length_map _
      rw [this]
      exact List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem (f := fun h : Box × List (ι × ℤ × ℤ) => h.2.length) hh')
    · obtain ⟨h, hh', rfl⟩ := mem hh; obtain ⟨l, hl', rfl⟩ := List.mem_map.1 hl; exact pivots h hh' l hl'
    · obtain ⟨h, hh', rfl⟩ := mem hh; obtain ⟨l, hl', rfl⟩ := List.mem_map.1 hl
      exact ⟨ideal_good (legs h hh' l hl').1 |>.weaken, ideal_good (legs h hh' l hl').2 |>.weaken⟩
    · obtain ⟨h, hh', rfl⟩ := mem hh
      refine ⟨⟨hrun h.1 false s (whole h hh').1, hrun h.1 true s (whole h hh').2⟩, fun a => ⟨Nat.zero_le _, ?_⟩⟩
      cases a <;> cases s <;> omega
    · obtain ⟨h, hh', rfl⟩ := mem hh; exact lines h hh'

end RangeLIS.Curve
