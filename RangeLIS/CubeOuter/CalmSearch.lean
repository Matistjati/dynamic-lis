module

public import RangeLIS.CubeOuter.CalmShift

/-!
# A change of the profile that enters: where the profile that leaves differs

Let `L` be the smaller and `H` the larger profile. In the state for `H`, the column `j` changed iff both extreme winners are in the interval
(`externalStmt`). The two conditions `first ≤ lo` and `stop ≤ hi` stay true for growing `j` (`sweepStmt`; at `first` the larger profile makes a step),
so the two searches over the keys find the changed keys (`search_spec`). Between two keys nothing changes, and below all keys everything is zero
(`raised_of_keys`). `external_spec` is the clause of `BlockCalm`.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeOuter.O5

open WaveLIS DirectLIS RangeLIS RangeLIS.Steps CubeBlock S5

variable {β π τ : Type} {M R : ℕ} {K : Kit β π τ M R} {half : π → ℕ → ℤ → Run ℤ} {long : π → Sit → Prop} {short : τ → Sit → Prop}
  {table : β → List (Room π τ) → Prop} {PC PL PV PS PT : Price} {T c n κ age : ℕ} {l r j : ℤ} {ω : Tape (Shared.Scale M) R}
  {Y X : Grid} {V S : Finset ℤ} {D D' L H hi : ℤ → ℤ} {I : Jump} {d dhi dnew : ℤ → Run ℤ} {gL gH : ℤ → ℤ} {f : ℤ → Found}

theorem profile_step (h : IsProfile D) (i : ℤ) : D i ≤ D (i - 1) + 1 := by
  obtain ⟨s, hs⟩ := h
  rw [hs, hs]
  have : s.filter (· ≤ i) ⊆ insert i (s.filter (· ≤ i - 1)) := fun x hx => by
    obtain ⟨a, b⟩ := Finset.mem_filter.1 hx
    rw [Finset.mem_insert, Finset.mem_filter]
    by_cases e : x = i
    · exact Or.inl e
    · exact Or.inr ⟨a, by omega⟩
  exact_mod_cast (Finset.card_le_card this).trans (Finset.card_insert_le _ _)

/-- A set of columns that is right at the keys, and has its ends at keys, is right everywhere. -/
theorem raised_of_keys (hL : IsProfile L) (hH : IsProfile H) (hI : Raised L H (some I)) (hX : Sorted X) (hV : HasRows V X l r)
    (kL : Keys S L L X X l r) (kH : Keys S H H X X l r) (ends : ∀ j, Ends none V H X l (r, j) (f j))
    (hg : ∀ j, IsBest none L X l (r, j) (gL j) ∧ IsBest none H X l (r, j) (gH j)) {o : Option Jump}
    (h : ∀ s ∈ S, (∃ J ∈ o, J.At s) ↔ I.first ≤ (f s).lo ∧ ∀ b ∈ I.stop, (f s).hi < b)
    (h' : ∀ J ∈ o, J.first ∈ S ∧ ∀ b ∈ J.stop, b ∈ S) : Raised gL gH o := by
  intro j
  by_cases ex : ∃ s ∈ S, s ≤ j
  · obtain ⟨s, hs, mx⟩ := (S.filter fun s => s ≤ j).exists_max_image id (by obtain ⟨s, a, b⟩ := ex; exact ⟨s, Finset.mem_filter.2 ⟨a, b⟩⟩)
    obtain ⟨hs, sj⟩ := Finset.mem_filter.1 hs
    have mx : ∀ s' ∈ S, s' ≤ j → s' ≤ s := fun s' a b => mx s' (Finset.mem_filter.2 ⟨a, b⟩)
    have no : ∀ s' ∈ S, ¬ (s < s' ∧ s' ≤ j) := fun s' a b => absurd (mx s' a b.2) (not_le.2 b.1)
    have e1 := keyStmt S L X l r s j _ _ hL hX kL sj no (hg s).1 (hg j).1
    have e2 := keyStmt S H X l r s j _ _ hH hX kH sj no (hg s).2 (hg j).2
    have e3 : bump o j = bump o s := by
      unfold bump
      refine if_congr (exists_congr fun J => and_congr_right fun hJ => ?_) rfl rfl
      obtain ⟨m1, m2⟩ := h' J hJ
      exact ⟨fun g => ⟨mx _ m1 g.1, fun b hb => sj.trans_lt (g.2 b hb)⟩, fun g => ⟨g.1.trans sj, fun b hb => by
        by_contra hn
        exact absurd (g.2 b hb) (not_lt.2 (mx b (m2 b hb) (not_lt.1 hn)))⟩⟩
    obtain ⟨x1, x2⟩ := externalStmt none V L H I X l (gL s) (r, s) (f s) hL hH hI hX hV (ends s) (hg s).1
    have e4 : gH s = (f s).value := isBest_unique (hg s).2 ⟨_, (ends s).1, (ends s).2.2.1⟩
    have e5 : (I.At (f s).lo ∧ I.At (f s).hi) ↔ ∃ J ∈ o, J.At s := by
      have le := ((ends s).2.2.2 _ (ends s).1).1
      rw [h s hs]
      exact ⟨fun g => ⟨g.1.1, g.2.2⟩, fun g => ⟨⟨g.1, fun b hb => le.trans_lt (g.2 b hb)⟩, g.1.trans le, g.2⟩⟩
    rw [← e1, ← e2, e3, e4]
    rw [e5] at x2
    unfold bump
    split_ifs with g
    · have := x2.2 g; omega
    · rcases x1 with x1 | x1
      · omega
      · exact absurd (x2.1 x1) g
  · push Not at ex
    rw [floorStmt S L X l r j _ hL kL ex (hg j).1, floorStmt S H X l r j _ hH kH ex (hg j).2, bump, ite_eq_right, add_zero]
    rintro ⟨J, hJ, g⟩
    exact absurd g.1 (not_le.2 (ex _ (h' J hJ).1))

/-- The steps of the two searches. -/
def searchCost (PL PV PS PT : Price) (M R n κ : ℕ) : ℕ := 2 * (κ * (probeCost PL PV PS PT M R n κ + 1))

/-- **The two searches.** -/
theorem search_spec (hK : KitGood K half long short table PC PL PV PS PT T n l r) (hT : 1 ≤ T) (hTM : T ≤ M) (lr : l ≤ r) (hM : (r - l).toNat ≤ M)
    {s : β} (hs : blockInv table long short T c l r ω s Y V H X age) (hd : Reads H d κ) (cov : Covered T M c X Y l r ω)
    (hL : IsProfile L) (hI : Raised L H (some I)) (full : I.At I.first) (kL : Keys S L L X X l r) (kH : Keys S H H X X l r) {find : Finder}
    (hf : Finds S find κ) : (search K s find d I).cost ≤ searchCost PL PV PS PT M R n κ ∧
      ∀ gL gH : ℤ → ℤ, (∀ j, IsBest none L X l (r, j) (gL j) ∧ IsBest none H X l (r, j) (gH j)) → Raised gL gH (search K s find d I).val := by
  obtain ⟨rs, ht, hr⟩ := id hs
  obtain ⟨⟨hY, hX, hH, hV, -⟩, -⟩ := rooms_iff.1 hr
  have pr := fun j => probe_spec hK hT hTM lr hM hs hd j
  have ends := fun j => ((pr j).2 cov).1
  have step : H I.first = H (I.first - 1) + 1 := by
    have a := hI I.first
    have b := hI (I.first - 1)
    have c := profile_mono hL (show I.first - 1 ≤ I.first by omega)
    have e := profile_step hH I.first
    rw [bump, ite_eq_left ⟨I, rfl, full⟩] at a
    rw [bump, ite_eq_right (by rintro ⟨J, hJ, g⟩; obtain rfl := Option.some.inj hJ; have := g.1; omega)] at b
    omega
  have sweep := fun {s s' : ℤ} (h : s ≤ s') => sweepStmt none V H X l I.first (r, s) (r, s') _ _ hH hX hV ⟨le_rfl, h⟩ (ends s) (ends s')
  have F1 := hf (fun j => I.first ≤ (probe K s d j).val.1.lo) (fun j => do
    let x ← probe K s d j
    return decide (I.first ≤ x.1.lo)) (probeCost PL PV PS PT M R n κ)
    (fun j _ => ⟨by simp, by simpa using (pr j).1⟩) (fun s _ s' _ h g => (sweep h).2 (Or.inr step) g)
  have F2 := fun b : ℤ => hf (fun j => b ≤ (probe K s d j).val.1.hi) (fun j => do
    let x ← probe K s d j
    return decide (b ≤ x.1.hi)) (probeCost PL PV PS PT M R n κ)
    (fun j _ => ⟨by simp, by simpa using (pr j).1⟩) (fun s _ s' _ h g => g.trans (sweep h).1)
  have up1 : ∀ {a}, a ∈ S → I.first ≤ (probe K s d a).val.1.lo → ∀ s' ∈ S, a ≤ s' → I.first ≤ (probe K s d s').val.1.lo := fun _ g s' _ h =>
    (sweep h).2 (Or.inr step) g
  have fin := fun {gL gH : ℤ → ℤ} hg {o : Option Jump} h h' => raised_of_keys (gL := gL) (gH := gH) (o := o) hL hH hI hX hV kL kH ends hg h h'
  simp only [search, val_bind, cost_bind, searchCost]
  obtain ⟨c1, F1⟩ := F1
  generalize hx1 : find (fun j => do
    let x ← probe K s d j
    return decide (I.first ≤ x.1.lo)) = x1 at c1 F1
  cases ea : x1.val with
  | none =>
    rw [ea] at F1
    refine ⟨by simp only [cost_pure]; omega, fun gL gH hg => fin hg (fun s hs => ?_) (by simp)⟩
    simp only [val_pure, Option.mem_def, reduceCtorEq, false_and, exists_false, false_iff]
    exact fun g => F1 s hs g.1
  | some a =>
    rw [ea] at F1
    obtain ⟨a1, a2, a3⟩ := F1
    cases eb : I.stop with
    | none =>
      refine ⟨by simp only [cost_pure]; omega, fun gL gH hg => fin hg (fun s hs => ?_) fun J hJ => ?_⟩
      · simp only [val_pure, Option.mem_def, Option.some.injEq, exists_eq_left', Jump.At, eb, reduceCtorEq, false_imp_iff, implies_true, and_true]
        exact ⟨up1 a1 a2 s hs, a3 s hs⟩
      · obtain rfl := Option.some.inj hJ
        exact ⟨a1, by simp⟩
    | some b =>
      obtain ⟨c2, F2⟩ := F2 b
      simp only [val_bind, cost_bind]
      generalize hx2 : find (fun j => do
        let x ← probe K s d j
        return decide (b ≤ x.1.hi)) = x2 at c2 F2
      cases ee : x2.val with
      | none =>
        rw [ee] at F2
        refine ⟨by simp only [cost_pure]; omega, fun gL gH hg => fin hg (fun s hs => ?_) fun J hJ => ?_⟩
        · simp only [val_pure, Option.mem_def, Option.some.injEq, exists_eq_left', Jump.At, eb, reduceCtorEq, false_imp_iff, implies_true, and_true,
            forall_eq']
          exact ⟨fun g => ⟨up1 a1 a2 s hs g, not_le.1 (F2 s hs)⟩, fun g => a3 s hs g.1⟩
        · obtain rfl := Option.some.inj hJ
          exact ⟨a1, by simp⟩
      | some e =>
        rw [ee] at F2
        obtain ⟨e1, e2, e3⟩ := F2
        have up2 : ∀ s' ∈ S, e ≤ s' → b ≤ (probe K s d s').val.1.hi := fun s' _ h => e2.trans (sweep h).1
        simp only [cost_ite, cost_pure, val_ite, val_pure]
        refine ⟨by split_ifs <;> omega, fun gL gH hg => fin hg (fun s hs => ?_) fun J hJ => ?_⟩
        · split_ifs with ae
          · simp only [Option.mem_def, Option.some.injEq, exists_eq_left', Jump.At, eb, forall_eq']
            exact ⟨fun g => ⟨up1 a1 a2 s hs g.1, not_le.1 fun g' => absurd (e3 s hs g') (not_le.2 g.2)⟩,
              fun g => ⟨a3 s hs g.1, not_le.1 fun g' => absurd (up2 s hs g') (not_le.2 g.2)⟩⟩
          · simp only [Option.mem_def, reduceCtorEq, false_and, exists_false, false_iff, eb, Option.some.injEq, forall_eq']
            exact fun g => absurd (up2 s hs ((not_lt.1 ae).trans (a3 s hs g.1))) (not_le.2 g.2)
        · split_ifs at hJ with ae
          · obtain rfl := Option.some.inj hJ
            exact ⟨a1, fun b hb => by obtain rfl := Option.some.inj hb; exact e1⟩
          · simp at hJ

theorem isFull_iff : isFull I = true ↔ I.At I.first := by
  unfold isFull Jump.At
  split <;> simp_all

/-- The steps of a change of the profile that enters. -/
def externalCost (PL PV PS PT : Price) (M R n κ : ℕ) : ℕ := 1 + 2 * κ + shiftCost PL PS PT M R n κ + searchCost PL PV PS PT M R n κ

/-- **A change of the profile that enters.** -/
theorem external_spec (hK : KitGood K half long short table PC PL PV PS PT T n l r) (hT : 1 ≤ T) (hTM : T ≤ M) (lr : l ≤ r) (hM : (r - l).toNat ≤ M)
    {s : β} (hs : blockInv table long short T c l r ω s Y V D X age) (hm : Moves D D' hi I) (h1 : Reads hi dhi κ) (h2 : Reads D' dnew κ)
    (hS : Keys S D D' X X l r) {find : Finder} (hf : Finds S find κ) (cov : Covered T M c X Y l r ω) : let out := external K s find dhi dnew I
    blockInv table long short T c l r ω out.val.1 Y V D' X age ∧ out.cost ≤ externalCost PL PV PS PT M R n κ ∧
      ∀ g g' : ℤ → ℤ, (∀ j, IsBest none D X l (r, j) (g j) ∧ IsBest none D' X l (r, j) (g' j)) →
        (hi = D' → Raised g g' out.val.2) ∧ (hi = D → Raised g' g out.val.2) := by
  have k1 : Keys S D D X X l r := ⟨hS.1, hS.1, fun i h => hS.2.2 i (Or.inl (h.elim id id))⟩
  have k2 : Keys S D' D' X X l r := ⟨hS.1, hS.1, fun i h => hS.2.2 i (Or.inr (h.elim id id))⟩
  obtain ⟨sh1, sh2⟩ := shift_spec hK hT hTM lr hM hs hm h1 h2
  have r1 := h1 I.first
  have r2 := h2 I.first
  simp only [external, val_bind, cost_bind, cost_tick, val_ite, cost_ite, externalCost]
  split_ifs with full eq
  · rw [isFull_iff] at full
    rw [r1.1, r2.1] at eq
    rcases hm.2.2 with ⟨hI, rfl⟩ | ⟨hI, rfl⟩
    · obtain ⟨a, b⟩ := search_spec hK hT hTM lr hM sh1 h1 cov hm.1 hI full k1 k2 hf
      refine ⟨sh1, by simp only [cost_pure]; omega, fun g g' hg => ⟨fun _ => b g g' hg, fun e => ?_⟩⟩
      have := hI I.first
      rw [bump, ite_eq_left ⟨I, rfl, full⟩, e] at this
      omega
    · have := hI I.first
      rw [bump, ite_eq_left ⟨I, rfl, full⟩] at this
      omega
  · rw [isFull_iff] at full
    rw [r1.1, r2.1] at eq
    rcases hm.2.2 with ⟨hI, rfl⟩ | ⟨hI, rfl⟩
    · exact absurd rfl eq
    · obtain ⟨a, b⟩ := search_spec hK hT hTM lr hM hs h1 cov hm.2.1 hI full k2 k1 hf
      exact ⟨sh1, by simp only [cost_pure]; omega, fun g g' hg => ⟨fun e => absurd (congrFun e _) eq, fun _ => b g' g fun j => (hg j).symm⟩⟩
  · rw [isFull_iff] at full
    have no : ∀ i, bump (some I) i = 0 := fun i => by
      rw [bump, ite_eq_right]
      rintro ⟨J, hJ, g⟩
      obtain rfl := Option.some.inj hJ
      exact full ⟨le_rfl, fun b hb => g.1.trans_lt (g.2 b hb)⟩
    obtain rfl : D' = D := by
      funext i
      rcases hm.2.2 with ⟨hI, -⟩ | ⟨hI, -⟩ <;> have := hI i <;> rw [no] at this <;> omega
    have same : ∀ g g' : ℤ → ℤ, (∀ j, IsBest none D' X l (r, j) (g j) ∧ IsBest none D' X l (r, j) (g' j)) → Raised g g' none := fun g g' hg i => by
      rw [isBest_unique (hg i).1 (hg i).2]; simp [bump]
    exact ⟨hs, by simp only [cost_pure]; omega, fun g g' hg => ⟨fun _ => same g g' hg, fun _ => same g' g fun j => (hg j).symm⟩⟩

end DynLIS.CubeOuter.O5
