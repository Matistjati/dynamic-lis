import RangeLIS.Curve.HonestNames

/-!
# D6: a new family of real names

**Paper:** `lem:setup`.

`deal`: `dealT` gives to each generation the changes that cut it (`cutting`), in their order, and finds exactly the generations that some change cuts; for each change it costs a look at the generations that see its two ends.
`expose_next`, `expose_first`: what `exposeT` costs, call by call.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Comp.Honest

open Steps
open RangeLIS.BelowHalf RangeLIS.BelowHalf.Store
open DynLIS.CubeOuter (Price)

variable {T : Tools} {A A' : Maker}

/-- What the table `F` and the list `M` say after the changes `L`, for the generations `V`. -/
structure Dealt (V : List Gen) (L : List Shift) (F : ℤ → Option (List Shift)) (M : List Gen) : Prop where
  get : ∀ g ∈ V, F g.name = if cutting L g = [] then none else some (cutting L g)
  mem : ∀ g, g ∈ M ↔ g ∈ V ∧ cutting L g ≠ []
  nodup : (M.map Gen.name).Nodup

/-- `giveT` on a table: the generations of `l` get one more change. -/
theorem give {P : Price} (hP : TableGood Table.Is P) (u : Shift) {m : ℕ} : ∀ (l : List Gen) (B : Table (List Shift)) (F : ℤ → Option (List Shift)) (M : List Gen), Table.Is 0 m B F → (l.map Gen.name).Nodup → (∀ g ∈ l, g.name ≤ m) → (M.map Gen.name).Nodup →
    (∀ g ∈ M, F g.name ≠ none) → let r := giveT u l (B, M)
    ∃ F', Table.Is 0 m r.val.1 F' ∧ (∀ n : ℕ, F' n = if n ∈ l.map Gen.name then some (u :: (F n).getD []) else F n) ∧ (∀ g, g ∈ r.val.2 ↔ g ∈ M ∨ (g ∈ l ∧ F g.name = none)) ∧ (r.val.2.map Gen.name).Nodup ∧
      r.cost ≤ l.length * (2 * P.unit m 0 + 1) + 1
  | [], B, F, M, hB, _, _, hM, _ => ⟨F, hB, fun n => by simp, fun g => by simp [giveT], hM, by simp [giveT]⟩
  | g :: l, B, F, M, hB, hn, hl, hM, hF => by
    rw [List.map_cons, List.nodup_cons] at hn
    have g0 : (0 : ℤ) ≤ g.name := Int.natCast_nonneg _
    have g1 : (g.name : ℤ) ≤ m := by exact_mod_cast hl g List.mem_cons_self
    obtain ⟨⟨a1, a2⟩, a3⟩ := (hP (List Shift) m 0 m (Int.natCast_nonneg _) (by omega)).2 B F hB g.name g0 g1
    rcases hg : F g.name with _ | c
    · obtain ⟨b1, b2⟩ := a3 [u]
      have e : (giveT u (g :: l) (B, M)).val = (giveT u l ((B.put g.name [u]).val, g :: M)).val ∧ (giveT u (g :: l) (B, M)).cost = 1 + ((B.get g.name).cost + ((B.put g.name [u]).cost + (giveT u l ((B.put g.name [u]).val, g :: M)).cost)) := by
        rw [giveT]; simp only [val_bind, cost_bind, cost_tick]; rw [a1, hg]; exact ⟨rfl, rfl⟩
      obtain ⟨F', c1, c2, c3, c4, c5⟩ := give hP u l _ _ (g :: M) b1 hn.2 (fun g' h => hl g' (List.mem_cons_of_mem _ h))
        (by
          rw [List.map_cons, List.nodup_cons]
          refine ⟨fun h => ?_, hM⟩
          obtain ⟨g', h1, h2⟩ := List.mem_map.1 h
          exact hF g' h1 (by rw [h2]; exact hg))
        (fun g' h => by
          try simp only
          split_ifs with h'
          · exact Option.some_ne_none _
          · rcases List.mem_cons.1 h with rfl | h
            · exact absurd rfl h'
            · exact hF g' h)
      refine ⟨F', by rw [e.1]; exact c1, fun n => ?_, fun g' => ?_, by rw [e.1]; exact c4, ?_⟩
      · rw [c2 n, List.map_cons]
        by_cases hn' : n = g.name
        · subst hn'; rw [if_neg hn.1, if_pos List.mem_cons_self]; simp [hg]
        · have : ¬ ((n : ℤ) = g.name) := by exact_mod_cast hn'
          simp only [this, if_false, List.mem_cons, hn', false_or]
      · rw [e.1, c3 g', List.mem_cons, List.mem_cons]
        constructor
        · rintro ((rfl | h) | ⟨h1, h2⟩)
          · exact .inr ⟨.inl rfl, hg⟩
          · exact .inl h
          · refine .inr ⟨.inr h1, ?_⟩
            have : ¬ ((g'.name : ℤ) = g.name) := fun e => hn.1 (by rw [← (by exact_mod_cast e : g'.name = g.name)]; exact List.mem_map_of_mem h1)
            simpa only [this, if_false] using h2
        · rintro (h | ⟨rfl | h1, h2⟩)
          · exact .inl (.inr h)
          · exact .inl (.inl rfl)
          · refine .inr ⟨h1, ?_⟩
            have : ¬ ((g'.name : ℤ) = g.name) := fun e => hn.1 (by rw [← (by exact_mod_cast e : g'.name = g.name)]; exact List.mem_map_of_mem h1)
            simp only [this, if_false]; exact h2
      · rw [e.2, List.length_cons, Nat.add_mul]; omega
    · obtain ⟨b1, b2⟩ := a3 (u :: c)
      have e : (giveT u (g :: l) (B, M)).val = (giveT u l ((B.put g.name (u :: c)).val, M)).val ∧ (giveT u (g :: l) (B, M)).cost = 1 + ((B.get g.name).cost + ((B.put g.name (u :: c)).cost + (giveT u l ((B.put g.name (u :: c)).val, M)).cost)) := by
        rw [giveT]; simp only [val_bind, cost_bind, cost_tick]; rw [a1, hg]; exact ⟨rfl, rfl⟩
      obtain ⟨F', c1, c2, c3, c4, c5⟩ := give hP u l _ _ M b1 hn.2 (fun g' h => hl g' (List.mem_cons_of_mem _ h)) hM
        (fun g' h => by
          try simp only
          split_ifs with h'
          · exact Option.some_ne_none _
          · exact hF g' h)
      refine ⟨F', by rw [e.1]; exact c1, fun n => ?_, fun g' => ?_, by rw [e.1]; exact c4, ?_⟩
      · rw [c2 n, List.map_cons]
        by_cases hn' : n = g.name
        · subst hn'; rw [if_neg hn.1, if_pos List.mem_cons_self]; simp [hg]
        · have : ¬ ((n : ℤ) = g.name) := by exact_mod_cast hn'
          simp only [this, if_false, List.mem_cons, hn', false_or]
      · rw [e.1, c3 g', List.mem_cons]
        refine or_congr_right ⟨fun ⟨h1, h2⟩ => ⟨.inr h1, ?_⟩, fun ⟨h1, h2⟩ => ?_⟩
        · have : ¬ ((g'.name : ℤ) = g.name) := fun e => hn.1 (by rw [← (by exact_mod_cast e : g'.name = g.name)]; exact List.mem_map_of_mem h1)
          simpa only [this, if_false] using h2
        · rcases h1 with rfl | h1
          · rw [hg] at h2; exact absurd h2 (Option.some_ne_none _)
          · have : ¬ ((g'.name : ℤ) = g.name) := fun e => hn.1 (by rw [← (by exact_mod_cast e : g'.name = g.name)]; exact List.mem_map_of_mem h1)
            exact ⟨h1, by simp only [this, if_false]; exact h2⟩
      · rw [e.2, List.length_cons, Nat.add_mul]; omega

theorem cutting_cons (u : Shift) (L : List Shift) (g : Gen) : cutting (u :: L) g = if (cuts u.2.1 g || cuts (u.2.2.1 + 1) g) = true then u :: cutting L g else cutting L g := by
  unfold cutting; rw [List.filter_cons]

/-- What the logs say to a new family: the generations of `V` that see a height, at most `w`, for `κ` steps. -/
structure Seer (s : GroupSt T A A') (V : List Gen) (w κ : ℕ) : Prop where
  sees : ∀ y, (T.log.sees s.logs y).val = V.filter (fun g => decide (g.dom.Sees y)) ∧ (T.log.sees s.logs y).cost ≤ κ
  few : ∀ y, (V.filter fun g => decide (g.dom.Sees y)).length ≤ w
  names : (V.map Gen.name).Nodup ∧ ∀ g ∈ V, g.name ≤ s.gens.size
  proper : ∀ g ∈ V, g.dom.r₂ ≤ g.dom.c₂

theorem deal {P : Price} (hP : TableGood Table.Is P) {s : GroupSt T A A'} {V : List Gen} {w κ : ℕ} (h : Seer s V w κ) : ∀ L : List Shift, let r := dealT s L
    ∃ F, Table.Is 0 s.gens.size r.val.1 F ∧ Dealt V L F r.val.2 ∧ r.val.2.length ≤ 2 * w * L.length ∧
      r.cost ≤ L.length * (2 * κ + 2 * w + 5 + 2 * (w * (2 * P.unit s.gens.size 0 + 1))) + P.unit s.gens.size 0 + 1
  | [] => by
    obtain ⟨a1, a2⟩ := (hP (List Shift) s.gens.size 0 s.gens.size (Int.natCast_nonneg _) (by omega)).1
    refine ⟨fun _ => none, a1, ⟨fun g _ => by simp [cutting], fun g => by simp [dealT, cutting], List.nodup_nil⟩, Nat.zero_le _, ?_⟩
    show 1 + ((Table.start (α := List Shift) 0 (s.gens.size : ℤ)).cost + 0) ≤ _
    omega
  | u :: L => by
    obtain ⟨F, b1, b2, b3, b4⟩ := deal hP h L
    have sub : ∀ (y : ℤ) (g : Gen), g ∈ V → cuts y g = true → g ∈ V.filter fun g => decide (g.dom.Sees y) := fun y g hg hc => by
      refine List.mem_filter.2 ⟨hg, decide_eq_true ?_⟩
      have := h.proper g hg
      unfold cuts at hc; rw [decide_eq_true_eq] at hc
      exact ⟨hc.1, hc.2.trans this⟩
    let a := (T.log.sees s.logs u.2.1).val.filter (cuts u.2.1)
    let b := (T.log.sees s.logs (u.2.2.1 + 1)).val.filter fun g => cuts (u.2.2.1 + 1) g && !cuts u.2.1 g
    have ha : ∀ g, g ∈ a ↔ g ∈ V ∧ cuts u.2.1 g = true := fun g => by
      show g ∈ (T.log.sees s.logs u.2.1).val.filter _ ↔ _
      rw [(h.sees _).1, List.mem_filter]
      exact ⟨fun h => ⟨(List.mem_filter.1 h.1).1, h.2⟩, fun h => ⟨sub _ g h.1 h.2, h.2⟩⟩
    have hb : ∀ g, g ∈ b ↔ g ∈ V ∧ cuts (u.2.2.1 + 1) g = true ∧ cuts u.2.1 g = false := fun g => by
      show g ∈ (T.log.sees s.logs (u.2.2.1 + 1)).val.filter _ ↔ _
      rw [(h.sees _).1, List.mem_filter]
      simp only [Bool.and_eq_true, Bool.not_eq_true']
      exact ⟨fun h => ⟨(List.mem_filter.1 h.1).1, h.2⟩, fun h => ⟨sub _ g h.1 h.2.1, h.2⟩⟩
    have sl : ∀ (y : ℤ) (p : Gen → Bool), ((T.log.sees s.logs y).val.filter p).Sublist V ∧ ((T.log.sees s.logs y).val.filter p).length ≤ w ∧ (T.log.sees s.logs y).val.length ≤ w := fun y p => by
      rw [(h.sees y).1]
      exact ⟨List.filter_sublist.trans List.filter_sublist, (List.length_filter_le _ _).trans (h.few y), h.few y⟩
    have nd : ∀ l : List Gen, l.Sublist V → (l.map Gen.name).Nodup ∧ ∀ g ∈ l, g.name ≤ s.gens.size := fun l hl => ⟨h.names.1.sublist (hl.map _), fun g hg => h.names.2 g (hl.subset hg)⟩
    have inj : ∀ g ∈ V, ∀ l : List Gen, l.Sublist V → (g.name ∈ l.map Gen.name ↔ g ∈ l) := fun g hg l hl => by
      refine ⟨fun hm => ?_, fun hm => List.mem_map_of_mem hm⟩
      obtain ⟨g', h1, h2⟩ := List.mem_map.1 hm
      rwa [← List.inj_on_of_nodup_map h.names.1 (hl.subset h1) hg h2]
    obtain ⟨F₁, c1, c2, c3, c4, c5⟩ := give hP u a (dealT s L).val.1 F (dealT s L).val.2 b1 (nd _ (sl _ _).1).1 (nd _ (sl _ _).1).2 b2.nodup (fun g hg => by
      obtain ⟨h1, h2⟩ := (b2.mem g).1 hg
      rw [b2.get g h1, if_neg h2]; exact Option.some_ne_none _)
    have mem₁ : ∀ g, g ∈ (giveT u a ((dealT s L).val.1, (dealT s L).val.2)).val.2 → F₁ g.name ≠ none := fun g hg => by
      rw [c2 g.name]
      rcases (c3 g).1 hg with h' | ⟨h1, _⟩
      · obtain ⟨h1, h2⟩ := (b2.mem g).1 h'
        split_ifs
        · exact Option.some_ne_none _
        · rw [b2.get g h1, if_neg h2]; exact Option.some_ne_none _
      · rw [if_pos (List.mem_map_of_mem h1)]; exact Option.some_ne_none _
    obtain ⟨F₂, d1, d2, d3, d4, d5⟩ := give hP u b _ F₁ _ c1 (nd _ (sl _ _).1).1 (nd _ (sl _ _).1).2 c4 mem₁
    have e : (dealT s (u :: L)).val = (giveT u b (giveT u a (dealT s L).val).val).val ∧ (dealT s (u :: L)).cost = 1 + ((dealT s L).cost + ((T.log.sees s.logs u.2.1).cost + ((T.log.sees s.logs u.2.1).val.length + 1 +
        ((T.log.sees s.logs (u.2.2.1 + 1)).cost + ((T.log.sees s.logs (u.2.2.1 + 1)).val.length + 1 + ((giveT u a (dealT s L).val).cost + (giveT u b (giveT u a (dealT s L).val).val).cost)))))) := ⟨rfl, rfl⟩
    have fin : ∀ g ∈ V, F₂ g.name = if cutting (u :: L) g = [] then none else some (cutting (u :: L) g) := fun g hg => by
      rw [d2, c2]
      simp only [inj g hg a (sl _ _).1, inj g hg b (sl _ _).1, ha, hb, hg, true_and]
      rw [b2.get g hg, cutting_cons]
      by_cases h1 : cuts u.2.1 g = true <;> by_cases h2 : cuts (u.2.2.1 + 1) g = true <;> by_cases h3 : cutting L g = [] <;> simp [h1, h2, h3]
    refine ⟨F₂, by rw [e.1]; exact d1, ⟨fin, fun g => ?_, by rw [e.1]; exact d4⟩, ?_, ?_⟩
    · rw [e.1, d3 g]
      constructor
      · intro hg
        have hV : g ∈ V := by
          rcases hg with hg | ⟨hg, _⟩
          · rcases (c3 g).1 hg with hg | ⟨hg, _⟩
            · exact ((b2.mem g).1 hg).1
            · exact ((ha g).1 hg).1
          · exact ((hb g).1 hg).1
        refine ⟨hV, fun hc => ?_⟩
        have hf := fin g hV
        rw [if_pos hc, d2] at hf
        rcases hg with hg | ⟨hg, _⟩
        · split_ifs at hf
          exact mem₁ g hg hf
        · rw [if_pos (List.mem_map_of_mem hg)] at hf; exact absurd hf (Option.some_ne_none _)
      · rintro ⟨hV, hc⟩
        by_cases h0 : g ∈ (giveT u a ((dealT s L).val.1, (dealT s L).val.2)).val.2
        · exact .inl h0
        · have h0' := fun h => h0 ((c3 g).2 h)
          have hL : cutting L g = [] := by
            by_contra hL; exact h0' (.inl ((b2.mem g).2 ⟨hV, hL⟩))
          have f0 : F g.name = none := by rw [b2.get g hV, if_pos hL]
          have hna : g ∉ a := fun h => h0' (.inr ⟨h, f0⟩)
          have h1 : cuts u.2.1 g = false := by
            by_contra h; exact hna ((ha g).2 ⟨hV, by simpa using h⟩)
          rw [cutting_cons, hL, h1] at hc
          have h2 : cuts (u.2.2.1 + 1) g = true := by
            by_contra h; exact hc (by simp [h])
          refine .inr ⟨(hb g).2 ⟨hV, h2, h1⟩, ?_⟩
          rw [c2, if_neg (fun h => hna ((inj g hV a (sl _ _).1).1 h)), f0]
    · -- the length
      have sz : ∀ (M' M l : List Gen) (_ : ∀ g, g ∈ M' → g ∈ M ∨ g ∈ l), (M'.map Gen.name).Nodup → M'.length ≤ M.length + l.length := fun M' M l hm hn => by
        rw [← List.length_append]
        exact (List.subperm_of_subset (List.Nodup.of_map _ hn) fun g hg => List.mem_append.2 (hm g hg)).length_le
      have z1 := sz _ _ a (fun g hg => ((c3 g).1 hg).imp_right And.left) c4
      have z2 := sz _ _ b (fun g hg => ((d3 g).1 hg).imp_right And.left) d4
      have z3 : a.length ≤ w := (sl _ _).2.1
      have z4 : b.length ≤ w := (sl _ _).2.1
      rw [e.1, List.length_cons]
      have : (giveT u b (giveT u a (dealT s L).val).val).val.2.length ≤ (dealT s L).val.2.length + a.length + b.length := z2.trans (Nat.add_le_add_right z1 _)
      calc _ ≤ _ := this
        _ ≤ 2 * w * L.length + w + w := by omega
        _ = _ := by ring
    · have z3 : a.length ≤ w := (sl _ _).2.1
      have z4 : b.length ≤ w := (sl _ _).2.1
      have q1 := (sl u.2.1 (fun _ => true)).2.2
      have q2 := (sl (u.2.2.1 + 1) (fun _ => true)).2.2
      have k1 := (h.sees u.2.1).2
      have k2 := (h.sees (u.2.2.1 + 1)).2
      have m1 := Nat.mul_le_mul_right (2 * P.unit s.gens.size 0 + 1) z3
      have m2 := Nat.mul_le_mul_right (2 * P.unit s.gens.size 0 + 1) z4
      rw [e.2, List.length_cons, Nat.add_mul]
      have c5 : (giveT u a (dealT s L).val).cost ≤ _ := c5
      have d5 : (giveT u b (giveT u a (dealT s L).val).val).cost ≤ _ := d5
      omega

/-- The steps of a new family that belong to no generation, for one change. -/
def dealK (w κ P : ℕ) : ℕ := 2 * κ + 2 * w + 5 + 2 * (w * (2 * P + 1)) + 2 * w * (P + 2) + P + 3

/-- **The next family of real names.** -/
theorem expose_next {P : Price} (hP : TableGood Table.Is P) {s : GroupSt T A A'} {V : List Gen} {w κ : ℕ} (h : Seer s V w κ) (q : Lent) (D : ℕ) (L : List Shift) {f : Bool × ℕ} (hf : s.fam = some f) : let r := exposeT q D L s
    ∃ M : List Gen, (M.Nodup ∧ ∀ g ∈ M, g ∈ V ∧ cutting L g ≠ []) ∧ (Tagged { s with fam := some (true, D) } r.val) ∧
      r.cost ≤ (M.map fun g => ((s.searches g.name).map fun n => (T.name.set (r.val.ask q) g D (cutting L g) n).cost).getD 0).sum + (L.length + 1) * dealK w κ (P.unit s.gens.size 0) := by
  intro r
  obtain ⟨F, a1, a2, a3, a4⟩ := deal hP h L
  let B := (dealT s L).val.1
  let M := (dealT s L).val.2
  let s₀ : GroupSt T A A' := { s with fam := some (true, D) }
  have e : r = (do
    let _ ← dealT s L
    eachT (fun g s' => do
      let l ← B.get g.name
      changeT (T.name.set (s'.ask q) g D (l.getD [])) g s') M s₀) := by show exposeT q D L s = _; unfold exposeT; rw [hf]; rfl
  obtain ⟨b1, b2⟩ := change_loop q (fun K g => T.name.set K g D ((B.get g.name).val.getD [])) (fun g => (B.get g.name).cost) (fun g s' => do
      let l ← B.get g.name
      changeT (T.name.set (s'.ask q) g D (l.getD [])) g s') (fun g s' => ⟨rfl, rfl⟩) M s₀ a2.nodup
  have rv : Tagged s₀ r.val := by rw [e]; exact b1
  have gb : ∀ g ∈ M, (B.get g.name).val.getD [] = cutting L g ∧ (B.get g.name).cost ≤ P.unit s.gens.size 0 := fun g hg => by
    obtain ⟨h1, h2⟩ := (a2.mem g).1 hg
    obtain ⟨c1, c2⟩ := ((hP (List Shift) s.gens.size 0 s.gens.size (Int.natCast_nonneg _) (by omega)).2 B F a1 g.name (Int.natCast_nonneg _) (by exact_mod_cast h.names.2 g h1)).1
    rw [c1, a2.get g h1, if_neg h2]; exact ⟨rfl, c2⟩
  refine ⟨M, ⟨List.Nodup.of_map _ a2.nodup, fun g hg => (a2.mem g).1 hg⟩, rv, ?_⟩
  have e1 : (M.map fun g => ((s₀.searches g.name).map fun n => (T.name.set (s₀.ask q) g D ((B.get g.name).val.getD []) n).cost).getD 0) =
      M.map fun g => ((s.searches g.name).map fun n => (T.name.set (r.val.ask q) g D (cutting L g) n).cost).getD 0 :=
    List.map_congr_left fun g hg => by rw [(gb g hg).1, rv.ask q]; rfl
  rw [e1] at b2
  have e2 : (M.map fun g => (B.get g.name).cost).sum ≤ M.length * P.unit s.gens.size 0 := by
    refine (List.sum_le_card_nsmul _ (P.unit s.gens.size 0) fun x hx => ?_).trans (by simp)
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hx
    exact (gb g hg).2
  have e3 : M.length * (P.unit s.gens.size 0 + 2) ≤ L.length * (2 * w * (P.unit s.gens.size 0 + 2)) := by
    refine (Nat.mul_le_mul_right _ a3).trans (le_of_eq ?_); ring
  have ec : r.cost = (dealT s L).cost + (eachT (fun g s' => do
      let l ← B.get g.name
      changeT (T.name.set (s'.ask q) g D (l.getD [])) g s') M s₀).cost := by rw [e]; rfl
  rw [ec]
  have e4 : (L.length + 1) * dealK w κ (P.unit s.gens.size 0) = L.length * (2 * κ + 2 * w + 5 + 2 * (w * (2 * P.unit s.gens.size 0 + 1))) + L.length * (2 * w * (P.unit s.gens.size 0 + 2)) + L.length * (P.unit s.gens.size 0 + 3) + dealK w κ (P.unit s.gens.size 0) := by
    unfold dealK; ring
  have e5 : P.unit s.gens.size 0 + 3 ≤ dealK w κ (P.unit s.gens.size 0) := by unfold dealK; omega
  rw [Nat.mul_add] at e3
  rw [e4]
  omega

/-- **The first family of real names.** -/
theorem expose_first {s : GroupSt T A A'} (q : Lent) (D : ℕ) (L : List Shift) (hf : s.fam = none) : let r := exposeT q D L s; let G := (T.log.kit s.logs).all D
    Tagged { s with fam := some (true, D) } r.val ∧ r.cost ≤ G.cost + (G.val.map fun g => (T.name.start (r.val.ask q) true D g D).cost).sum + 2 * G.val.length + 1 := by
  intro r G
  have e : r = (do let G ← G; eachT (startT q (true, D) D) G { s with fam := some (true, D) }) := by show exposeT q D L s = _; unfold exposeT; rw [hf]
  obtain ⟨b1, b2⟩ := start_loop q (true, D) D G.val { s with fam := some (true, D) }
  have rv : Tagged { s with fam := some (true, D) } r.val := by rw [e]; exact b1
  refine ⟨rv, ?_⟩
  rw [rv.ask q]
  have ec : r.cost = G.cost + (eachT (startT q (true, D) D) G.val { s with fam := some (true, D) }).cost := by rw [e]; rfl
  rw [ec]
  simp only at b2 ⊢
  omega

end RangeLIS.Curve.Ind.Comp.Honest
