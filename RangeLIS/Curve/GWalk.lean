import RangeLIS.Curve.GStatements

/-!
# One group: the list of the visited terms is right (`WalkGood`)

**Paper:** `lem:group-points`.

`walk_aux` is the induction over the exits.  `o` is the exit before, `cur` the terms with this exit.  A term with the exit `j` either had the exit `o` too, or its exits begin after `o`; these two parts are disjoint, and that is why every term is put on the list once.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.One

open Steps

variable {α : Type}

theorem numT_eq : ∀ (L : List α) (n : ℕ), (numT n L).val = ((L.zipIdx n).map Prod.swap, n + L.length) ∧ (numT n L).cost = L.length + 1
  | [], n => by simp [numT]
  | x :: L, n => by
    obtain ⟨h1, h2⟩ := numT_eq L (n + 1)
    simp only [numT, val_bind, cost_bind, val_pure, cost_pure, cost_tick, h1, h2, List.zipIdx_cons, List.map_cons, List.length_cons, Prod.swap]
    exact ⟨by rw [Prod.mk.injEq]; exact ⟨rfl, by omega⟩, by omega⟩

theorem num_snd (L : List α) (n : ℕ) : ((L.zipIdx n).map Prod.swap).map Prod.snd = L := by
  rw [List.map_map]; exact List.zipIdx_map_fst n L

theorem mem_num {L : List α} {n : ℕ} {q : ℕ × α} (h : q ∈ (L.zipIdx n).map Prod.swap) : n ≤ q.1 ∧ L[q.1 - n]? = some q.2 := by
  obtain ⟨⟨x, k⟩, hx, rfl⟩ := List.mem_map.1 h
  exact List.mk_mem_zipIdx_iff_le_and_getElem?_sub.1 hx

theorem exit_iff {j : ℤ} {z : Box} : exit j z = true ↔ z.c₁ ≤ j ∧ j ≤ z.c₂ := by unfold exit; exact decide_eq_true_iff

/-- What the walk returns from the request `i` on. -/
structure Walked (box : α → Box) (All : List α) (m : ℕ) (cur : List (ℕ × α)) (o : Option ℤ) (i : ℤ) (js : List ℤ) (r κ : ℕ) (w : Steps (List (α × ℤ) × List (List (ℕ × α)))) : Prop where
  each : ∀ x ∈ w.val.1, x.1 ∈ All ∧ (∀ j' ∈ o, j' < (box x.1).c₁) ∧ ∃ (k : ℕ) (j : ℤ), js[k]? = some j ∧ x.2 = i + k ∧ exit j (box x.1) = true ∧
    ∀ (k' : ℕ) (j' : ℤ), js[k']? = some j' → exit j' (box x.1) = true → k ≤ k'
  once : (w.val.1.map Prod.fst).Subperm (All.filter fun x => o.all fun j' => decide (j' < (box x).c₁))
  all : ∀ x ∈ All, ∀ j ∈ js, exit j (box x) = true → x ∈ w.val.1.map Prod.fst ∨ ∃ j' ∈ o, (box x).c₁ ≤ j'
  near : List.Forall₂ (fun j N => (N.map Prod.snd).Perm (All.filter fun x => exit j (box x)) ∧ ∀ q ∈ N, q ∈ cur ∨ m ≤ q.1 ∧ (w.val.1.map Prod.fst)[q.1 - m]? = some q.2) js w.val.2
  short : w.val.1.length ≤ r * js.length
  cost : w.cost ≤ (κ + 6 * r + 8) * js.length + 1

theorem walk_aux (near : ℤ → Steps (List α)) (box : α → Box) (All : List α) (r κ : ℕ) : ∀ (js : List ℤ) (m : ℕ) (cur : List (ℕ × α)) (o : Option ℤ) (i : ℤ),
    js.Pairwise (· ≤ ·) → (∀ j ∈ js, (near j).val = All.filter (fun x => exit j (box x)) ∧ (near j).cost ≤ κ ∧ (near j).val.length ≤ r) →
    (∀ j' ∈ o, ∀ j ∈ js, j' ≤ j) → (cur.map Prod.snd).Perm (All.filter fun x => o.any fun j' => exit j' (box x)) → cur.length ≤ r →
    Walked box All m cur o i js r κ (walkT near box m cur o i js)
  | [], m, cur, o, i, _, _, _, _, _ => ⟨by simp [walkT], by simp [walkT, List.nil_subperm], by simp, by simp [walkT], by simp [walkT], by simp [walkT]⟩
  | j :: J, m, cur, o, i, hs, hn, ho, hc, hl => by
    obtain ⟨n1, n2, n3⟩ := hn j List.mem_cons_self
    obtain ⟨s1, s2⟩ := List.pairwise_cons.1 hs
    set N := (All.filter fun x => exit j (box x)).filter (fun x => o.all fun j' => decide (j' < (box x).c₁)) with hN
    set cur' := cur.filter (fun x => decide (j ≤ (box x.2).c₂)) ++ (N.zipIdx m).map Prod.swap with hcur
    have memN : ∀ {x}, x ∈ N ↔ x ∈ All ∧ exit j (box x) = true ∧ ∀ j' ∈ o, j' < (box x).c₁ := fun {x} => by
      rw [hN, List.mem_filter, List.mem_filter, and_assoc]; simp [Option.all_eq_true]
    have lN : N.length ≤ r := (List.length_filter_le _ _).trans (n1 ▸ n3)
    -- the terms with the exit `j`
    have perm : (cur'.map Prod.snd).Perm (All.filter fun x => exit j (box x)) := by
      rw [hcur, List.map_append, num_snd]
      have e1 : (cur.filter fun x => decide (j ≤ (box x.2).c₂)).map Prod.snd = (cur.map Prod.snd).filter fun x => decide (j ≤ (box x).c₂) := by
        rw [List.filter_map]; rfl
      rw [e1]
      refine ((hc.filter _).append_right N).trans ?_
      refine List.Perm.trans (List.Perm.of_eq ?_) (List.filter_append_perm (fun x => o.any fun j' => exit j' (box x)) (All.filter fun x => exit j (box x)))
      congr 1
      · rw [List.filter_filter, List.filter_filter]
        refine List.filter_congr fun x _ => ?_
        rw [Bool.eq_iff_iff]
        cases o with
        | none => simp
        | some j' =>
          have := ho j' rfl j List.mem_cons_self
          simp only [Option.any_some, Bool.and_eq_true, decide_eq_true_eq, exit_iff]
          omega
      · rw [hN]
        refine List.filter_congr fun x hx => ?_
        have hx := exit_iff.1 (List.mem_filter.1 hx).2
        rw [Bool.eq_iff_iff]
        cases o with
        | none => simp
        | some j' =>
          have := ho j' rfl j List.mem_cons_self
          simp only [Option.all_some, Option.any_some, decide_eq_true_eq, Bool.not_eq_true', ← Bool.not_eq_true, exit_iff]
          omega
    have lc : cur'.length ≤ r := by
      have := perm.length_eq
      rw [List.length_map] at this
      rw [this, ← n1]; exact n3
    have W := walk_aux near box All r κ J (m + N.length) cur' (some j) (i + 1) s2 (fun j' h => hn j' (List.mem_cons_of_mem _ h)) (fun j' h => by cases h; exact s1) (by simpa using perm) lc
    set w := walkT near box (m + N.length) cur' (some j) (i + 1) J with hw
    have e : (walkT near box m cur o i (j :: J)).val = (N.map (fun x => (x, i)) ++ w.val.1, cur' :: w.val.2) := by
      simp only [walkT, val_bind, val_pure, val_filterL, val_appendL, val_mapL, n1, (numT_eq _ _).1, ← hN, ← hcur, ← hw]
    have ec : (walkT near box m cur o i (j :: J)).cost ≤ κ + 6 * r + 8 + w.cost := by
      have l1 : (All.filter fun x => exit j (box x)).length ≤ r := n1 ▸ n3
      have l2 := List.length_filter_le (fun x : ℕ × α => decide (j ≤ (box x.2).c₂)) cur
      simp only [walkT, val_bind, cost_bind, cost_pure, cost_tick, val_filterL, cost_filterL, val_appendL, cost_appendL, val_mapL, cost_mapL, n1, (numT_eq _ _).1, (numT_eq _ _).2, ← hN, ← hcur, ← hw, List.length_map]
      omega
    have fst : (N.map (fun x => (x, i)) ++ w.val.1).map Prod.fst = N ++ w.val.1.map Prod.fst := by
      rw [List.map_append, List.map_map]; congr 1; exact List.map_id N
    -- where the members of `cur'` are
    have place : ∀ q ∈ cur', q ∈ cur ∨ m ≤ q.1 ∧ (N ++ w.val.1.map Prod.fst)[q.1 - m]? = some q.2 := fun q hq => by
      rcases List.mem_append.1 hq with h | h
      · exact Or.inl (List.mem_filter.1 h).1
      · obtain ⟨h1, h2⟩ := mem_num h
        have h3 := (List.getElem?_eq_some_iff.1 h2).1
        exact Or.inr ⟨h1, by rw [List.getElem?_append_left h3]; exact h2⟩
    have hit : ∀ x ∈ All, exit j (box x) = true → x ∈ N ∨ ∃ j' ∈ o, (box x).c₁ ≤ j' := fun x hx hj => by
      by_cases h : ∀ j' ∈ o, j' < (box x).c₁
      · exact Or.inl (memN.2 ⟨hx, hj, h⟩)
      · push_neg at h; exact Or.inr h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [e]
      intro x hx
      rcases List.mem_append.1 hx with h | h
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
        obtain ⟨y1, y2, y3⟩ := memN.1 hy
        exact ⟨y1, y3, 0, j, rfl, by simp, y2, fun _ _ _ _ => Nat.zero_le _⟩
      · obtain ⟨x1, x2, k, j₁, x3, x4, x5, x6⟩ := W.each x h
        have hj : j < (box x.1).c₁ := x2 j rfl
        refine ⟨x1, fun j' h' => (ho j' h' j List.mem_cons_self).trans_lt hj, k + 1, j₁, x3, by rw [x4]; push_cast; ring, x5, fun k' j' h1 h2 => ?_⟩
        cases k' with
        | zero =>
          have : j = j' := by simpa using h1
          subst this
          have := exit_iff.1 h2; omega
        | succ k' => exact Nat.succ_le_succ (x6 k' j' (by simpa using h1) h2)
    · rw [e]; dsimp only; rw [fst]
      set X := All.filter fun x => o.all fun j' => decide (j' < (box x).c₁) with hX
      have e1 : (All.filter fun x => (some j).all fun j' => decide (j' < (box x).c₁)) = X.filter fun x => decide (j < (box x).c₁) := by
        rw [hX, List.filter_filter]
        refine List.filter_congr fun x _ => ?_
        rw [Bool.eq_iff_iff]
        cases o with
        | none => simp
        | some j' =>
          have := ho j' rfl j List.mem_cons_self
          simp only [Option.all_some, Bool.and_eq_true, decide_eq_true_eq]
          omega
      have e2 : N.Sublist (X.filter fun x => !decide (j < (box x).c₁)) := by
        have : N = (X.filter fun x => !decide (j < (box x).c₁)).filter fun x => exit j (box x) := by
          rw [hN, hX, List.filter_filter, List.filter_filter, List.filter_filter]
          refine List.filter_congr fun x _ => ?_
          rw [Bool.eq_iff_iff]
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, exit_iff]
          have : (box x).c₁ ≤ j → ¬j < (box x).c₁ := fun h => by omega
          tauto
        rw [this]; exact List.filter_sublist
      have w1 := W.once
      rw [e1] at w1
      exact (List.perm_append_comm.subperm.trans (w1.append e2.subperm)).trans (List.filter_append_perm (fun x => decide (j < (box x).c₁)) X).subperm
    · rw [e]; dsimp only; rw [fst]
      intro x hx j₁ h1 h2
      have key : exit j (box x) = true → x ∈ N ++ w.val.1.map Prod.fst ∨ ∃ j' ∈ o, (box x).c₁ ≤ j' := fun h => (hit x hx h).imp_left fun h => List.mem_append_left _ h
      rcases List.mem_cons.1 h1 with rfl | h1
      · exact key h2
      · rcases W.all x hx j₁ h1 h2 with h | ⟨j', h, h'⟩
        · exact Or.inl (List.mem_append_right _ h)
        · cases h
          have := exit_iff.1 h2
          have := s1 j₁ h1
          exact key (exit_iff.2 ⟨h', by omega⟩)
    · rw [e]; dsimp only; rw [fst]
      refine .cons ⟨perm, place⟩ (W.near.imp fun j₁ N₁ h => ⟨h.1, fun q hq => ?_⟩)
      rcases h.2 q hq with h | ⟨h1, h2⟩
      · exact place q h
      · refine Or.inr ⟨by omega, ?_⟩
        rw [List.getElem?_append_right (by omega), show q.1 - m - N.length = q.1 - (m + N.length) by omega]
        exact h2
    · rw [e]
      simp only [List.length_append, List.length_map, List.length_cons]
      have := W.short
      rw [Nat.mul_succ]; omega
    · refine ec.trans ?_
      have := W.cost
      rw [List.length_cons, Nat.mul_succ]; omega

theorem walkGood : WalkGood := by
  refine ⟨8, fun α near box All r κ js hs hn => ?_⟩
  have W := walk_aux near box All r κ js 0 [] none 0 hs hn (by simp) (by simp) (by simp)
  intro w
  have near : List.Forall₂ (fun j N => (N.map Prod.snd).Perm (All.filter fun x => exit j (box x)) ∧ ∀ q ∈ N, (w.val.1.map Prod.fst)[q.1]? = some q.2) js w.val.2 :=
    W.near.imp fun j N h => ⟨h.1, fun q hq => by
      rcases h.2 q hq with h | h
      · cases h
      · simpa using h.2⟩
  refine ⟨W.once.trans (List.filter_sublist).subperm, fun x => ⟨fun h => ?_, fun ⟨h1, j, h2, h3⟩ => ?_⟩, fun x hx => ?_, near, W.short, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
    obtain ⟨y1, -, k, j, y2, -, y3, -⟩ := W.each y hy
    exact ⟨y1, j, List.mem_of_getElem? y2, y3⟩
  · rcases W.all x h1 j h2 h3 with h | ⟨j', h, -⟩
    · exact h
    · cases h
  · obtain ⟨-, -, k, j, y2, y3, y4, y5⟩ := W.each x hx
    refine ⟨by omega, fun i j' h => ⟨fun h' => ?_, fun h' => ?_⟩⟩
    · have := y5 i j' h h'; omega
    · have : i = k := by omega
      subst this
      rw [y2] at h; cases h; exact y4
  · refine W.cost.trans ?_
    nlinarith [Nat.zero_le (κ * js.length), Nat.zero_le (r * js.length)]

/-- **No number twice for one request.** -/
theorem walk_names (near : ℤ → Steps (List α)) (box : α → Box) : ∀ (js : List ℤ) (m : ℕ) (cur : List (ℕ × α)) (o : Option ℤ) (i : ℤ), (cur.map Prod.fst).Nodup → (∀ q ∈ cur, q.1 < m) →
    ∀ N ∈ (walkT near box m cur o i js).val.2, (N.map Prod.fst).Nodup
  | [], _, _, _, _, _, _ => by simp [walkT]
  | j :: J, m, cur, o, i, h1, h2 => by
    set N := (near j).val.filter (fun x => o.all fun j' => decide (j' < (box x).c₁)) with hN
    set cur' := cur.filter (fun x => decide (j ≤ (box x.2).c₂)) ++ (N.zipIdx m).map Prod.swap with hcur
    have e : (walkT near box m cur o i (j :: J)).val.2 = cur' :: (walkT near box (m + N.length) cur' (some j) (i + 1) J).val.2 := by
      simp only [walkT, val_bind, val_pure, val_filterL, val_appendL, val_mapL, (numT_eq _ _).1, ← hN, ← hcur]
    have old : ∀ q ∈ cur.filter (fun x => decide (j ≤ (box x.2).c₂)), q.1 < m := fun q h => h2 q (List.mem_filter.1 h).1
    have new : ∀ q ∈ (N.zipIdx m).map Prod.swap, m ≤ q.1 ∧ q.1 < m + N.length := fun q h => by
      obtain ⟨a, b⟩ := mem_num h
      have := (List.getElem?_eq_some_iff.1 b).1
      exact ⟨a, by omega⟩
    have nd : (cur'.map Prod.fst).Nodup := by
      rw [hcur, List.map_append]
      refine List.Nodup.append (h1.sublist (List.filter_sublist.map _)) ?_ fun x a b => ?_
      · have : ((N.zipIdx m).map Prod.swap).map Prod.fst = List.range' m N.length := by rw [List.map_map]; exact List.zipIdx_map_snd m N
        rw [this]; exact List.nodup_range'
      · obtain ⟨q, q1, rfl⟩ := List.mem_map.1 a
        obtain ⟨q', q2, e⟩ := List.mem_map.1 b
        have := old q q1
        have := (new q' q2).1
        omega
    have lt : ∀ q ∈ cur', q.1 < m + N.length := fun q h => by
      rcases List.mem_append.1 h with h | h
      · have := old q h; omega
      · exact (new q h).2
    intro N' h
    rw [e] at h
    rcases List.mem_cons.1 h with rfl | h
    · exact nd
    · exact walk_names near box J _ cur' (some j) (i + 1) nd lt N' h

end RangeLIS.Curve.One
