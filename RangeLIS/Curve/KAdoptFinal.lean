import RangeLIS.Curve.KAdoptProf

/-!
# D4, one adoption: the changes at the last cut

**Paper:** `lem:high-step`.

"At the final cut retain both direct leg profiles and the per-pivot changes."

| program | here |
|---|---|
| `usedT` | `usedT_spec`: the pieces with a change, cut to the exits in use; on them they add up to the change |
| `endT` | `endT_last` |
| `finalT` | `finalT_spec`: all names; at most `2 H + 1` intervals each, in the coordinates of the cell (`Turned`) |
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Ind.Tall

open Steps
open RangeLIS.BelowHalf.Store (Splits)

variable {A : Maker} {F : Flank A} {W : Truth}

theorem splits_proper {g : ℤ → ℤ} {e : ℤ} : ∀ {P : List Piece} {lo : ℤ}, Splits g e lo P → ∀ q ∈ P, lo ≤ q.1 ∧ q.1 ≤ q.2.1 ∧ q.2.1 ≤ e
  | [], _, _, q, h => absurd h List.not_mem_nil
  | r :: P, lo, ⟨h1, _, h3⟩, q, h => by
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := splits_proper h3 q h; omega

/-- **The pieces in use.** -/
theorem usedT_spec {c₀ c₁ : ℤ} (hc : c₀ ≤ c₁) : ∀ (P : List Piece), (∀ q ∈ P, q.1 ≤ q.2.1) → let r := usedT c₀ c₁ P
    (∀ x, c₀ ≤ x → x ≤ c₁ → rSumOf 1 r.val x = rSumOf 1 P x) ∧ (∀ q ∈ r.val, q.1 ≤ q.2.1) ∧ r.val.length ≤ P.length ∧ r.cost ≤ 2 * P.length + 2 := by
  intro P hP r
  have ev : r.val = (P.filter fun p : Piece => decide (p.2.2 ≠ 0 ∧ p.1 ≤ c₁ ∧ c₀ ≤ p.2.1)).map fun p : Piece => (max p.1 c₀, min p.2.1 c₁, p.2.2) := by
    show (usedT c₀ c₁ P).val = _
    simp only [usedT, val_bind, val_mapL, val_filterL]
  have fl := List.length_filter_le (fun p : Piece => decide (p.2.2 ≠ 0 ∧ p.1 ≤ c₁ ∧ c₀ ≤ p.2.1)) P
  refine ⟨fun x h1 h2 => ?_, fun q hq => ?_, by rw [ev, List.length_map]; exact fl, ?_⟩
  · rw [ev]
    clear ev fl r
    induction P with
    | nil => rfl
    | cons a P ih =>
      have ih := ih fun q hq => hP q (List.mem_cons_of_mem _ hq)
      rw [List.filter_cons, sumOf_cons]
      split_ifs with u v v
      · rw [List.map_cons, sumOf_cons, ih, if_pos ⟨max_le v.1 h1, le_min v.2 h2⟩]
      · rw [List.map_cons, sumOf_cons, ih, if_neg fun z => v ⟨(le_max_left _ _).trans z.1, z.2.trans (min_le_left _ _)⟩]
      · have u : ¬ (a.2.2 ≠ 0 ∧ a.1 ≤ c₁ ∧ c₀ ≤ a.2.1) := by simpa using u
        have : a.2.2 = 0 := by by_contra z; exact u ⟨z, v.1.trans h2, h1.trans v.2⟩
        rw [ih, this, mul_zero, zero_add]
      · rw [ih, zero_add]
  · rw [ev] at hq
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hq
    obtain ⟨a1, a2⟩ := List.mem_filter.1 ha
    have a2 := of_decide_eq_true a2
    exact max_le (le_min (hP a a1) a2.2.1) (le_min a2.2.2 hc)
  · show (usedT c₀ c₁ P).cost ≤ _
    simp only [usedT, cost_bind, val_filterL, cost_mapL, cost_filterL]; omega

/-- **The last list.** -/
theorem endT_last : ∀ (V : List (List Piece)) (P : List Piece), (endT P V).val = (P :: V).getD V.length [] ∧ (endT P V).cost = V.length + 1
  | [], P => ⟨rfl, rfl⟩
  | Q :: V, P => by
    obtain ⟨a, b⟩ := endT_last V Q
    refine ⟨by simp only [endT, val_bind]; exact a, by simp only [endT, cost_bind, cost_tick, b, List.length_cons]; omega⟩

/-- **How a leg is written in the coordinates of the cell**: the name `i` becomes `s i`, the height `x` becomes `h x`. -/
structure Turned (f : ℤ → Piece → Shift) (s h : ℤ → ℤ) : Prop where
  name : ∀ i P, (f i P).1 = s i
  inj : ∀ i i', s i = s i' → i = i'
  piece : ∀ i (P : Piece) x, ((f i P).2.1 ≤ h x ∧ h x ≤ (f i P).2.2.1) ↔ P.1 ≤ x ∧ x ≤ P.2.1
  proper : ∀ i (P : Piece), P.1 ≤ P.2.1 → (f i P).2.1 ≤ (f i P).2.2.1
  value : ∀ i P, (f i P).2.2.2 = P.2.2

theorem turned_two : Turned (fun i P => (i, P)) id id := ⟨fun _ _ => rfl, fun _ _ h => h, fun _ _ _ => Iff.rfl, fun _ _ h => h, fun _ _ => rfl⟩

theorem turned_one (n : ℤ) : Turned (fun i P => (-i, n - P.2.1, n - P.1, P.2.2)) (fun i => -i) fun x => n - x :=
  ⟨fun _ _ => rfl, fun _ _ h => neg_injective h, fun _ _ _ => by dsimp only; omega, fun _ _ _ => by dsimp only; omega, fun _ _ => rfl⟩

variable {f : ℤ → Piece → Shift} {s h : ℤ → ℤ}

theorem Turned.line (t : Turned f s h) (i i' x : ℤ) : ∀ P : List Piece, nameLine (P.map (f i)) (s i') (h x) = if i' = i then rSumOf 1 P x else 0
  | [] => by simp [nameLine, rSumOf]
  | a :: P => by
    rw [List.map_cons, nameLine_cons, t.line i i' x P, t.name, t.value, sumOf_cons, one_mul]
    by_cases c : i' = i
    · subst c
      rw [if_pos rfl, if_pos rfl]
      congr 1
      exact if_congr (by rw [t.piece]; exact ⟨fun z => z.2, fun z => ⟨rfl, z⟩⟩) rfl rfl
    · rw [if_neg c, if_neg c, if_neg fun z => c (t.inj _ _ z.1).symm, add_zero]

/-- **The changes of all names at the last cut.**  `g i`: the change of the name `i`; from its height on it has the runs `V i`. -/
theorem finalT_spec (t : Turned f s h) (hc : F.c₀ ≤ F.c₁) {V : ℤ → List (List Piece)} {g : ℤ → ℤ → ℤ} {H M : ℕ} : ∀ I : List ℤ, I.Nodup →
    (∀ i ∈ I, 1 ≤ (V i).length ∧ (V i).length ≤ M ∧ Splits (g i) F.J.e (F.at_ i).2 ((V i).getD ((V i).length - 1) []) ∧ ((V i).getD ((V i).length - 1) []).length ≤ 2 * H + 1) → let r := F.finalT f (I.map fun i => (i, V i))
    (∀ v ∈ r.val, (∃ i ∈ I, v.1 = s i) ∧ v.2.1 ≤ v.2.2.1) ∧ r.val.length ≤ I.length * (2 * H + 1) ∧
      (∀ i ∈ I, ∀ x, F.c₀ ≤ x → x ≤ F.c₁ → x ≤ F.J.e → nameLine r.val (s i) (h x) = if (F.at_ i).2 ≤ x then g i x else 0) ∧ (∀ i, i ∉ I → ∀ x, nameLine r.val (s i) (h x) = 0) ∧
        r.cost ≤ I.length * (M + 4 * (2 * H + 1) + 6) + 1
  | [], _, _ => ⟨fun v h => absurd h List.not_mem_nil, Nat.zero_le _, fun i h => absurd h List.not_mem_nil, fun _ _ _ => rfl, Nat.le_add_left 1 _⟩
  | i :: I, nd, hI => by
    rw [List.nodup_cons] at nd
    obtain ⟨m1, m2, sp, le⟩ := hI i List.mem_cons_self
    obtain ⟨a1, a2, a3, a4, a5⟩ := finalT_spec t hc I nd.2 fun j hj => hI j (List.mem_cons_of_mem _ hj)
    set R := F.finalT f (I.map fun i => (i, V i)) with hR
    obtain ⟨e1, e2⟩ := endT_last (V i) []
    have e1 : (endT [] (V i)).val = (V i).getD ((V i).length - 1) [] := by
      rw [e1, show (V i).length = (V i).length - 1 + 1 by omega]; rfl
    set P := (V i).getD ((V i).length - 1) [] with hP
    obtain ⟨u1, u2, u3, u4⟩ := usedT_spec hc P fun q hq => (splits_proper sp q hq).2.1
    have ev : (F.finalT f ((i :: I).map fun i => (i, V i))).val = ((usedT F.c₀ F.c₁ P).val.map (f i)) ++ R.val := by
      simp only [List.map_cons, Flank.finalT, val_bind, val_mapL, val_appendL, e1]; rfl
    have ec : (F.finalT f ((i :: I).map fun i => (i, V i))).cost = 1 + ((endT [] (V i)).cost + ((usedT F.c₀ F.c₁ P).cost + (((usedT F.c₀ F.c₁ P).val.length + 1) + (R.cost + ((usedT F.c₀ F.c₁ P).val.length + 1))))) := by
      simp only [List.map_cons, Flank.finalT, cost_bind, cost_tick, val_mapL, cost_mapL, cost_appendL, List.length_map, e1]; rfl
    refine ⟨fun v hv => ?_, ?_, fun j hj x h1 h2 h3 => ?_, fun j hj x => ?_, ?_⟩
    · rw [ev] at hv
      rcases List.mem_append.1 hv with hv | hv
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hv
        exact ⟨⟨i, List.mem_cons_self, t.name _ _⟩, t.proper _ _ (u2 q hq)⟩
      · obtain ⟨⟨j, b1, b2⟩, b3⟩ := a1 v hv
        exact ⟨⟨j, List.mem_cons_of_mem _ b1, b2⟩, b3⟩
    · rw [ev, List.length_append, List.length_map, List.length_cons, add_mul]; omega
    · rw [ev, nameLine_append, t.line]
      rcases List.mem_cons.1 hj with rfl | hj
      · rw [if_pos rfl, a4 _ nd.1, add_zero, u1 x h1 h2]
        obtain ⟨b1, b2⟩ := sumOf_splits 1 sp
        split_ifs with c
        · rw [b1 x c h3, one_mul]
        · exact b2 x (not_le.1 c)
      · rw [if_neg fun z : j = i => nd.1 (z ▸ hj), zero_add, a3 j hj x h1 h2 h3]
    · rw [List.mem_cons, not_or] at hj
      rw [ev, nameLine_append, t.line, if_neg hj.1, a4 j hj.2, add_zero]
    · rw [ec, List.length_cons, add_mul]; omega

end RangeLIS.Curve.Ind.Tall
