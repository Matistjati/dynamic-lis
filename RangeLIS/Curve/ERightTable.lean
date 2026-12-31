import RangeLIS.Curve.ERightGrow

/-!
# E3, first change: the tables of a triangle

**Paper:** `lem:right`.

* `scan`: a program that goes through a list of terms with different numbers and changes the table at each of them.
* `cells_build`, `cells_event` (B4), **`fasts_build`**, **`fasts_event`** (the selectors): what the tables hold afterwards.
* `deep`: the number of terms is a power of `n`, so a table costs `≲ 1`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve.Few

open Steps WaveLIS
open RangeLIS.BelowHalf (incidentS)
open RangeLIS.BelowHalf.Store (Table)
open RangeLIS.BelowHalf.Piece (tab_spec Turns)
open RangeLIS.Curve.Little
open DynLIS.CubeOuter (Price lg)

variable {σs σl : Type} {α : Type} {m : ℕ}

/-- **A walk over terms with different numbers.** `new e o`: what the place of `e` holds after the walk if it held `o`; `w e o`: its price. -/
theorem scan (run : List Item → Table α → Steps (Table α)) (new : Item → Option α → Option α) (w : Item → Option α → ℕ) (h0 : ∀ T, (run [] T).val = T ∧ (run [] T).cost ≤ 1)
    (h1 : ∀ e es T F, Table.Is 0 (m : ℤ) T F → e.id ≤ m → ∃ T', (run (e :: es) T).val = (run es T').val ∧ Table.Is 0 (m : ℤ) T' (fun j => if j = (e.id : ℤ) then new e (F e.id) else F j) ∧
      (run (e :: es) T).cost ≤ w e (F e.id) + (run es T').cost) :
    ∀ (es : List Item) (T : Table α) (F : ℤ → Option α), Table.Is 0 (m : ℤ) T F → (∀ e ∈ es, e.id ≤ m) → (es.map (·.id)).Nodup →
      ∃ F', Table.Is 0 (m : ℤ) (run es T).val F' ∧ (∀ e ∈ es, F' e.id = new e (F e.id)) ∧ (∀ i, (∀ e ∈ es, (e.id : ℤ) ≠ i) → F' i = F i) ∧ (run es T).cost ≤ (es.map fun e => w e (F e.id)).sum + 1
  | [], T, F, H, _, _ => ⟨F, by rw [(h0 T).1]; exact H, fun e h => by simp at h, fun i _ => rfl, by simpa using (h0 T).2⟩
  | e :: es, T, F, H, hi, hd => by
    obtain ⟨T', a, b, c⟩ := h1 e es T F H (hi e (by simp))
    have hd' := List.nodup_cons.1 hd
    have ne : ∀ e' ∈ es, (e'.id : ℤ) ≠ e.id := fun e' he h => hd'.1 (List.mem_map.2 ⟨e', he, Int.natCast_inj.1 h⟩)
    obtain ⟨F', f1, f2, f3, f4⟩ := scan run new w h0 h1 es T' _ b (fun e he => hi e (by simp [he])) hd'.2
    refine ⟨F', by rw [a]; exact f1, fun e' he => ?_, fun i hi => ?_, ?_⟩
    · rcases List.mem_cons.1 he with rfl | he
      · rw [f3 _ ne, if_pos rfl]
      · rw [f2 e' he, if_neg (ne e' he)]
    · rw [f3 i fun e' he => hi e' (by simp [he]), if_neg fun h => hi e (by simp) h.symm]
    · have : (es.map fun e' => w e' (if (e'.id : ℤ) = (e.id : ℤ) then new e (F e.id) else F e'.id)) = es.map fun e' => w e' (F e'.id) := List.map_congr_left fun e' he => by rw [if_neg (ne e' he)]
      rw [this] at f4
      rw [List.map_cons, List.sum_cons]
      omega

theorem keep_at {F : ℤ → Option α} {i : ℤ} : (fun j => if j = i then F i else F j) = F := by
  funext j; split_ifs with h
  · rw [h]
  · rfl

/-! ### The cells of B4 -/

theorem cells_build (K : Kit σs σl) (q : Site) (s₀ : ℕ) {es : List Item} {T : Table (Little.Cell σs σl)} {F : ℤ → Option (Little.Cell σs σl)} (H : Table.Is 0 (m : ℤ) T F) (hi : ∀ e ∈ es, e.id ≤ m) (hd : (es.map (·.id)).Nodup) :
    ∃ F', Table.Is 0 (m : ℤ) (cellsBuildT K q s₀ es T).val F' ∧ ∀ e ∈ es, F' e.id = some (cellBuildT K q s₀ e).val := by
  obtain ⟨F', a, b, -, -⟩ := scan (cellsBuildT K q s₀) (fun e _ => some (cellBuildT K q s₀ e).val) (fun e _ => (cellBuildT K q s₀ e).cost + lg m + 3) (fun T => by simp [cellsBuildT]) (fun e es T F H hi => by
    obtain ⟨p1, p2⟩ := ((tab_spec (m := m)).2.2 T F H e.id hi).2 (cellBuildT K q s₀ e).val
    refine ⟨(T.put e.id (cellBuildT K q s₀ e).val).val, by simp only [cellsBuildT, val_bind], p1, ?_⟩
    simp only [cellsBuildT, cost_bind, cost_tick]; omega) es T F H hi hd
  exact ⟨F', a, b⟩

theorem cells_event (K : Kit σs σl) (q : Site) (s : ℕ) (up : Bool) (z : Point) {es : List Item} {T : Table (Little.Cell σs σl)} {F : ℤ → Option (Little.Cell σs σl)} (H : Table.Is 0 (m : ℤ) T F) (hi : ∀ e ∈ es, e.id ≤ m)
    (hd : (es.map (·.id)).Nodup) : ∃ F', Table.Is 0 (m : ℤ) (cellsEventT K q s up z es T).val F' ∧ (∀ e ∈ es, F' e.id = (F e.id).map fun c => (cellEventT K q s up z c).val) ∧ ∀ i, (∀ e ∈ es, (e.id : ℤ) ≠ i) → F' i = F i := by
  obtain ⟨F', a, b, c, -⟩ := scan (cellsEventT K q s up z) (fun e o => o.map fun c => (cellEventT K q s up z c).val) (fun e o => (o.map fun c => (cellEventT K q s up z c).cost).getD 0 + 2 * lg m + 5) (fun T => by simp [cellsEventT]) (fun e es T F H hi => by
    obtain ⟨⟨g1, g2⟩, g3⟩ := (tab_spec (m := m)).2.2 T F H e.id hi
    cases h : F e.id with
    | none =>
      refine ⟨T, by simp only [cellsEventT, val_bind, g1, h], ?_, by simp only [cellsEventT, cost_bind, cost_tick, g1, h]; omega⟩
      rw [Option.map_none, ← h, keep_at]; exact H
    | some c =>
      obtain ⟨p1, p2⟩ := g3 (cellEventT K q s up z c).val
      refine ⟨(T.put e.id (cellEventT K q s up z c).val).val, by simp only [cellsEventT, val_bind, g1, h], p1, ?_⟩
      simp only [cellsEventT, cost_bind, cost_tick, g1, h, Option.map_some, Option.getD_some]; omega) es T F H hi hd
  exact ⟨F', a, b, c⟩

/-! ### The selectors -/

/-- The birth of the selectors at one term with the cell `c`. -/
def born (K : Kit σs σl) (q : Site) (s₀ : ℕ) (e : Item) : Option (Little.Cell σs σl) → Option (Steps Fast)
  | some (.high c) => some (fastBuildT K q s₀ e c)
  | _ => none

theorem fasts_build (K : Kit σs σl) (q : Site) (s₀ : ℕ) {C : Table (Little.Cell σs σl)} {FC : ℤ → Option (Little.Cell σs σl)} (HC : Table.Is 0 (m : ℤ) C FC) {es : List Item} {T : Table Fast} {F : ℤ → Option Fast} (H : Table.Is 0 (m : ℤ) T F)
    (hi : ∀ e ∈ es, e.id ≤ m) (hd : (es.map (·.id)).Nodup) : ∃ F', Table.Is 0 (m : ℤ) (fastsT K q s₀ C es T).val F' ∧ (∀ e ∈ es, ∀ c, FC e.id = some (.high c) → F' e.id = some (fastBuildT K q s₀ e c).val) ∧
      (fastsT K q s₀ C es T).cost ≤ (es.map fun e => ((born K q s₀ e (FC e.id)).map Steps.cost).getD 0 + (2 * lg m + 5)).sum + 1 := by
  obtain ⟨F', a, b, -, d⟩ := scan (fastsT K q s₀ C) (fun e o => ((born K q s₀ e (FC e.id)).map fun r => some r.val).getD o) (fun e _ => ((born K q s₀ e (FC e.id)).map Steps.cost).getD 0 + (2 * lg m + 5)) (fun T => by simp [fastsT]) (fun e es T F H hi => by
    obtain ⟨⟨g1, g2⟩, -⟩ := (tab_spec (m := m)).2.2 C FC HC e.id hi
    cases h : FC e.id with
    | none =>
      refine ⟨T, by simp only [fastsT, val_bind, g1, h], ?_, by simp only [fastsT, cost_bind, cost_tick, g1, h, born]; omega⟩
      simp only [born, Option.map_none, Option.getD_none, keep_at]; exact H
    | some c => cases c with
      | ord o =>
        refine ⟨T, by simp only [fastsT, val_bind, g1, h], ?_, by simp only [fastsT, cost_bind, cost_tick, g1, h, born]; omega⟩
        simp only [born, Option.map_none, Option.getD_none, keep_at]; exact H
      | high c =>
        obtain ⟨p1, p2⟩ := ((tab_spec (m := m)).2.2 T F H e.id hi).2 (fastBuildT K q s₀ e c).val
        refine ⟨(T.put e.id (fastBuildT K q s₀ e c).val).val, by simp only [fastsT, val_bind, g1, h], p1, ?_⟩
        simp only [fastsT, cost_bind, cost_tick, g1, h, born, Option.map_some, Option.getD_some]; omega) es T F H hi hd
  exact ⟨F', a, fun e he c h => by rw [b e he, h]; rfl, d⟩

/-- An event of the selectors at one term. -/
def moved (K : Kit σs σl) (q : Site) (s : ℕ) : Option (Little.Cell σs σl) → Option Fast → Option (Steps Fast)
  | some (.high c), some E => some (fastEventT K q s c E)
  | _, _ => none

theorem fasts_event (K : Kit σs σl) (q : Site) (s : ℕ) {C : Table (Little.Cell σs σl)} {FC : ℤ → Option (Little.Cell σs σl)} (HC : Table.Is 0 (m : ℤ) C FC) {es : List Item} {T : Table Fast} {F : ℤ → Option Fast} (H : Table.Is 0 (m : ℤ) T F)
    (hi : ∀ e ∈ es, e.id ≤ m) (hd : (es.map (·.id)).Nodup) : ∃ F', Table.Is 0 (m : ℤ) (fastsEventT K q s C es T).val F' ∧ (∀ e ∈ es, ∀ c E, FC e.id = some (.high c) → F e.id = some E → F' e.id = some (fastEventT K q s c E).val) ∧
      (∀ i, (∀ e ∈ es, (e.id : ℤ) ≠ i) → F' i = F i) ∧ (fastsEventT K q s C es T).cost ≤ (es.map fun e => ((moved K q s (FC e.id) (F e.id)).map Steps.cost).getD 0 + (3 * lg m + 7)).sum + 1 := by
  obtain ⟨F', a, b, c, d⟩ := scan (fastsEventT K q s C) (fun e o => ((moved K q s (FC e.id) o).map fun r => some r.val).getD o) (fun e o => ((moved K q s (FC e.id) o).map Steps.cost).getD 0 + (3 * lg m + 7)) (fun T => by simp [fastsEventT]) (fun e es T F H hi => by
    obtain ⟨⟨g1, g2⟩, -⟩ := (tab_spec (m := m)).2.2 C FC HC e.id hi
    obtain ⟨⟨k1, k2⟩, k3⟩ := (tab_spec (m := m)).2.2 T F H e.id hi
    have off : moved K q s (FC e.id) (F e.id) = none → ∃ T', (fastsEventT K q s C (e :: es) T).val = (fastsEventT K q s C es T').val ∧ Table.Is 0 (m : ℤ) T' (fun j => if j = (e.id : ℤ) then ((moved K q s (FC e.id) (F e.id)).map fun r => some r.val).getD (F e.id) else F j) ∧
        (fastsEventT K q s C (e :: es) T).cost ≤ ((moved K q s (FC e.id) (F e.id)).map Steps.cost).getD 0 + (3 * lg m + 7) + (fastsEventT K q s C es T').cost := fun h => by
      have e1 : (fastsEventT K q s C (e :: es) T).val = (fastsEventT K q s C es T).val ∧ (fastsEventT K q s C (e :: es) T).cost = 1 + ((C.get e.id).cost + ((T.get e.id).cost + (fastsEventT K q s C es T).cost)) := by
        simp only [fastsEventT, val_bind, cost_bind, cost_tick, g1, k1]
        cases h1 : FC e.id with
        | none => exact ⟨rfl, rfl⟩
        | some c => cases c with
          | ord o => exact ⟨rfl, rfl⟩
          | high c => cases h2 : F e.id with
            | none => exact ⟨rfl, rfl⟩
            | some E => rw [h1, h2] at h; simp [moved] at h
      refine ⟨T, e1.1, ?_, by rw [e1.2]; omega⟩
      rw [h]; simp only [Option.map_none, Option.getD_none, keep_at]; exact H
    cases h1 : FC e.id with
    | none => rw [← h1]; exact off (by rw [h1]; rfl)
    | some c => cases c with
      | ord o => rw [← h1]; exact off (by rw [h1]; rfl)
      | high c => cases h2 : F e.id with
        | none => rw [← h1, ← h2]; exact off (by rw [h1, h2]; rfl)
        | some E =>
          obtain ⟨p1, p2⟩ := k3 (fastEventT K q s c E).val
          refine ⟨(T.put e.id (fastEventT K q s c E).val).val, by simp only [fastsEventT, val_bind, g1, k1, h1, h2], p1, ?_⟩
          simp only [fastsEventT, cost_bind, cost_tick, g1, k1, h1, h2, moved, Option.map_some, Option.getD_some]; omega) es T F H hi hd
  exact ⟨F', a, fun e he c' E h1 h2 => by rw [b e he, h1, h2]; rfl, c, d⟩

/-! ### The list of the terms -/

theorem items_spec : ∀ (p : BelowHalf.Part) (L : List Item), (itemsT p L).val = p.entries ++ L ∧ (itemsT p L).cost ≤ 3 * p.entries.length + 3 * p.splits + 1
  | .leaf e, L => ⟨rfl, by simp [itemsT]⟩
  | .node c es A B, L => by
    obtain ⟨b1, b2⟩ := items_spec B L
    obtain ⟨a1, a2⟩ := items_spec A (B.entries ++ L)
    constructor
    · simp only [itemsT, val_bind, val_appendL, b1, a1, BelowHalf.Part.entries, List.append_assoc]
    · simp only [itemsT, cost_bind, cost_tick, cost_appendL, b1, BelowHalf.Part.entries, BelowHalf.Part.splits, List.length_append]
      omega

/-! ### The numbers of the terms -/

theorem lt_two_lg (n : ℕ) : n + 1 < 2 ^ lg n := by
  have : n + 2 < 2 ^ (Nat.log 2 (n + 2) + 1) := Nat.lt_pow_succ_log_self (by decide) _
  change n + 1 < 2 ^ (Nat.log 2 (n + 2) + 1)
  omega

variable {q : Site} {Z : ℕ → List Point} {act : ℕ → Act} {s₀ now : ℕ}

theorem fit_two (hq : q.Good) : q.e - q.d < 2 ^ lg q.n := by
  have a := lt_two_lg q.n
  have b := hq.labels
  have : (q.n : ℤ) + 1 < 2 ^ lg q.n := by exact_mod_cast a
  omega

/-- The numbers of splits and of terms. -/
theorem many_terms (hG : Given q Z act s₀ now) : (partOf q (Z s₀)).splits ≤ lg q.n * (Z s₀).length ∧ (partOf q (Z s₀)).entries.length ≤ (q.many + 1) * (lg q.n * (Z s₀).length) + 1 := by
  have P := partOf_spec hG
  have hb : BelowHalf.band (Z s₀) q.d q.e = Z s₀ := BelowHalf.Piece.band_self (hG.story.holds le_rfl hG.story.span)
  have a := P.splits_le (lg q.n) (fit_two hG.site)
  rw [hb] at a
  have S1 : 1 ≤ q.S := by have := hG.site.bins; omega
  have a := (Nat.le_mul_of_pos_left _ S1).trans a
  exact ⟨a, P.entries_le.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ a) _)⟩

/-- **The tables are not deep.** -/
theorem deep (hG : Given q Z act s₀ now) : lg (partOf q (Z s₀)).entries.length ≤ 8 * lg q.n := by
  have h := (many_terms hG).2
  have hn : (Z s₀).length ≤ q.n := (hG.story.pts s₀ le_rfl hG.story.span).2
  have hM : q.M ≤ q.n := by have := hG.site.bins; omega
  have two := lt_two_lg q.n
  set L := lg q.n with hL
  have L1 : 1 ≤ L := Nat.le_add_left _ _
  have L2 : L + 1 ≤ 2 ^ L := Nat.lt_two_pow_self
  set X := 2 ^ L with hX
  have X2 : 2 ≤ X := by omega
  have Q1 : q.many ≤ X ^ 4 + 1 := by
    have : q.M * (L + 1) ≤ X * X := Nat.mul_le_mul (by omega) L2
    calc q.many = (q.M * (L + 1)) ^ 2 + 1 := rfl
      _ ≤ (X * X) ^ 2 + 1 := Nat.add_le_add_right (Nat.pow_le_pow_left this 2) 1
      _ = _ := by ring
  have m1 : L * (Z s₀).length ≤ X * X := Nat.mul_le_mul (by omega) (by omega)
  have m2 : (q.many + 1) * (L * (Z s₀).length) ≤ (X ^ 4 + 2) * (X * X) := Nat.mul_le_mul (by omega) m1
  have m3 : (X ^ 4 + 2) * (X * X) + 3 ≤ X ^ 7 := by nlinarith [Nat.pow_le_pow_left X2 2, Nat.pow_le_pow_left X2 4, Nat.pow_le_pow_left X2 6, mul_pos (show 0 < X by omega) (show 0 < X by omega), Nat.mul_le_mul_right (X ^ 6) X2, Nat.mul_le_mul_right (X ^ 2) (Nat.pow_le_pow_left X2 4)]
  have m4 : (partOf q (Z s₀)).entries.length + 2 ≤ 2 ^ (L * 7) := by
    have e7 : 2 ^ (L * 7) = X ^ 7 := by rw [hX, pow_mul]
    rw [e7]; exact (Nat.add_le_add_right (h.trans (Nat.add_le_add_right m2 1)) 2).trans m3
  have : Nat.log 2 ((partOf q (Z s₀)).entries.length + 2) ≤ L * 7 := (Nat.log_mono_right m4).trans (Nat.log_pow (by decide) _).le
  change Nat.log 2 _ + 1 ≤ _
  omega

end RangeLIS.Curve.Few
