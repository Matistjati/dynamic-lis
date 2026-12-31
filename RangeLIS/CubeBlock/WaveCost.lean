module

public import RangeLIS.CubeBlock.WaveLook

/-!
# The steps of the two searches

**Proved here:** `passS_cost`, `editS_cost`. With `L = lg n` and probes of cost `κ`: a search asks at most `L` questions, a question is one look-up
and at most three probes, a look-up is two searches in arrays. So a source costs `O(L² (κ + 1))`. The list of moves has at most `n³` entries, because
they are distinct triples of edges (`moves_few`); sorting it costs `O(L)` for each entry.
-/

@[expose] public section

set_option autoImplicit false

namespace DynLIS.CubeBlock

open WaveLIS DirectLIS CubeOuter

namespace K7

open RangeLIS Steps

variable {X Y : ℤ} {n κ ℓ : ℕ} {p : Point} {q : ℤ → Steps ℤ} {look : ℤ → Steps Guide}

theorem lg_pos (n : ℕ) : 1 ≤ lg n := Nat.le_add_left 1 _

theorem le_pow_lg (n : ℕ) : n ≤ 2 ^ lg n := by
  have : n + 2 < 2 ^ lg n := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n + 2)
  omega

theorem firstS_cost {test : ℤ → Steps Bool} {lo : ℤ} {len c : ℕ} (hn : len ≤ n + 2)
    (hc : ∀ t, lo ≤ t → t < lo + len → (test t).cost ≤ c) : (firstS test lo len).cost ≤ lg n * (c + 1) + 2 := by
  have h := (TreeAlg.searchS_spec (fun k => test (lo + k)) 0 len c (n + 2) (fun i _ hi => hc _ (by omega) (by omega)) (by omega)).2
  change _ ≤ lg n * (c + 1) + 1 at h
  simp only [firstS, cost_bind, cost_tick, cost_pure]
  omega

theorem testS_cost {pr : ℤ → ℤ → ℤ → Steps (Option ℤ)} {t : ℤ} (side : Bool) (hq : ∀ i, (q i).cost ≤ κ) (hl : (look t).cost ≤ ℓ)
    (hg : t ≤ (look t).val.1) (ht : -X ≤ t) (hpr : ∀ t a b, IsV X Y t → (pr t a b).cost ≤ κ) :
    (testS X Y pr p q look side t).cost ≤ ℓ + 3 * κ + 1 := by
  unfold testS
  simp only [cost_bind, cost_tick, cost_ite, cost_pure]
  by_cases c : Y < (look t).val.1
  · simp only [c, ite_true]
    omega
  · have v : IsV X Y (look t).val.1 := ⟨ht.trans hg, not_lt.mp c⟩
    have a1 := hq (look t).val.1
    have a2 := hpr _ (-X) Y v
    have a3 := hpr _ (-X) ((look t).val.2.1 - 1) v
    have a4 := hpr _ ((look t).val.2.2 + 1) Y v
    simp only [c, ite_false]
    cases side <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> split_ifs <;> omega

theorem locateS_cost {pr : ℤ → ℤ → ℤ → Steps (Option ℤ)} (hn : X + Y ≤ n) (hq : ∀ i, (q i).cost ≤ κ) (hl : ∀ t, (look t).cost ≤ ℓ)
    (hg : ∀ t, t ≤ Y → t ≤ (look t).val.1) (hpr : ∀ t a b, IsV X Y t → (pr t a b).cost ≤ κ) :
    (locateS X Y pr p q look).cost ≤ 2 * (lg n * (ℓ + 3 * κ + 2)) + ℓ + 5 := by
  have one : ∀ side, (firstS (testS X Y pr p q look side) (-X) (X + Y + 1).toNat).cost ≤ lg n * (ℓ + 3 * κ + 2) + 2 := fun side =>
    firstS_cost (c := ℓ + 3 * κ + 1) (by omega) fun t h1 h2 => testS_cost side hq (hl t) (hg t (by omega)) h1 hpr
  have a := one true
  have b := one false
  have c := hl (firstS (testS X Y pr p q look true) (-X) (X + Y + 1).toNat).val
  unfold locateS
  simp only [cost_bind, cost_tick, cost_ite, cost_pure]
  split_ifs <;> omega

theorem passS_cost {pr : ℤ → ℤ → ℤ → Steps (Option ℤ)} (hn : X + Y ≤ n) (hq : ∀ i, (q i).cost ≤ κ)
    (hpr : ∀ t a b, IsV X Y t → (pr t a b).cost ≤ κ) (a b : ℤ) : (passS n X Y pr p q a b).cost ≤ 100 * lg n ^ 2 * (κ + 1) := by
  have h : (passS n X Y pr p q a b).cost ≤ 2 * (lg n * (1 + 3 * κ + 2)) + 1 + 5 := locateS_cost hn hq (fun _ => le_rfl) (fun _ _ => le_rfl) hpr
  have L := lg_pos n
  generalize lg n = l at h L
  nlinarith [Nat.mul_le_mul L L, Nat.mul_le_mul (Nat.mul_le_mul L L) (le_refl κ), Nat.mul_le_mul L (le_refl κ), Nat.mul_le_mul_left l L,
    Nat.mul_le_mul_left (l * κ) L]

/-! ### The arrays -/

theorem runsS_size (l : List (ℤ × ℤ × ℤ)) : (runsS l).val.size = l.length := by
  simp only [runsS, val_bind, val_toArrayL, val_ofPair, List.size_toArray, msort_length]

theorem runsS_cost {l : List (ℤ × ℤ × ℤ)} {L : ℕ} (h : l.length ≤ 2 ^ L) : (runsS l).cost ≤ 4 * l.length * L + 2 * l.length + 4 := by
  have a := msort_cost (fun a b : ℤ × ℤ × ℤ => decide (a.1 ≤ b.1)) l.length L l h
  simp only [runsS, cost_bind, cost_tick, cost_lenL, val_lenL, cost_ofPair, val_ofPair, cost_toArrayL, msort_length]
  omega

theorem bothS_size (mv : List (ℤ × ℤ × ℤ)) : (bothS mv).val.1.size ≤ mv.length ∧ (bothS mv).val.2.size ≤ mv.length := by
  simp only [bothS, val_bind, val_pure, runsS_size, val_mapL, val_filterL, List.length_map]
  exact ⟨List.length_filter_le _ _, List.length_filter_le _ _⟩

theorem bothS_cost {mv : List (ℤ × ℤ × ℤ)} {L : ℕ} (h : mv.length ≤ 2 ^ L) : (bothS mv).cost ≤ 8 * mv.length * L + 8 * mv.length + 13 := by
  have a := List.length_filter_le (fun m : ℤ × ℤ × ℤ => decide (m.2.2 < m.2.1)) mv
  have b := List.length_filter_le (fun m : ℤ × ℤ × ℤ => decide (m.2.1 < m.2.2)) mv
  have ca := runsS_cost (l := (mv.filter fun m => decide (m.2.2 < m.2.1)).map fun m => (m.2.1, m.2.2, m.1)) (L := L) (by simpa using a.trans h)
  have cb := runsS_cost (l := (mv.filter fun m => decide (m.2.1 < m.2.2)).map fun m => (m.2.2, m.2.1, m.1)) (L := L) (by simpa using b.trans h)
  simp only [bothS, cost_bind, cost_tick, cost_filterL, val_filterL, cost_mapL, val_mapL, cost_pure]
  rw [List.length_map] at ca cb
  have a' := Nat.mul_le_mul_right L a
  have b' := Nat.mul_le_mul_right L b
  nlinarith

theorem seekS_cost {A : Runs} {L : ℕ} (h : A.size < 2 ^ L) (t : ℤ) : (seekS A t).cost ≤ 2 * L + 2 := by
  have a := (TreeAlg.Store.searchS_aux (fun k => do
    tick
    return decide (t ≤ (A.getD k (0, 0, 0)).1)) 1 L 0 A.size (fun _ _ _ => le_rfl) (by omega)).2
  simp only [seekS, cost_bind, cost_tick]
  omega

theorem lookS_cost {A B : Runs} {L : ℕ} (hA : A.size < 2 ^ L) (hB : B.size < 2 ^ L) (t : ℤ) : (lookS Y A B t).cost ≤ 4 * L + 5 := by
  have a := seekS_cost hA t
  have b := seekS_cost hB (max t ((A.getD (seekS A t).val (0, 0, 0)).2.1 + 1))
  simp only [lookS, cost_bind, cost_tick, cost_ite, cost_pure]
  by_cases h : (seekS A t).val < A.size
  · simp only [h, ite_true]
    omega
  · simp only [h, ite_false]
    omega

theorem lookS_ge {A B : Runs} {t : ℤ} (ht : t ≤ Y) : t ≤ (lookS Y A B t).val.1 := by
  simp only [lookS, val_bind, val_ite, val_pure]
  by_cases h : (seekS A t).val < A.size
  · simp only [h, ite_true]
    exact le_max_left _ _
  · simp only [h, ite_false]
    omega

theorem eachS_cost {pr : ℕ → ℤ → ℤ → ℤ → Steps (Option ℤ)} {c : ℕ} : ∀ (src : List Point) (k : ℕ),
    (∀ i p, i < src.length → (locateS X Y (pr (k + i)) p q look).cost ≤ c) → (eachS X Y pr q look k src).cost ≤ (c + 1) * src.length + 1 := by
  intro src
  induction src with
  | nil => intro k _; simp [eachS]
  | cons p src ih =>
    intro k h
    have a := h 0 p (by simp)
    have b := ih (k + 1) fun i p hi => by
      have := h (i + 1) p (by simpa using hi)
      rwa [show k + (i + 1) = k + 1 + i by ring] at this
    simp only [eachS, cost_bind, cost_tick, cost_pure, List.length_cons, Nat.mul_succ]
    rw [Nat.add_zero] at a
    omega

/-- Distinct triples of edges. -/
theorem moves_few {P Q : ℤ → ℤ} {Z Z' : Grid} {mv : List (ℤ × ℤ × ℤ)} (h : IsMoves X Y P Q Z Z' mv) (hn : X + Y ≤ n) :
    mv.length ≤ 2 ^ (3 * lg n) := by
  have sub : mv.toFinset ⊆ Finset.Ico (-X) Y ×ˢ Finset.Ico (-X) Y ×ˢ Finset.Ico (-X) Y := by
    rintro ⟨e, c, c'⟩ m
    obtain ⟨h1, h2, h3, _⟩ := (h.2 e c c').mp (List.mem_toFinset.mp m)
    simp only [Finset.mem_product, Finset.mem_Ico]
    exact ⟨h1, h2, h3⟩
  have c := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup h.1, Finset.card_product, Finset.card_product, Int.card_Ico] at c
  have b : (Y - -X).toNat ≤ 2 ^ lg n := le_trans (by omega) (le_pow_lg n)
  calc mv.length ≤ _ := c
    _ ≤ 2 ^ lg n * (2 ^ lg n * 2 ^ lg n) := Nat.mul_le_mul b (Nat.mul_le_mul b b)
    _ = 2 ^ (3 * lg n) := by rw [← pow_add, ← pow_add]; congr 1; ring

theorem editS_cost {pr : ℕ → ℤ → ℤ → ℤ → Steps (Option ℤ)} {P Q : ℤ → ℤ} {Z Z' : Grid} {mv : List (ℤ × ℤ × ℤ)} {src : List Point}
    (hm : IsMoves X Y P Q Z Z' mv) (hn : X + Y ≤ n) (hq : ∀ i, (q i).cost ≤ κ)
    (hpr : ∀ i t a b, i < src.length → IsV X Y t → (pr i t a b).cost ≤ κ) :
    (editS n X Y pr src q mv).cost ≤ 100 * lg n ^ 2 * (κ + 1) * (mv.length + src.length + 1) := by
  have few := moves_few hm hn
  have lt : mv.length < 2 ^ (3 * lg n + 1) := by rw [pow_succ]; have := Nat.two_pow_pos (3 * lg n); omega
  obtain ⟨sA, sB⟩ := bothS_size mv
  have a := bothS_cost few
  have b := eachS_cost (X := X) (Y := Y) (pr := pr) (q := q) (look := lookS Y (bothS mv).val.1 (bothS mv).val.2)
    (c := 2 * (lg n * (4 * (3 * lg n + 1) + 5 + 3 * κ + 2)) + (4 * (3 * lg n + 1) + 5) + 5) src 0 fun i p hi =>
      locateS_cost hn hq (lookS_cost (sA.trans_lt lt) (sB.trans_lt lt)) (fun _ => lookS_ge) fun t a b ht => hpr _ t a b (by omega) ht
  have L := lg_pos n
  simp only [editS, cost_bind, cost_tick]
  generalize lg n = l at a b L ⊢
  generalize mv.length = m at a ⊢
  generalize src.length = k at b ⊢
  have U1 : l ≤ l ^ 2 := by nlinarith
  have U2 : l * κ ≤ l ^ 2 * κ := Nat.mul_le_mul_right κ U1
  have c1 : 2 * (l * (4 * (3 * l + 1) + 5 + 3 * κ + 2)) + (4 * (3 * l + 1) + 5) + 5 + 1 ≤ 99 * (l ^ 2 * (κ + 1)) := by nlinarith
  have c2 : 8 * m * (3 * l) + 8 * m + 13 + 2 ≤ 99 * (l ^ 2 * (κ + 1)) * (m + 1) := by
    have : l * m ≤ l ^ 2 * m := Nat.mul_le_mul_right m U1
    have : m ≤ l * m := Nat.le_mul_of_pos_left m L
    have : 0 ≤ l ^ 2 * κ * m := Nat.zero_le _
    have : 0 ≤ l ^ 2 * κ := Nat.zero_le _
    nlinarith
  have c3 := Nat.mul_le_mul_right k c1
  have e : 100 * l ^ 2 * (κ + 1) * (m + k + 1) = 99 * (l ^ 2 * (κ + 1)) * (m + 1) + 99 * (l ^ 2 * (κ + 1)) * k +
      l ^ 2 * (κ + 1) * (m + k + 1) := by ring
  rw [e]
  omega

end K7

end DynLIS.CubeBlock
