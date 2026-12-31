import RangeLIS.PaperText.SweepRange

/-!
# The cost of the start, and the words that the tree takes
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Sweep
open Steps Gap
open RangeLIS.PivotAlg (lg)
open RangeLIS.PaperText.XGap (code cell)

variable {p : Par} {C τ : ℕ → ℕ} {n : ℕ} {xs : List (Option ℤ)} {G : SwSt}

theorem mk_cost : ∀ i : ℕ, (mk p i).cost ≤ (i + 1) * (p.K + 2)
  | 0 => by show 1 ≤ _; omega
  | i + 1 => by
    have := mk_cost i
    simp only [mk, cost_bind, cost_tick, cost_replicateL, cost_pure]; rw [Nat.succ_mul]; omega

theorem puts_cost (z : Sizes p C τ) (hK : p.K = p.k + 2) (hk : 1 ≤ p.k) {i : ℕ} (hi : i ≤ p.h) : ∀ (zs : List ℤ) {f : ℕ} {x : T i}, Inv p C τ i (some (0, f, false)) x → cnt i x = f → f + zs.length ≤ p.F i →
    (puts p zs x).cost ≤ zs.length * (1 + (i + 1) * (3 * p.Y ^ 2)) + 1
  | [], f, x, _, _, _ => by simp [puts]
  | v :: zs, f, x, h, hc, hf => by
    rw [List.length_cons] at hf ⊢
    have := z.le i hi
    obtain ⟨a1, a2, -, -⟩ := put_spec z hK hk false v hi (h.mono (Nat.zero_le 1)) (by omega) (by omega) 0
    have b := puts_cost z hK hk hi zs a1 (a2.trans (congrArg (· + 1) hc)) (by omega)
    have c := (put_cost false v hi (h.fits z hi (by omega)) 0).1
    simp only [puts, cost_bind, cost_tick]; rw [Nat.succ_mul]; omega

theorem foldB_cost {β : Type} (f : β → List (Option ℤ) → Steps (List (Option ℤ))) (Pr : β → Prop) {c : ℕ} (h : ∀ y acc, Pr y → (f y acc).cost ≤ c) : ∀ (l : List β) (acc : List (Option ℤ)), (∀ y ∈ l, Pr y) → (foldB f l acc).cost ≤ l.length * (1 + c) + 1
  | [], _, _ => by simp [foldB]
  | y :: l, acc, hl => by
    have a := foldB_cost f Pr h l acc fun y hy => hl y (List.mem_cons_of_mem _ hy)
    have b := h y (foldB f l acc).val (hl y List.mem_cons_self)
    simp only [foldB, cost_bind, cost_tick, List.length_cons]; rw [Nat.succ_mul]; omega

theorem cellsS_cost (hK : 4 ≤ p.K) : ∀ {i : ℕ} {x : T i}, Fits p i x → ∀ acc, (cellsS p i x acc).cost + 2 ≤ p.K ^ i * (4 * p.P + 8) := by
  intro i
  induction i with
  | zero =>
    have : ∀ (l : List ℤ) acc, l.length ≤ p.P → (cellsS p 0 l acc).cost + 2 ≤ 4 * p.P + 8 := fun l acc h => by
      simp only [cellsS, cost_bind, cost_lenL, val_lenL, cost_replicateL, val_replicateL, cost_mapL, val_mapL, cost_appendL, List.length_replicate, List.length_map]; omega
    intro x h acc
    simpa using this x acc h
  | succ i ih =>
    intro x h acc
    have l1 : (Nd.sl x).length = p.K := h.1
    have p1 : 1 ≤ p.K ^ i := Nat.one_le_pow _ _ (by omega)
    have a := foldB_cost (cellsS p i) (Fits p i) (c := p.K ^ i * (4 * p.P + 8) - 2) (fun y acc hy => by have := ih hy acc; omega) (Nd.sl x) acc h.2
    rw [l1] at a
    have p2 : 8 ≤ p.K ^ i * (4 * p.P + 8) := (show 8 ≤ 4 * p.P + 8 by omega).trans (Nat.le_mul_of_pos_left _ p1)
    show 1 + (foldB (cellsS p i) (Nd.sl x) acc).cost + 2 ≤ _
    rw [pow_succ, show p.K ^ i * p.K * (4 * p.P + 8) = p.K * (p.K ^ i * (4 * p.P + 8)) by ring]
    generalize p.K ^ i * (4 * p.P + 8) = X at *
    obtain ⟨u, rfl⟩ : ∃ u, X = u + 2 := ⟨X - 2, by omega⟩
    have e1 : p.K * (1 + (u + 2 - 2)) = p.K * u + p.K := by rw [Nat.add_sub_cancel]; ring
    have e2 : p.K * (u + 2) = p.K * u + 2 * p.K := by ring
    omega

/-- The words of a tree: seven numbers and a flag for an inner node, one word for each slot, two for each record and one for each page. -/
def words : (i : ℕ) → T i → ℕ
  | 0, l => 2 * List.length l + 1
  | i + 1, x => 8 + ((Nd.sl x).map fun y => 1 + words i y).sum

theorem words_le (hK : 10 ≤ p.K) : ∀ {i : ℕ} {x : T i}, Fits p i x → words i x + 2 ≤ p.K ^ i * (2 * p.P + 3) := by
  intro i
  induction i with
  | zero =>
    intro x h
    have h : List.length (α := ℤ) x ≤ p.P := h
    show 2 * List.length (α := ℤ) x + 1 + 2 ≤ _
    rw [pow_zero, Nat.one_mul]; omega
  | succ i ih =>
    intro x h
    have l1 : (Nd.sl x).length = p.K := h.1
    have p2 : 2 ≤ p.K ^ i * (2 * p.P + 3) := (show 2 ≤ 2 * p.P + 3 by omega).trans (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (by omega)))
    have a := List.sum_le_card_nsmul ((Nd.sl x).map fun y => 1 + words i y) (p.K ^ i * (2 * p.P + 3) - 1) fun w hw => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hw
      have := ih (h.2 y hy); omega
    rw [List.length_map, l1, smul_eq_mul] at a
    show 8 + _ + 2 ≤ _
    rw [pow_succ, show p.K ^ i * p.K * (2 * p.P + 3) = p.K * (p.K ^ i * (2 * p.P + 3)) by ring]
    generalize p.K ^ i * (2 * p.P + 3) = X at *
    obtain ⟨u, rfl⟩ : ∃ u, X = u + 1 := ⟨X - 1, by omega⟩
    rw [Nat.add_sub_cancel] at a
    have e2 : p.K * (u + 1) = p.K * u + p.K := by ring
    omega

/-- **The array has `O(n lg² n)` positions.** -/
theorem sizeW_le (n : ℕ) : sizeW n ≤ 768 * lg n ^ 2 * (n + 1) := by
  obtain ⟨l, N, -⟩ := parS_spec n
  have h := N.size
  have hk := Nat.pow_le_pow_left N.sml.k 2
  calc _ ≤ 12 * (parS n).val.k ^ 2 * (n + 1) := h
    _ ≤ 12 * (8 * lg n) ^ 2 * (n + 1) := by gcongr
    _ = _ := by ring

theorem le_sizeW (n : ℕ) : n + 1 ≤ sizeW n := by
  obtain ⟨l, N, -⟩ := parS_spec n
  have h1 := N.big
  have h2 := N.P
  have h3 : (parS n).val.k ^ (parS n).val.h ≤ (parS n).val.K ^ (parS n).val.h := Nat.pow_le_pow_left (Nat.le_add_right _ _) _
  unfold sizeW Par.sz
  calc n + 1 ≤ (parS n).val.h * (parS n).val.k ^ (parS n).val.h := h1
    _ ≤ (parS n).val.P * (parS n).val.K ^ (parS n).val.h := Nat.mul_le_mul (by omega) h3
    _ = _ := Nat.mul_comm _ _

theorem startW_cost (hx : xs.length ≤ n) : (startW n xs).cost ≤ 2300 * lg n ^ 3 * (n + 1) := by
  obtain ⟨l, N, c0⟩ := parS_spec n
  have s := N.sml
  have hl : l ≤ lg n := N.small _ (Nat.lt_pow_succ_log_self (by norm_num) (n + 2))
  set p := (parS n).val with hp
  have hk : 1 ≤ p.k := by have := N.k; omega
  have y1 := (Y_facts p).1
  have y2 := s.Y2
  have l2 := s.l2
  have e1 : (p.h + 1) * (p.K + 3) = (p.h + 1) * (p.K + 2) + (p.h + 1) := by ring
  obtain ⟨m1, m2⟩ := mk_spec (p := p) (C := capC p) (τ := capT p) (show 3 ≤ p.K by unfold Par.K; omega) p.h
  have F0 := m1.fits N.sizes le_rfl (by rw [m2]; omega)
  obtain ⟨f1, f2, -, -⟩ := fresh_spec N.sizes (show 3 ≤ p.K by unfold Par.K; omega) false le_rfl m1 m2
  have a1 := mk_cost (p := p) p.h
  have a2 := (fresh_cost false F0).2
  have a3 := puts_cost N.sizes rfl hk le_rfl (code none :: xs.map code).reverse f1 f2 (by have := N.top.1; simp; omega)
  have len : (code none :: xs.map code).reverse.length = xs.length + 1 := by simp
  rw [len] at a3
  have ec : (startW n xs).cost = 1 + ((parS n).cost + (xs.length + 1 + (xs.length + 1 + ((mk p p.h).cost + ((fresh p false p.h (mk p p.h).val).cost + ((xs.length + 1 + 1) + (puts p (code none :: xs.map code).reverse (fresh p false p.h (mk p p.h).val).val).cost)) + 0)))) := by
    simp only [startW, build, cost_bind, val_bind, cost_tick, cost_mapL, val_mapL, cost_lenL, cost_pure, revT_cost, revT_val, List.append_nil, List.length_cons, List.length_map]
    rfl
  rw [ec]
  have d := s.down
  have q1 := s.up (show 1 ≤ 3 by norm_num)
  have q2 := s.up (show 2 ≤ 3 by norm_num)
  have q3 : 1 ≤ lg n ^ 3 := Nat.one_le_pow _ _ (by omega)
  rw [pow_one] at q1
  have b3 : (xs.length + 1) * (1 + (p.h + 1) * (3 * p.Y ^ 2)) ≤ (n + 1) * (1351 * lg n ^ 3) := Nat.mul_le_mul (by omega) (by omega)
  have b4 : n + 1 ≤ lg n ^ 3 * (n + 1) := Nat.le_mul_of_pos_left _ q3
  have b5 : lg n ^ 3 ≤ lg n ^ 3 * (n + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
  have b6 : (n + 1) * (1351 * lg n ^ 3) = 1351 * (lg n ^ 3 * (n + 1)) := by ring
  rw [Nat.mul_assoc]
  omega

theorem arrW_cost (h : SHolds n xs G) : (arrW G).cost ≤ 10 * sizeW n := by
  obtain ⟨l, N⟩ := h.nice
  have hK : 10 ≤ G.p.K := by unfold Par.K; have := N.k; omega
  have a := cellsS_cost (by omega) h.fits []
  have b := h.length_cells
  have hP : 2 ≤ G.p.P := by rw [N.P]; omega
  have hs : sizeW n = G.p.K ^ G.p.h * G.p.P := by rw [h.par]; rfl
  have e : G.p.K ^ G.p.h * (4 * G.p.P + 8) ≤ 8 * sizeW n := by
    rw [hs]
    calc _ ≤ G.p.K ^ G.p.h * (8 * G.p.P) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have hc : ((cellsS G.p G.p.h G.t []).val).length = sizeW n := by rw [cellsS_val, List.append_nil, ← b, cellsOf, List.length_map]
  simp only [arrW, cost_bind, cost_tick, cost_mapL, hc]; omega

theorem SHolds.words_le (h : SHolds n xs G) : words G.p.h G.t ≤ 4 * sizeW n := by
  obtain ⟨l, N⟩ := h.nice
  have a := Sweep.words_le (show 10 ≤ G.p.K by unfold Par.K; have := N.k; omega) h.fits
  have hP : 2 ≤ G.p.P := by rw [N.P]; omega
  have hs : sizeW n = G.p.K ^ G.p.h * G.p.P := by rw [h.par]; rfl
  have e : G.p.K ^ G.p.h * (2 * G.p.P + 3) ≤ 4 * sizeW n := by
    rw [hs]
    calc _ ≤ G.p.K ^ G.p.h * (4 * G.p.P) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  omega

end RangeLIS.PaperText.Sweep
