import RangeLIS.Curve.TLine

/-!
# T2, the vote of the layers: the lists of all layers walked together

**Paper:** `lem:adoptions`, `lem:edges`.

"Sort all breakpoints, take a majority on each common run and coalesce."
* `majorT_spec`: the value of more than half of a list.
* `Family fs L`: the lists `L` describe the functions `fs` from the place `a` to the end; `headsT_spec`, `cutT_spec`: one common run.
* **`voteT_spec`**: if at every place more than half of the functions have the value `D`, then the result describes `D`.
-/

set_option autoImplicit false

namespace RangeLIS.Curve

open Steps
open RangeLIS.BelowHalf.Store (Splits)

theorem majorT_spec (x : ℤ) : ∀ (L : List ℤ) (c : ℤ) (k : ℕ), (if c = x then L.length < 2 * L.count x + k else L.length + k < 2 * L.count x) → (majorT L c k).val = x ∧ (majorT L c k).cost = L.length + 1
  | [], c, k, h => by
    simp only [List.length_nil, List.count_nil] at h
    split_ifs at h with c
    · exact ⟨c, rfl⟩
    · omega
  | y :: L, c, k, h => by
    rw [List.length_cons, List.count_cons] at h
    have next : ∀ c' k', (if c' = x then L.length < 2 * L.count x + k' else L.length + k' < 2 * L.count x) → (majorT L c' k').val = x ∧ (majorT L c' k').cost + 1 = (y :: L).length + 1 := fun c' k' h' => by
      obtain ⟨a, b⟩ := majorT_spec x L c' k' h'; exact ⟨a, by rw [b, List.length_cons]⟩
    simp only [majorT, val_bind, cost_bind, cost_tick]
    rw [Nat.add_comm 1]
    by_cases k0 : k = 0
    · rw [if_pos k0]
      refine next _ _ ?_
      by_cases e : y = x <;> by_cases e' : c = x <;> simp only [e, e', beq_self_eq_true, beq_iff_eq, if_true, if_false] at h ⊢ <;> omega
    · rw [if_neg k0]
      by_cases e0 : y = c
      · rw [if_pos e0]
        refine next _ _ ?_
        subst e0
        by_cases e : y = x <;> simp only [e, beq_self_eq_true, beq_iff_eq, if_true, if_false] at h ⊢ <;> omega
      · rw [if_neg e0]
        refine next _ _ ?_
        by_cases e' : c = x
        · have e : y ≠ x := fun e => e0 (e.trans e'.symm)
          simp only [e, e', beq_iff_eq, if_true, if_false] at h ⊢; omega
        · by_cases e : y = x <;> simp only [e, e', beq_self_eq_true, beq_iff_eq, if_true, if_false] at h ⊢ <;> omega

/-! ### One common run -/

/-- The lists `L` describe the functions `fs` on `a … h`. -/
abbrev Drawn (h a : ℤ) (fs : List (ℤ → ℤ)) (L : List (List Piece)) : Prop := List.Forall₂ (fun f P => Splits f h a P) fs L

/-- The number of all pieces. -/
def pieces (L : List (List Piece)) : ℕ := (L.map List.length).sum

theorem headsT_spec {h a : ℤ} (ha : a ≤ h) : ∀ {fs : List (ℤ → ℤ)} {L : List (List Piece)} (e : ℤ), Drawn h a fs L → a ≤ e → e ≤ h → let r := headsT e L
    (a ≤ r.val.1 ∧ r.val.1 ≤ e) ∧ r.val.2 = fs.map (fun f => f a) ∧ (∀ P ∈ L, ∃ p P', P = p :: P' ∧ r.val.1 ≤ p.2.1) ∧ (r.val.1 = e ∨ ∃ P ∈ L, ∃ p P', P = p :: P' ∧ p.2.1 ≤ r.val.1) ∧ r.cost = L.length + 1
  | [], [], e, .nil, h1, h2 => ⟨⟨h1, le_rfl⟩, rfl, by simp, Or.inl rfl, rfl⟩
  | f :: fs, [] :: L, e, .cons a1 a2, h1, h2 => by simp only [Splits] at a1; omega
  | f :: fs, (p :: P) :: L, e, .cons a1 a2, h1, h2 => by
    have p1 := a1.1
    obtain ⟨b1, b2, b3, b4, b5⟩ := headsT_spec ha (min e p.2.1) a2 (by omega) (by omega)
    simp only [headsT, val_bind, val_pure, cost_bind, cost_tick, cost_pure, b2, b5, List.map_cons, List.length_cons]
    refine ⟨⟨b1.1, by omega⟩, by rw [a1.2.1 a le_rfl p1.2.1], List.forall_mem_cons.2 ⟨⟨p, P, rfl, by omega⟩, b3⟩, ?_, by omega⟩
    rcases b4 with c | ⟨P', c1, c2⟩
    · rcases le_total e p.2.1 with d | d
      · left; rw [c, min_eq_left d]
      · right; exact ⟨p :: P, List.mem_cons_self, p, P, rfl, by rw [c, min_eq_right d]⟩
    · right; exact ⟨P', List.mem_cons_of_mem _ c1, c2⟩

theorem cutT_spec {h a e : ℤ} (h1 : a ≤ e) : ∀ {fs : List (ℤ → ℤ)} {L : List (List Piece)}, Drawn h a fs L → (∀ P ∈ L, ∃ p P', P = p :: P' ∧ e ≤ p.2.1) →
    Drawn h (e + 1) fs (L.map (restT e)) ∧ pieces (L.map (restT e)) ≤ pieces L ∧ ((∃ P ∈ L, ∃ p P', P = p :: P' ∧ p.2.1 ≤ e) → pieces (L.map (restT e)) < pieces L)
  | [], [], .nil, _ => ⟨.nil, le_rfl, by rintro ⟨P, hP, _⟩; cases hP⟩
  | f :: fs, P :: L, .cons a1 a2, h2 => by
    obtain ⟨p, P', rfl, q⟩ := h2 P List.mem_cons_self
    obtain ⟨b1, b2⟩ := rest_splits a1 h1 q
    obtain ⟨c1, c2, c3⟩ := cutT_spec h1 a2 fun Q hQ => h2 Q (List.mem_cons_of_mem _ hQ)
    simp only [pieces, List.map_cons, List.sum_cons, List.length_cons] at c2 c3 ⊢
    refine ⟨.cons b1 c1, by omega, ?_⟩
    rintro ⟨Q, hQ, r, R, hr, hq⟩
    rcases List.mem_cons.1 hQ with rfl | hQ
    · obtain ⟨rfl, rfl⟩ := List.cons.inj hr
      rw [if_pos hq] at b2; omega
    · have := c3 ⟨Q, hQ, r, R, hr, hq⟩; omega

/-- **The majority at every place.** -/
theorem voteT_spec {c₀ c₁ : ℤ} {D : ℤ → ℤ} {fs : List (ℤ → ℤ)} (h0 : 0 < fs.length) (hD : ∀ j, c₀ ≤ j → j ≤ c₁ → fs.length < 2 * (fs.map fun f => f j).count (D j)) : ∀ (n : ℕ) {a : ℤ} {L : List (List Piece)},
    Drawn c₁ a fs L → c₀ ≤ a → a ≤ c₁ + 1 → pieces L < n → let r := voteT c₁ n a L
      Splits D c₁ a r.val ∧ r.val.length ≤ pieces L ∧ r.cost ≤ (3 * L.length + 4) * (pieces L + 1)
  | 0, _, _, _, _, _, h => by omega
  | n + 1, a, L, hL, h1, h2, hn => by
    have len := hL.length_eq
    simp only [voteT]
    by_cases ha : c₁ < a
    · simp only [if_pos ha, val_bind, val_pure, cost_bind, cost_tick, cost_pure]
      exact ⟨ha, Nat.zero_le _, by nlinarith [Nat.zero_le (L.length * pieces L), Nat.zero_le (pieces L)]⟩
    · have ha' : a ≤ c₁ := by omega
      obtain ⟨a1, a2, a3, a4, a5⟩ := headsT_spec ha' c₁ hL ha' le_rfl
      simp only [if_neg ha, val_bind, val_pure, cost_bind, cost_tick, cost_pure, cutT, val_mapL, cost_mapL]
      generalize headsT c₁ L = h at a1 a2 a3 a4 a5 ⊢
      obtain ⟨m1, m2⟩ := majorT_spec (D a) h.val.2 0 0 (by
        have := hD a h1 ha'
        rw [a2, List.length_map]; split_ifs <;> omega)
      obtain ⟨b1, b2, b3⟩ := cutT_spec a1.1 hL a3
      have fall : pieces (L.map (restT h.val.1)) < pieces L := b3 (by
        rcases a4 with c | c
        · -- the run ends at the last place, so every list ends
          match fs, L, hL, h0 with
          | f :: fs, P :: L, .cons d1 _, _ =>
            obtain ⟨p, P', rfl, -⟩ := a3 P List.mem_cons_self
            exact ⟨p :: P', List.mem_cons_self, p, P', rfl, by rw [c]; exact d1.1.2.2⟩
        · exact c)
      obtain ⟨c1, c2, c3⟩ := voteT_spec h0 hD n b1 (by omega) (by omega) (by omega)
      rw [m1, m2]
      -- on the run all functions are constant, so the majority is
      have flat : ∀ i, a ≤ i → i ≤ h.val.1 → D i = D a := fun i i1 i2 => by
        have e : (fs.map fun f => f i) = fs.map fun f => f a := by
          refine List.map_congr_left fun f hf => ?_
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hf
          have s := List.forall₂_iff_get.1 hL |>.2 k hk (by omega)
          simp only [List.get_eq_getElem] at s
          obtain ⟨p, P', e, q⟩ := a3 L[k] (List.getElem_mem _)
          rw [e] at s
          rw [s.2.1 i i1 (by omega), s.2.1 a le_rfl (by omega)]
        have x1 := hD i (by omega) (by omega)
        have x2 := hD a h1 ha'
        rw [e] at x1
        have y1 := majorT_spec (D i) (fs.map fun f => f a) 0 0 (by rw [List.length_map]; split_ifs <;> omega)
        have y2 := majorT_spec (D a) (fs.map fun f => f a) 0 0 (by rw [List.length_map]; split_ifs <;> omega)
        exact y1.1.symm.trans y2.1
      refine ⟨⟨⟨rfl, a1.1, a1.2⟩, flat, c1⟩, by simp only [List.length_cons]; omega, ?_⟩
      rw [List.length_map] at c3
      rw [a2, List.length_map, len, a5]
      have : (3 * L.length + 4) * (pieces (L.map (restT h.val.1)) + 1 + 1) ≤ (3 * L.length + 4) * (pieces L + 1) := Nat.mul_le_mul_left _ (by omega)
      have e : (3 * L.length + 4) * (pieces (L.map (restT h.val.1)) + 1 + 1) = (3 * L.length + 4) * (pieces (L.map (restT h.val.1)) + 1) + (3 * L.length + 4) := by ring
      omega

end RangeLIS.Curve
