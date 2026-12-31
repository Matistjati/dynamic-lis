import RangeLIS.Curve.AGrowBase

/-!
# Lists for the whole curve, part 2: building again

**Paper:** `cor:lists`, `cor:growth`.

"A build takes `O(ξ^(1+ε))` time, and so does the first term in the bound for the updates that follow it. … so it is within the bound for these updates. For the first build it is the term `n^(1+ε)`, which is paid once."

`Grows` of paper 2 with coarse bounds for the updates gives the answers, the queries and the memory.  **`grow_sum`**: the sharp sum: the insertions and deletions since the last build pay for the next build **and** for the first term `X` of the next structure; only the `X` of the first structure is left.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.XGap
open Steps Gap
open RangeLIS.BelowHalf.Odds (tapes mem_tapes)

/-- All updates. -/
abbrev every : Edit → Bool := fun _ => true

/-- The structure for at most `N` places, from `Fixed`. -/
theorem inner_of_fixed {V : Dyn (List Bool) Arr Edit} {ok : ℤ → Prop} {N β T : ℕ} {δ P U Q : ℝ} (F : Fixed V (listW N) (fun xs => xs.length ≤ N ∧ Vals ok xs) (ListOk ok) (tapes β) T δ P U Q) :
    Inner V ok every N β T δ P U Q := by
  refine ⟨fun xs hx hv qs hq hl => F.right xs ⟨hx, hv⟩ qs hq hl, fun u hu xs hx hv => F.start u hu xs ⟨hx, hv⟩, fun u hu xs hx hv qs hq => F.asks u hu xs ⟨hx, hv⟩ qs hq, fun u hu xs hx hv qs hq d hd e he hp => (by cases hp), fun u hu xs hx hv qs hq => ?_⟩
  intro L
  rw [psum_steps, psum_one, marked_all]
  exact F.edits u hu xs ⟨hx, hv⟩ qs hq

variable {W : ℕ → Dyn (List Bool) Arr (ℕ × Option ℤ)} {bits : ℕ → Steps ℕ} {n : ℕ} {ok : ℤ → Prop} {K T β : ℕ} {δ : ℝ} {P U Q R X U₀ : ℕ → ℝ} {FU FQ FU₀ : ℕ → ℝ}

/-- **What is asked for the sharp sum**: `X ℓ` once for each structure, `U₀ ℓ` for an update. -/
structure Sharp (W : ℕ → Dyn (List Bool) Arr (ℕ × Option ℤ)) (bits : ℕ → Steps ℕ) (n : ℕ) (ok : ℤ → Prop) (K : ℕ) (P R X U₀ FU₀ : ℕ → ℝ) : Prop where
  sum : ∀ ℓ, n ≤ ℓ → ℓ ≤ K → Extra (innerV W ℓ) (listW (2 * ℓ)) (fun xs => xs.length ≤ 2 * ℓ ∧ Vals ok xs) (ListOk ok) (tapes (bits ℓ).val) (X ℓ) (U₀ ℓ)
  pay : ∀ ℓ ℓ', n ≤ ℓ → n ≤ ℓ' → ℓ' ≤ 2 * ℓ → 120 * ℓ + (P ℓ' + (ℓ' + (bits ℓ').cost + 2 * (bits ℓ').val + 4)) + X ℓ' ≤ ((ℓ / 2 + 1 : ℕ) : ℝ) * R ℓ
  upd : ∀ ℓ m, Near n ℓ m → U₀ ℓ + 1 + R ℓ ≤ FU₀ m

/-- Between two builds: `x` is what is paid for the next one. -/
theorem quiet_sum (H : Grows W bits n ok every K T β δ P U Q R FU FQ) (S : Sharp W bits n ok K P R X U₀ FU₀) {w : List Bool} {xs : Arr} (hv : Vals ok xs) (hK : max n xs.length ≤ K) (hw : β ≤ w.length) {qs : List (Op Edit)} (hq : ∀ q ∈ qs, ListOk ok q)
    (near : ∀ d ∈ playOn (innerV W (max n xs.length)) (listW (2 * max n xs.length)) ((innerV W (max n xs.length)).start (w.take (bits (max n xs.length)).val) xs).val xs qs, Near n (max n xs.length) d.arr.length) {x : ℝ}
    (hx : x ≤ psum every (fun _ => 1) (playOn (innerV W (max n xs.length)) (listW (2 * max n xs.length)) ((innerV W (max n xs.length)).start (w.take (bits (max n xs.length)).val) xs).val xs qs) * R (max n xs.length)) :
    let L := (playOn (innerV W (max n xs.length)) (listW (2 * max n xs.length)) ((innerV W (max n xs.length)).start (w.take (bits (max n xs.length)).val) xs).val xs qs).map bump
    psum every (fun d => (d.steps : ℝ)) L + x ≤ X (max n xs.length) + psum every (fun d => FU₀ d.arr.length) L := by
  have l0 : n ≤ max n xs.length := le_max_left _ _
  have hu := take_tape ((H.bits_le _ l0 hK).trans hw)
  have s1 := S.sum _ l0 hK _ hu xs ⟨by omega, hv⟩ qs hq
  set L₀ := playOn (innerV W (max n xs.length)) (listW (2 * max n xs.length)) ((innerV W (max n xs.length)).start (w.take (bits (max n xs.length)).val) xs).val xs qs
  have s2 : psum every (fun _ => 1) L₀ * (U₀ (max n xs.length) + 1 + R (max n xs.length)) ≤ psum every (fun d => FU₀ d.arr.length) L₀ := by
    rw [mul_comm, ← psum_const]
    exact psum_mono fun d hd => S.upd _ _ (near d hd)
  have s3 : psum every (fun d => (d.steps : ℝ)) L₀ ≤ X (max n xs.length) + psum every (fun _ => 1) L₀ * U₀ (max n xs.length) := by
    rw [psum_steps, psum_one, marked_all]; exact s1
  intro L
  rw [psum_bump, psum_arr]
  linarith

/-- **All updates together**: the first term once, and the sum of the bounds. -/
theorem grow_sum (H : Grows W bits n ok every K T β δ P U Q R FU FQ) (S : Sharp W bits n ok K P R X U₀ FU₀) : ∀ (k : ℕ) (qs : List (Op Edit)), qs.length ≤ k → ∀ (w : List Bool) (xs : Arr), Vals ok xs → (∀ q ∈ qs, ListOk ok q) → max n xs.length + qs.length ≤ K → (qs.length + 1) * β ≤ w.length →
    let L := playOn (growV W bits n) freeW ((growV W bits n).start w xs).val xs qs
    psum every (fun d => (d.steps : ℝ)) L ≤ X (max n xs.length) + psum every (fun d => FU₀ d.arr.length) L := by
  have quiet : ∀ (qs : List (Op Edit)) (w : List Bool) (xs : Arr), Vals ok xs → (∀ q ∈ qs, ListOk ok q) → max n xs.length ≤ K → β ≤ w.length → movesIn qs ≤ max n xs.length / 2 → let L := playOn (growV W bits n) freeW ((growV W bits n).start w xs).val xs qs
      psum every (fun d => (d.steps : ℝ)) L ≤ X (max n xs.length) + psum every (fun d => FU₀ d.arr.length) L := by
    intro qs w xs hv hq hK hw h
    obtain ⟨s1, -, s3⟩ := start_grow (W := W) (bits := bits) H.pos w hv
    obtain ⟨r1, r2, -⟩ := quiet_run (bits := bits) (v := w.drop (bits (max n xs.length)).val) qs _ _ _ xs s3 hq h
    rw [s1, r1]
    have := quiet_sum H S hv hK hw hq r2 (x := 0) (mul_nonneg (by rw [psum_one]; exact Nat.cast_nonneg _) (H.R0 _))
    dsimp only at this ⊢
    rwa [add_zero] at this
  intro k
  induction k with
  | zero =>
    intro qs hk w xs hv hq hK hw
    rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hk)] at hq hK hw ⊢
    exact quiet [] w xs hv hq (by omega) (le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) hw) (Nat.zero_le _)
  | succ k ih =>
    intro qs hk w xs hv hq hK hw
    have hβ : β ≤ w.length := le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) hw
    have hK' : max n xs.length ≤ K := by omega
    rcases cut (max n xs.length / 2) qs with h | ⟨q₁, e, q₂, rfl, h2, h3⟩
    · exact quiet qs w xs hv hq hK' hβ h
    · have he := hq (.edit e) (List.mem_append_right _ List.mem_cons_self)
      have hq₁ : ∀ q ∈ q₁, ListOk ok q := fun q h => hq q (List.mem_append_left _ h)
      have hq₂ : ∀ q ∈ q₂, ListOk ok q := fun q h => hq q (List.mem_append_right _ (List.mem_cons_of_mem _ h))
      obtain ⟨c, c₀, t1, t2, t3, t4, t5, t6⟩ := turn_run (W := W) (bits := bits) (q₂ := q₂) H.pos w hv hq₁ he h2 h3
      rw [List.length_append, List.length_cons] at hk hK hw
      have l0 : n ≤ max n xs.length := le_max_left _ _
      have ly := length_data q₁ xs
      have ly2 : (e.free (dataOn freeW xs q₁)).length ≤ xs.length + q₁.length + 1 := (length_data [.edit e] _).trans (by simp only [List.length_singleton]; omega)
      have hv' : β ≤ (w.drop (bits (max n xs.length)).val).length ∧ (q₂.length + 1) * β ≤ (w.drop (bits (max n xs.length)).val).length := by
        have b1 := H.bits_le _ l0 hK'
        have b2 : (q₂.length + 1) * β + β ≤ (q₁.length + (q₂.length + 1) + 1) * β := by nlinarith
        have b3 : β ≤ (q₂.length + 1) * β := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
        rw [List.length_drop]; omega
      have K2 : max n (e.free (dataOn freeW xs q₁)).length ≤ K := by omega
      have later := ih q₂ (by omega) (w.drop (bits (max n xs.length)).val) _ t6 hq₂ (by omega) hv'.2
      intro L
      have eL : L = _ := t1
      rw [eL]
      -- the next build and its first term are paid by the insertions and deletions since the last one
      have pay : ((120 * max n xs.length + ((growV W bits n).start (w.drop (bits (max n xs.length)).val) (e.free (dataOn freeW xs q₁))).cost : ℕ) : ℝ) + X (max n (e.free (dataOn freeW xs q₁)).length) ≤
          psum every (fun _ => 1) (playOn (innerV W (max n xs.length)) (listW (2 * max n xs.length)) ((innerV W (max n xs.length)).start (w.take (bits (max n xs.length)).val) xs).val xs (q₁ ++ [.edit e])) * R (max n xs.length) := by
        have b1 := build_price H t6 K2 hv'.1
        have b2 := S.pay (max n xs.length) (max n (e.free (dataOn freeW xs q₁)).length) l0 (le_max_left _ _) (by omega)
        have b3 := moves_marked (innerV W (max n xs.length)) (listW (2 * max n xs.length)) H.marks (q₁ ++ [.edit e]) ((innerV W (max n xs.length)).start (w.take (bits (max n xs.length)).val) xs).val xs
        have b4 : movesIn (q₁ ++ [.edit e]) = max n xs.length / 2 + 1 := by
          have : movesIn (q₁ ++ [.edit e]) = movesIn q₁ + movesIn [.edit e] := by rw [movesIn, movesIn, movesIn, List.filter_append, List.length_append]
          rw [this, h3, movesIn_cons, show isMove (.edit e) = e.moves from rfl, h2]; rfl
        rw [b4] at b3
        have b5 := mul_le_mul_of_nonneg_right b3 (H.R0 (max n xs.length))
        push_cast at b1 b2 b5 ⊢; linarith
      have g3 := quiet_sum H S hv hK' hβ (qs := q₁ ++ [.edit e]) (fun q h => (List.mem_append.1 h).elim (hq₁ q) fun c => (List.mem_singleton.1 c) ▸ he) t4 pay
      have me : ∀ (y : Arr) (s : ℕ), marked every ⟨.edit e, y, none, s⟩ = true := fun _ _ => rfl
      rw [t2, List.map_append] at g3
      dsimp only at g3 later
      rw [psum_append, psum_append, List.map_cons, List.map_nil, psum_cons, psum_cons] at g3
      rw [psum_append, psum_append, psum_cons, psum_cons, me]
      simp only [bump, me, ite_true] at g3 ⊢
      have t3' : (c : ℝ) ≤ c₀ + 1 + ((120 * max n xs.length + ((growV W bits n).start (w.drop (bits (max n xs.length)).val) (e.free (dataOn freeW xs q₁))).cost : ℕ) : ℝ) := by
        rw [Nat.add_assoc] at t3; exact_mod_cast t3
      have nil : ∀ f : Done Arr Edit → ℝ, psum every f [] = 0 := fun f => rfl
      rw [nil, nil] at g3
      push_cast at g3 t3' ⊢
      linarith

end RangeLIS.PaperText.XGap
