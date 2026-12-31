import RangeLIS.PaperText.XGrowTurn
import RangeLIS.PaperText.XGrowTape

/-!
# Lists of any length: the general theorem

`Inner`: what is asked of the structure for at most `2ℓ` places, for each `ℓ`.  **`grow_all`**: the structure that builds again: "The insertions and deletions since the last build pay for the next one"; "every build draws new random bits, …, there are at most `t + 1` builds, so some answer is wrong with probability at most" `(t + 1) δ`.

"Fix everything that happened before a build": here the whole list of requests is fixed first (`grow_right`), so the lists and the moments of all builds are fixed, too, and each build has its own part of the random bits.  The adversary comes at the end, as in `coupled`.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.XGap
open Steps Gap
open RangeLIS.Headline (prob)
open RangeLIS.BelowHalf.Odds (tapes mem_tapes)

/-- What is asked of a structure for at most `N` places with `β` random bits, for at most `T` requests: the marked updates take at most `U` steps each on average, all others at most `U` each. -/
structure Inner (V : Dyn (List Bool) Arr Edit) (ok : ℤ → Prop) (p : Edit → Bool) (N β T : ℕ) (δ P U Q : ℝ) : Prop where
  right : ∀ xs : Arr, xs.length ≤ N → Vals ok xs → ∀ qs, (∀ q ∈ qs, ListOk ok q) → qs.length ≤ T → 1 - δ ≤ prob (tapes β) fun u => AllRight (listW N) (playOn V (listW N) (V.start u xs).val xs qs)
  start : ∀ u ∈ tapes β, ∀ xs : Arr, xs.length ≤ N → Vals ok xs → ((V.start u xs).cost : ℝ) ≤ P
  asks : ∀ u ∈ tapes β, ∀ xs : Arr, xs.length ≤ N → Vals ok xs → ∀ qs, (∀ q ∈ qs, ListOk ok q) → AsksLe (playOn V (listW N) (V.start u xs).val xs qs) Q
  rest : ∀ u ∈ tapes β, ∀ xs : Arr, xs.length ≤ N → Vals ok xs → ∀ qs, (∀ q ∈ qs, ListOk ok q) → ∀ d ∈ playOn V (listW N) (V.start u xs).val xs qs, ∀ e, d.op = .edit e → p e = false → (d.steps : ℝ) ≤ U
  sum : ∀ u ∈ tapes β, ∀ xs : Arr, xs.length ≤ N → Vals ok xs → ∀ qs, (∀ q ∈ qs, ListOk ok q) → let L := playOn V (listW N) (V.start u xs).val xs qs
    psum p (fun d => (d.steps : ℝ)) L ≤ psum p (fun _ => 1) L * U

variable {W : ℕ → Dyn (List Bool) Arr (ℕ × Option ℤ)} {bits : ℕ → Steps ℕ} {n : ℕ} {ok : ℤ → Prop} {p : Edit → Bool}

/-- **The hypotheses**: the structures for `n ≤ ℓ ≤ K`; `price ℓ` for a build, `R ℓ` is what every insertion and deletion pays for the next one; `FU m`, `FQ m` are the bounds for a list of `m` places. -/
structure Grows (W : ℕ → Dyn (List Bool) Arr (ℕ × Option ℤ)) (bits : ℕ → Steps ℕ) (n : ℕ) (ok : ℤ → Prop) (p : Edit → Bool) (K T β : ℕ) (δ : ℝ) (P U Q R : ℕ → ℝ) (FU FQ : ℕ → ℝ) : Prop where
  pos : 1 ≤ n
  inner : ∀ ℓ, n ≤ ℓ → ℓ ≤ K → Inner (innerV W ℓ) ok p (2 * ℓ) (bits ℓ).val T δ (P ℓ) (U ℓ) (Q ℓ)
  bits_le : ∀ ℓ, n ≤ ℓ → ℓ ≤ K → (bits ℓ).val ≤ β
  marks : ∀ e : Edit, e.moves = true → p e = true
  R0 : ∀ ℓ, 0 ≤ R ℓ
  pay : ∀ ℓ ℓ', n ≤ ℓ → n ≤ ℓ' → ℓ' ≤ 2 * ℓ → 120 * ℓ + (P ℓ' + (ℓ' + (bits ℓ').cost + 2 * (bits ℓ').val + 4)) ≤ ((ℓ / 2 + 1 : ℕ) : ℝ) * R ℓ
  upd : ∀ ℓ m, Near n ℓ m → U ℓ + 1 + R ℓ ≤ FU m
  ask : ∀ ℓ m, Near n ℓ m → Q ℓ + 1 ≤ FQ m

variable {K T β : ℕ} {δ : ℝ} {P U Q R : ℕ → ℝ} {FU FQ : ℕ → ℝ}

theorem take_tape {b : ℕ} {w : List Bool} (h : b ≤ w.length) : w.take b ∈ tapes b := mem_tapes.2 (by rw [List.length_take]; omega)

theorem build_price (H : Grows W bits n ok p K T β δ P U Q R FU FQ) {w : List Bool} {xs : Arr} (hv : Vals ok xs) (hK : max n xs.length ≤ K) (hw : β ≤ w.length) :
    (((growV W bits n).start w xs).cost : ℝ) ≤ P (max n xs.length) + ((max n xs.length : ℕ) + (bits (max n xs.length)).cost + 2 * (bits (max n xs.length)).val + 4) := by
  have l0 : n ≤ max n xs.length := le_max_left _ _
  have h1 := (H.inner _ l0 hK).start _ (take_tape ((H.bits_le _ l0 hK).trans hw)) xs (by omega) hv
  rw [(start_grow H.pos w hv).2.1]
  have h2 : (xs.length : ℝ) ≤ (max n xs.length : ℕ) := by exact_mod_cast le_max_right n xs.length
  push_cast at h2 ⊢; linarith

/-- The requests `qs` without a build. -/
theorem quiet_cheap (H : Grows W bits n ok p K T β δ P U Q R FU FQ) {w : List Bool} {xs : Arr} (hv : Vals ok xs) (hK : max n xs.length ≤ K) (hw : β ≤ w.length) {qs : List (Op Edit)} (hq : ∀ q ∈ qs, ListOk ok q)
    (near : ∀ d ∈ playOn (innerV W (max n xs.length)) (listW (2 * max n xs.length)) ((innerV W (max n xs.length)).start (w.take (bits (max n xs.length)).val) xs).val xs qs, Near n (max n xs.length) d.arr.length) {x : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ psum p (fun _ => 1) (playOn (innerV W (max n xs.length)) (listW (2 * max n xs.length)) ((innerV W (max n xs.length)).start (w.take (bits (max n xs.length)).val) xs).val xs qs) * R (max n xs.length)) :
    let L := (playOn (innerV W (max n xs.length)) (listW (2 * max n xs.length)) ((innerV W (max n xs.length)).start (w.take (bits (max n xs.length)).val) xs).val xs qs).map bump
    AsksLe L (Q (max n xs.length) + 1) ∧ Cheap p FU FQ L ∧ psum p (fun d => (d.steps : ℝ)) L + x ≤ psum p (fun d => FU d.arr.length) L := by
  have l0 : n ≤ max n xs.length := le_max_left _ _
  have I := H.inner _ l0 hK
  have hu := take_tape ((H.bits_le _ l0 hK).trans hw)
  have l2 : xs.length ≤ 2 * max n xs.length := by omega
  set L₀ := playOn (innerV W (max n xs.length)) (listW (2 * max n xs.length)) ((innerV W (max n xs.length)).start (w.take (bits (max n xs.length)).val) xs).val xs qs
  have s1 := I.sum _ hu xs l2 hv qs hq
  have s2 : psum p (fun _ => 1) L₀ * (U (max n xs.length) + 1 + R (max n xs.length)) ≤ psum p (fun d => FU d.arr.length) L₀ := by
    rw [mul_comm, ← psum_const]
    exact psum_mono fun d hd => H.upd _ _ (near d hd)
  have s3 : psum p (fun d => (d.steps : ℝ)) (L₀.map bump) + x ≤ psum p (fun d => FU d.arr.length) (L₀.map bump) := by
    rw [psum_bump, psum_arr]
    change psum p (fun d => (d.steps : ℝ)) L₀ ≤ psum p (fun _ => 1) L₀ * U (max n xs.length) at s1
    linarith
  have a1 : AsksLe (L₀.map bump) (Q (max n xs.length) + 1) := fun d hd l r hl => by
    obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.1 hd
    have := I.asks _ hu xs l2 hv qs hq d₀ hd₀ l r hl
    simp only [bump]; push_cast; linarith
  refine ⟨a1, ⟨fun d hd l r hl => ?_, fun d hd e hl hp => ?_, by linarith⟩, s3⟩
  · obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.1 hd
    exact (a1 _ hd l r hl).trans (H.ask _ _ (near d₀ hd₀))
  · obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.1 hd
    have := I.rest _ hu xs l2 hv qs hq d₀ hd₀ e hl hp
    have h2 := H.upd _ _ (near d₀ hd₀)
    have h3 := H.R0 (max n xs.length)
    simp only [bump]; push_cast; linarith

/-- **The steps of a run on fixed requests.** -/
theorem grow_cheap (H : Grows W bits n ok p K T β δ P U Q R FU FQ) : ∀ (k : ℕ) (qs : List (Op Edit)), qs.length ≤ k → ∀ (w : List Bool) (xs : Arr), Vals ok xs → (∀ q ∈ qs, ListOk ok q) → max n xs.length + qs.length ≤ K → (qs.length + 1) * β ≤ w.length →
    Cheap p FU FQ (playOn (growV W bits n) freeW ((growV W bits n).start w xs).val xs qs) := by
  intro k
  induction k with
  | zero =>
    intro qs hk w xs _ _ _ _
    rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hk)]
    exact ⟨fun d hd => by (cases hd), fun d hd => by (cases hd), le_rfl⟩
  | succ k ih =>
    intro qs hk w xs hv hq hK hw
    have hβ : β ≤ w.length := le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) hw
    have hK' : max n xs.length ≤ K := by omega
    obtain ⟨s1, -, s3⟩ := start_grow (W := W) (bits := bits) H.pos w hv
    rcases cut (max n xs.length / 2) qs with h | ⟨q₁, e, q₂, rfl, h2, h3⟩
    · obtain ⟨r1, r2, -⟩ := quiet_run (bits := bits) (v := w.drop (bits (max n xs.length)).val) qs _ _ _ xs s3 hq h
      rw [s1, r1]
      exact (quiet_cheap H hv hK' hβ hq r2 le_rfl (mul_nonneg (by simp only [psum]; exact List.sum_nonneg fun x hx => by obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx; exact zero_le_one) (H.R0 _))).2.1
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
      rw [t1, List.append_cons]
      refine Cheap.append ?_ (ih q₂ (by omega) _ _ t6 hq₂ (by omega) hv'.2)
      -- the build is paid by the insertions and deletions since the last one
      have pay : ((120 * max n xs.length + ((growV W bits n).start (w.drop (bits (max n xs.length)).val) (e.free (dataOn freeW xs q₁))).cost : ℕ) : ℝ) ≤ psum p (fun _ => 1) (playOn (innerV W (max n xs.length)) (listW (2 * max n xs.length)) ((innerV W (max n xs.length)).start (w.take (bits (max n xs.length)).val) xs).val xs (q₁ ++ [.edit e])) * R (max n xs.length) := by
        have b1 := build_price H t6 K2 hv'.1
        have b2 := H.pay (max n xs.length) (max n (e.free (dataOn freeW xs q₁)).length) l0 (le_max_left _ _) (by omega)
        have b3 := moves_marked (innerV W (max n xs.length)) (listW (2 * max n xs.length)) H.marks (q₁ ++ [.edit e]) ((innerV W (max n xs.length)).start (w.take (bits (max n xs.length)).val) xs).val xs
        have b4 : movesIn (q₁ ++ [.edit e]) = max n xs.length / 2 + 1 := by
          have : movesIn (q₁ ++ [.edit e]) = movesIn q₁ + movesIn [.edit e] := by rw [movesIn, movesIn, movesIn, List.filter_append, List.length_append]
          rw [this, h3, movesIn_cons, show isMove (.edit e) = e.moves from rfl, h2]; rfl
        rw [b4] at b3
        have b5 := mul_le_mul_of_nonneg_right b3 (H.R0 (max n xs.length))
        push_cast at b1 b2 b5 ⊢; linarith
      obtain ⟨g1, g2, g3⟩ := quiet_cheap H hv hK' hβ (qs := q₁ ++ [.edit e]) (fun q h => (List.mem_append.1 h).elim (hq₁ q) fun c => (List.mem_singleton.1 c) ▸ he) t4 (Nat.cast_nonneg _) pay
      rw [t2, List.map_append] at g2 g3
      have me : ∀ (y : Arr) (s : ℕ), marked p ⟨.edit e, y, none, s⟩ = true := fun _ _ => H.marks e h2
      refine ⟨fun d hd l r hl => ?_, fun d hd e' hl hp => ?_, ?_⟩
      · rcases List.mem_append.1 hd with hd | hd
        · exact g2.asks d (List.mem_append_left _ hd) l r hl
        · rw [List.mem_singleton.1 hd] at hl; cases hl
      · rcases List.mem_append.1 hd with hd | hd
        · exact g2.rest d (List.mem_append_left _ hd) e' hl hp
        · rw [List.mem_singleton.1 hd] at hl; cases hl; rw [H.marks e h2] at hp; cases hp
      · rw [psum_append, psum_append, List.map_cons, List.map_nil, psum_cons, psum_cons] at g3
        rw [psum_append, psum_append, psum_cons, psum_cons, me]
        simp only [bump, me, ite_true] at g3 ⊢
        have t3' : (c : ℝ) ≤ c₀ + 1 + ((120 * max n xs.length + ((growV W bits n).start (w.drop (bits (max n xs.length)).val) (e.free (dataOn freeW xs q₁))).cost : ℕ) : ℝ) := by
          rw [Nat.add_assoc] at t3; exact_mod_cast t3
        push_cast at g3 t3' ⊢
        linarith

end RangeLIS.PaperText.XGap
