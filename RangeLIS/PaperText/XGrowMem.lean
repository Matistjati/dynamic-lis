import RangeLIS.PaperText.XGrowMemDefs
import RangeLIS.PaperText.XGrowMain

/-!
# Lists of any length: the memory

**`grow_mem`**: after any requests the memory is at most `PM ℓ + 3 + (⌊ℓ/2⌋ + 1) R ℓ`, for an `ℓ` that is at most a constant times `max(n, m)`; `PM ℓ` bounds the memory of the structure for `2 ℓ` places, and `(⌊ℓ/2⌋ + 1) R ℓ` is what the insertions and deletions pay for a build.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.XGap
open Steps Gap
open RangeLIS.BelowHalf.Odds (tapes mem_tapes)

section parts
variable {τ α ε : Type} (V : Dyn τ α ε) (W : World α ε)

theorem stateOn_append (qs' : List (Op ε)) : ∀ (qs : List (Op ε)) (σ : V.State), stateOn V σ (qs ++ qs') = stateOn V (stateOn V σ qs) qs'
  | [], _ => rfl
  | .edit e :: qs, σ => stateOn_append qs' qs (V.edit σ e).val
  | .ask _ _ :: qs, σ => stateOn_append qs' qs σ

theorem dataOn_append (qs' : List (Op ε)) : ∀ (qs : List (Op ε)) (a : α), dataOn W a (qs ++ qs') = dataOn W (dataOn W a qs) qs'
  | [], _ => rfl
  | .edit e :: qs, a => dataOn_append qs' qs (W.after a e)
  | .ask _ _ :: qs, a => dataOn_append qs' qs a

theorem ops_of : ∀ (qs : List (Op ε)) (σ : V.State) (a : α), (playOn V W σ a qs).map Done.op = qs
  | [], _, _ => rfl
  | .edit _ :: qs, _, _ => congrArg (List.cons _) (ops_of qs _ _)
  | .ask _ _ :: qs, _, _ => congrArg (List.cons _) (ops_of qs _ _)

end parts

variable {W : ℕ → Dyn (List Bool) Arr (ℕ × Option ℤ)} {bits : ℕ → Steps ℕ} {n : ℕ} {ok : ℤ → Prop} {p : Edit → Bool}

theorem movesIn_snoc (qs : List (Op Edit)) (q : Op Edit) : movesIn (qs ++ [q]) = movesIn qs + if isMove q then 1 else 0 := by
  rw [movesIn, List.filter_append, List.length_append]
  cases k : isMove q <;> simp [movesIn, k]

theorem past_quiet : ∀ (qs : List (Op Edit)) (w : List Bool) (xs : Arr) (rs : List (Op Edit)), movesIn rs + movesIn qs ≤ max n xs.length / 2 → qs.foldl (Past.next bits n) ⟨w, xs, rs⟩ = ⟨w, xs, rs ++ qs⟩
  | [], w, xs, rs, _ => by rw [List.append_nil]; rfl
  | q :: qs, w, xs, rs, h => by
    rw [movesIn_cons] at h
    have e : Past.next bits n ⟨w, xs, rs⟩ q = ⟨w, xs, rs ++ [q]⟩ := by
      refine ite_eq_right fun c => ?_
      have c2 : movesIn rs = max n xs.length / 2 := c.2
      rw [c.1] at h; simp only [ite_true] at h; omega
    rw [List.foldl_cons, e, past_quiet qs w xs (rs ++ [q]) (by rw [movesIn_snoc]; omega), List.append_assoc]; rfl

theorem past_turn (w : List Bool) (xs : Arr) {q₁ : List (Op Edit)} {e : Edit} (hm : e.moves = true) (hj : movesIn q₁ = max n xs.length / 2) (q₂ : List (Op Edit)) :
    pastOf bits n w xs (q₁ ++ .edit e :: q₂) = pastOf bits n (w.drop (bits (max n xs.length)).val) (e.free (dataOn freeW xs q₁)) q₂ := by
  have h1 : q₁.foldl (Past.next bits n) ⟨w, xs, []⟩ = ⟨w, xs, q₁⟩ := past_quiet q₁ w xs [] (by rw [show movesIn [] = 0 from rfl]; omega)
  rw [pastOf, List.foldl_append, h1, List.foldl_cons]
  have h2 : Past.next bits n ⟨w, xs, q₁⟩ (.edit e) = ⟨w.drop (bits (max n xs.length)).val, dataOn freeW xs (q₁ ++ [.edit e]), []⟩ := ite_eq_left ⟨hm, hj⟩
  rw [h2, dataOn_append]; rfl

/-- The state after the operation that builds anew. -/
theorem turn_state (hn : 1 ≤ n) (w : List Bool) {xs : Arr} (hv : Vals ok xs) {q₁ : List (Op Edit)} {e : Edit} (hq : ∀ q ∈ q₁, ListOk ok q) (he : ListOk ok (.edit e)) (hm : e.moves = true) (hj : movesIn q₁ = max n xs.length / 2) (q₂ : List (Op Edit)) :
    stateOn (growV W bits n) ((growV W bits n).start w xs).val (q₁ ++ .edit e :: q₂) = stateOn (growV W bits n) ((growV W bits n).start (w.drop (bits (max n xs.length)).val) (e.free (dataOn freeW xs q₁))).val q₂ := by
  obtain ⟨s1, -, s3⟩ := start_grow (W := W) (bits := bits) hn w hv
  obtain ⟨-, -, G', s', h3, -, -, h6⟩ := quiet_run (bits := bits) (v := w.drop (bits (max n xs.length)).val) q₁ _ _ _ xs s3 hq hj.le
  rw [hj, Nat.sub_self] at h3 h6
  obtain ⟨f1, -⟩ := free_facts (c := 2 * max n xs.length) e h6.vals he (Or.inl (by have := h6.room; omega))
  have g := (editG_cells h6.holds e).1
  rw [f1] at g
  have r1 := (listG_spec (by omega) g).1
  rw [stateOn_append, s1, h3]
  refine congrArg (fun σ => stateOn (growV W bits n) σ q₂) ?_
  simp only [growV, val_bind, hm]
  rw [show (listG ((gapV (W (max n xs.length)) (2 * max n xs.length)).edit (G', s') e).val.1).val = e.free (dataOn freeW xs q₁) from r1]

variable {K T β : ℕ} {δ : ℝ} {P U Q R PM : ℕ → ℝ} {FU FQ : ℕ → ℝ} {mem : ℕ → Mem (List Bool) Arr Edit}

/-- **The memory after any requests.** -/
theorem grow_mem (H : Grows W bits n ok p K T β δ P U Q R FU FQ)
    (hmem : ∀ ℓ, n ≤ ℓ → ℓ ≤ K → ∀ u ∈ tapes (bits ℓ).val, ∀ ys : Arr, ys.length ≤ 2 * ℓ → Vals ok ys → ∀ rs, (∀ q ∈ rs, ListOk ok q) → ∃ M : ℕ, (M : ℝ) ≤ PM ℓ ∧ mem ℓ u ys rs M) :
    ∀ (k : ℕ) (qs : List (Op Edit)), qs.length ≤ k → ∀ (w : List Bool) (xs : Arr), Vals ok xs → (∀ q ∈ qs, ListOk ok q) → max n xs.length + qs.length + 1 ≤ K → (qs.length + 2) * β ≤ w.length →
      ∃ ℓ M : ℕ, Near n ℓ (dataOn freeW xs qs).length ∧ (M : ℝ) ≤ PM ℓ + 3 + ((ℓ / 2 + 1 : ℕ) : ℝ) * R ℓ ∧ memV W bits n ok mem w xs qs M := by
  have quiet : ∀ (qs : List (Op Edit)) (w : List Bool) (xs : Arr), Vals ok xs → (∀ q ∈ qs, ListOk ok q) → max n xs.length + qs.length + 1 ≤ K → (qs.length + 2) * β ≤ w.length → movesIn qs ≤ max n xs.length / 2 →
      ∃ ℓ M : ℕ, Near n ℓ (dataOn freeW xs qs).length ∧ (M : ℝ) ≤ PM ℓ + 3 + ((ℓ / 2 + 1 : ℕ) : ℝ) * R ℓ ∧ memV W bits n ok mem w xs qs M := by
    intro qs w xs hv hq hK hw hj
    have l0 : n ≤ max n xs.length := le_max_left _ _
    have hK' : max n xs.length ≤ K := by omega
    have n1 := H.pos
    have b1 := H.bits_le _ l0 hK'
    have b2 : β + β ≤ w.length := le_trans (by nlinarith) hw
    obtain ⟨s1, -, s3⟩ := start_grow (W := W) (bits := bits) H.pos w hv
    obtain ⟨-, -, G', s', h3, h4, -, h6⟩ := quiet_run (bits := bits) (v := w.drop (bits (max n xs.length)).val) qs _ _ _ xs s3 hq hj
    obtain ⟨M₀, m1, m2⟩ := hmem _ l0 hK' (w.take (bits (max n xs.length)).val) (take_tape (by omega)) xs (by omega) hv qs hq
    have pay0 : 0 ≤ ((max n xs.length / 2 + 1 : ℕ) : ℝ) * R (max n xs.length) := mul_nonneg (Nat.cast_nonneg _) (H.R0 _)
    -- a build now would cost at most this
    have turn : ∀ e : Edit, ListOk ok (.edit e) → e.moves = true → ((turnCost W bits n ⟨max n xs.length, max n xs.length / 2 - movesIn qs, G', s', w.drop (bits (max n xs.length)).val⟩ e : ℕ) : ℝ) ≤ ((max n xs.length / 2 + 1 : ℕ) : ℝ) * R (max n xs.length) := fun e he hm => by
      have room := h6.room
      obtain ⟨f1, f2, f3, -⟩ := free_facts (c := 2 * max n xs.length) e h6.vals he (Or.inl (by omega))
      have g := (editG_cells h6.holds e).1
      rw [f1] at g
      obtain ⟨r1, r2⟩ := listG_spec (by omega) g
      rw [hm] at f3
      simp only [ite_true] at f3
      have ly := length_data qs xs
      have K2 : max n (e.free (dataOn freeW xs qs)).length ≤ K := by omega
      have c1 := build_price (W := W) H f2 K2 (w := w.drop (bits (max n xs.length)).val) (by rw [List.length_drop]; omega)
      have c2 := H.pay (max n xs.length) (max n (e.free (dataOn freeW xs qs)).length) l0 (le_max_left _ _) (by omega)
      have e1 : turnCost W bits n ⟨max n xs.length, max n xs.length / 2 - movesIn qs, G', s', w.drop (bits (max n xs.length)).val⟩ e = (listG (editG G' e).val.1).cost + (buildV W bits n (w.drop (bits (max n xs.length)).val) (e.free (dataOn freeW xs qs))).cost := by
        rw [← r1]; rfl
      rw [e1]
      have r3 : ((listG (editG G' e).val.1).cost : ℝ) ≤ 120 * (max n xs.length : ℕ) := by exact_mod_cast (by omega : (listG (editG G' e).val.1).cost ≤ 120 * max n xs.length)
      have c1' : ((buildV W bits n (w.drop (bits (max n xs.length)).val) (e.free (dataOn freeW xs qs))).cost : ℝ) ≤ _ := c1
      rw [Nat.cast_add]; linarith
    have st : stateOn (growV W bits n) ((growV W bits n).start w xs).val qs = ⟨max n xs.length, max n xs.length / 2 - movesIn qs, G', s', w.drop (bits (max n xs.length)).val⟩ := by rw [s1]; exact h3
    have ps : pastOf bits n w xs qs = ⟨w, xs, qs⟩ := past_quiet qs w xs [] (by rw [show movesIn [] = 0 from rfl]; omega)
    refine ⟨max n xs.length, M₀ + 3 + ⌊((max n xs.length / 2 + 1 : ℕ) : ℝ) * R (max n xs.length)⌋₊, ⟨l0, h6.near.trans (by omega)⟩, ?_, ?_⟩
    · have := Nat.floor_le pay0
      rw [Nat.cast_add, Nat.cast_add]; push_cast at this ⊢; linarith
    · unfold memV
      rw [st, ps]
      exact ⟨h4, M₀, m2, by omega, fun e he hm _ => Nat.add_le_add_left (Nat.le_floor (turn e he hm)) _⟩
  intro k
  induction k with
  | zero =>
    intro qs hk w xs hv hq hK hw
    exact quiet qs w xs hv hq hK hw (by rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hk)]; exact Nat.zero_le _)
  | succ k ih =>
    intro qs hk w xs hv hq hK hw
    rcases cut (max n xs.length / 2) qs with h | ⟨q₁, e, q₂, rfl, h2, h3⟩
    · exact quiet qs w xs hv hq hK hw h
    · have he := hq (.edit e) (List.mem_append_right _ List.mem_cons_self)
      have hq₁ : ∀ q ∈ q₁, ListOk ok q := fun q h => hq q (List.mem_append_left _ h)
      have hq₂ : ∀ q ∈ q₂, ListOk ok q := fun q h => hq q (List.mem_append_right _ (List.mem_cons_of_mem _ h))
      rw [List.length_append, List.length_cons] at hk hK hw
      have ly := length_data q₁ xs
      have ly2 : (e.free (dataOn freeW xs q₁)).length ≤ xs.length + q₁.length + 1 := (length_data [.edit e] _).trans (by simp only [List.length_singleton]; omega)
      obtain ⟨_, _, _, _, _, _, _, t6⟩ := turn_run (W := W) (bits := bits) (q₂ := q₂) H.pos w hv hq₁ he h2 h3
      have b1 := H.bits_le _ (le_max_left n xs.length) (by omega)
      have b2 : (q₂.length + 2) * β + β ≤ (q₁.length + (q₂.length + 1) + 2) * β := by nlinarith
      obtain ⟨ℓ, M, m1, m2, m3⟩ := ih q₂ (by omega) (w.drop (bits (max n xs.length)).val) _ t6 hq₂ (by omega) (by rw [List.length_drop]; omega)
      refine ⟨ℓ, M, ?_, m2, ?_⟩
      · rw [dataOn_append]; exact m1
      · unfold memV at m3 ⊢
        rw [turn_state H.pos w hv hq₁ he h2 h3 q₂, past_turn w xs h2 h3 q₂]
        exact m3

end RangeLIS.PaperText.XGap
