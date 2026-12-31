import RangeLIS.PaperText.XGrowMain

/-!
# Lists of any length: the probability, and the general theorem

* `grow_right`: fixed requests, a union over the builds.
* **`grow_all`**: against an adversary that sees the answers.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.XGap
open Steps Gap
open RangeLIS.Headline (prob)
open RangeLIS.BelowHalf.Odds (tapes mem_tapes)

variable {W : ℕ → Dyn (List Bool) Arr (ℕ × Option ℤ)} {bits : ℕ → Steps ℕ} {n : ℕ} {ok : ℤ → Prop} {p : Edit → Bool} {K T β : ℕ} {δ : ℝ} {P U Q R : ℕ → ℝ} {FU FQ : ℕ → ℝ}

theorem right_bump {N : ℕ} {L : List (Done Arr Edit)} (h : AllRight (listW N) L) : AllRight freeW (L.map bump) := fun d hd l r hl => by
  obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.1 hd
  exact h d₀ hd₀ l r hl

theorem right_both {α ε : Type} {W : World α ε} {L L' : List (Done α ε)} (h : AllRight W L) (h' : AllRight W L') : AllRight W (L ++ L') := fun d hd => (List.mem_append.1 hd).elim (h d) (h' d)

/-- "So some structure fails with probability at most" the number of builds times `δ`. -/
theorem grow_right (H : Grows W bits n ok p K T β δ P U Q R FU FQ) (hδ : 0 ≤ δ) : ∀ (k : ℕ) (qs : List (Op Edit)), qs.length ≤ k → ∀ (xs : Arr), Vals ok xs → (∀ q ∈ qs, ListOk ok q) → max n xs.length + qs.length ≤ K → qs.length ≤ T → ∀ m : ℕ, (qs.length + 1) * β ≤ m →
    1 - (qs.length + 1) * δ ≤ prob (tapes m) fun w => AllRight freeW (playOn (growV W bits n) freeW ((growV W bits n).start w xs).val xs qs) := by
  intro k
  induction k with
  | zero =>
    intro qs hk xs _ _ _ _ m _
    rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hk)]
    have : 1 ≤ prob (tapes m) fun w => AllRight freeW (playOn (growV W bits n) freeW ((growV W bits n).start w xs).val xs []) :=
      (prob_all m).ge.trans (prob_up _ fun w _ d hd => by cases hd)
    refine le_trans ?_ this
    rw [List.length_nil, Nat.cast_zero, zero_add, one_mul]; linarith
  | succ k ih =>
    intro qs hk xs hv hq hK hT m hm
    have l0 : n ≤ max n xs.length := le_max_left _ _
    have hK' : max n xs.length ≤ K := by omega
    have l2 : xs.length ≤ 2 * max n xs.length := by omega
    have I := H.inner _ l0 hK'
    have b1 := H.bits_le _ l0 hK'
    have b0 : β ≤ m := le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) hm
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (b1.trans b0)
    rcases cut (max n xs.length / 2) qs with h | ⟨q₁, e, q₂, rfl, h2, h3⟩
    · have h1 := I.right xs l2 hv qs hq hT
      rw [← prob_first _ r] at h1
      refine le_trans ?_ (h1.trans (prob_up _ fun w hw => ?_))
      · have : (0 : ℝ) ≤ qs.length * δ := mul_nonneg (Nat.cast_nonneg _) hδ
        linarith
      · obtain ⟨s1, -, s3⟩ := start_grow (W := W) (bits := bits) H.pos w hv
        rw [s1, (quiet_run (bits := bits) (v := w.drop (bits (max n xs.length)).val) qs _ _ _ xs s3 hq h).1]
        exact right_bump hw
    · have he := hq (.edit e) (List.mem_append_right _ List.mem_cons_self)
      have hq₁ : ∀ q ∈ q₁, ListOk ok q := fun q h => hq q (List.mem_append_left _ h)
      have hq₂ : ∀ q ∈ q₂, ListOk ok q := fun q h => hq q (List.mem_append_right _ (List.mem_cons_of_mem _ h))
      rw [List.length_append, List.length_cons] at hk hK hT hm
      have ly := length_data q₁ xs
      have ly2 : (e.free (dataOn freeW xs q₁)).length ≤ xs.length + q₁.length + 1 := (length_data [.edit e] _).trans (by simp only [List.length_singleton]; omega)
      have t6 : Vals ok (e.free (dataOn freeW xs q₁)) := by
        obtain ⟨_, _, _, _, _, _, _, t⟩ := turn_run (W := W) (bits := bits) (q₂ := q₂) H.pos [] hv hq₁ he h2 h3
        exact t
      have hr : (q₂.length + 1) * β ≤ r := by
        have b2 : (q₂.length + 1) * β + β ≤ (q₁.length + (q₂.length + 1) + 1) * β := by nlinarith
        omega
      have p1 := I.right xs l2 hv (q₁ ++ [.edit e]) (fun q h => (List.mem_append.1 h).elim (hq₁ q) fun c => (List.mem_singleton.1 c) ▸ he) (by rw [List.length_append, List.length_singleton]; omega)
      have p2 := ih q₂ (by omega) _ t6 hq₂ (by omega) (by omega) r hr
      refine le_trans ?_ ((prob_two p1 p2).trans (prob_up _ fun w hw => ?_))
      · rw [List.length_append, List.length_cons]
        have : (0 : ℝ) ≤ q₁.length * δ := mul_nonneg (Nat.cast_nonneg _) hδ
        push_cast; linarith
      · obtain ⟨c, c₀, t1, t2, -⟩ := turn_run (W := W) (bits := bits) (q₂ := q₂) H.pos w hv hq₁ he h2 h3
        obtain ⟨w1, w2⟩ := hw
        rw [t1]
        refine right_both (right_bump (N := 2 * max n xs.length) fun d hd => ?_) (right_edit.2 w2)
        rw [t2] at w1
        exact w1 d (List.mem_append_left _ hd)

/-- **Lists of any length, against every adversary that sees the answers.** `m` is the number of random bits that are at hand: `t + 1` builds with at most `β` each. -/
theorem grow_all (H : Grows W bits n ok p K T β δ P U Q R FU FQ) (hδ : 0 ≤ δ) {xs : Arr} (hv : Vals ok xs) {adv : Adv Edit} (hadv : ∀ seen, ListOk ok (adv seen)) {t m : ℕ} (hK : max n xs.length + t ≤ K) (hm : (t + 1) * β ≤ m) :
    let run := fun w => play (growV W bits n) freeW adv t ((growV W bits n).start w xs).val xs []; let ℓ := max n xs.length
    (t ≤ T → 1 - (t + 1) * δ ≤ prob (tapes m) fun w => AllRight freeW (run w)) ∧
      ∀ w ∈ tapes m, (((growV W bits n).start w xs).cost : ℝ) ≤ P ℓ + ((ℓ : ℕ) + (bits ℓ).cost + 2 * (bits ℓ).val + 4) ∧ Cheap p FU FQ (run w) := by
  intro run ℓ
  constructor
  · intro hT
    obtain ⟨h1, h2⟩ := ideal_facts freeW adv hadv t xs []
    have h3 := grow_right H hδ t (ideal freeW adv t xs []) h1.le xs hv h2 (by rw [h1]; exact hK) (by rw [h1]; exact hT) m (by rw [h1]; exact hm)
    rw [h1] at h3
    refine h3.trans (prob_up _ fun w h => ?_)
    change AllRight freeW (play (growV W bits n) freeW adv t _ xs [])
    rwa [play_ideal (growV W bits n) freeW adv t _ xs [] h]
  · intro w hw
    have len := mem_tapes.1 hw
    have hβ : β ≤ w.length := by rw [len]; exact le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) hm
    refine ⟨build_price H hv (by omega) hβ, ?_⟩
    change Cheap p FU FQ (play (growV W bits n) freeW adv t _ xs [])
    have l : ((play (growV W bits n) freeW adv t ((growV W bits n).start w xs).val xs []).map Done.op).length = t := by rw [List.length_map, length_play]
    rw [play_eq (growV W bits n) freeW adv]
    exact grow_cheap H t _ l.le w xs hv (play_ok (growV W bits n) freeW adv hadv t _ xs []) (by rw [l]; exact hK) (by rw [l, len]; exact hm)

end RangeLIS.PaperText.XGap
