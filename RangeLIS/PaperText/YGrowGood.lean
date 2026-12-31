import RangeLIS.PaperText.YGrowRun

/-!
# Lists of any length: good outcomes

* `Fine`: what `thm_cube_list` and `thm_space_list` say about the structure for at most `N` places, for one outcome of its random bits.
* `GoodRun`: what we want of the whole program, operation by operation: the report is right; an operation that only assigns to a place or empties it keeps the bound `FU m`, for the number `m` of places before it; the insertions and deletions together take at most the sum of their bounds; the size `ℓ` fits to `m`.
* **`epoch`**: a fine structure gives a good run until the next build, this operation included. The insertions and deletions since the last build pay for the next one: `R ℓ` each.
* `GoodRun.append`: good runs in parts.

`J₁` and `J₂` are any properties of the states between the operations, and of a state with an operation: later the memory.
-/

set_option linter.style.longLine false

open Finset

namespace RangeLIS.PaperText.Cube.GrowList

open RangeLIS.PaperText Steps RangeLIS.Gap
open RangeLIS.PaperText.XGap (Edit Holds Near)
open RangeLIS.PaperText.Cube.GapList (isSet EditOk IsAdvL listAt runS editS ed ct movesTo runS_holds)

/-- **The structure for at most `N` places** is right and fast for `t` operations, for the random bits `u`: preprocessing takes at most `P` steps, operations at most `X`, insertions and deletions on average. -/
structure Fine (F : Fam) (U N : ℕ) (J₁ : F.Mem N → GapSt × F.St N → Prop) (J₂ : F.Mem N → GapSt × F.St N → Edit → Prop) (P X : ℝ) (xs : List (Option ℤ)) (adv : List ℕ → Edit) (t : ℕ) (u : Fin (F.need N) → Fin 2) : Prop where
  rep : let r := (runS U (F.step N (F.start N u xs).val.1) (F.start N u xs).val.2 adv t).val.2
    r.length = t ∧ ∀ i < t, r[i]? = some (lis (vals (listAt N xs adv r (i+1))))
  start : ((F.start N u xs).cost : ℝ) ≤ P
  set : ∀ i < t, isSet (ed U (F.step N (F.start N u xs).val.1) (F.start N u xs).val.2 adv i) → (ct U (F.step N (F.start N u xs).val.1) (F.start N u xs).val.2 adv i : ℝ) ≤ X
  sum : ∀ t' ≤ t, ((∑ i ∈ movesTo U (F.step N (F.start N u xs).val.1) (F.start N u xs).val.2 adv t', ct U (F.step N (F.start N u xs).val.1) (F.start N u xs).val.2 adv i : ℕ) : ℝ) ≤
    #(movesTo U (F.step N (F.start N u xs).val.1) (F.start N u xs).val.2 adv t') * X
  st : ∀ i ≤ t, J₁ (F.start N u xs).val.1 (runS U (F.step N (F.start N u xs).val.1) (F.start N u xs).val.2 adv i).val.1
  op : ∀ i < t, J₂ (F.start N u xs).val.1 (runS U (F.step N (F.start N u xs).val.1) (F.start N u xs).val.2 adv i).val.1 (ed U (F.step N (F.start N u xs).val.1) (F.start N u xs).val.2 adv i)

section
variable (F : Fam) (U n : ℕ) (J₁ : (N : ℕ) → F.Mem N → GapSt × F.St N → Prop) (J₂ : (N : ℕ) → F.Mem N → GapSt × F.St N → Edit → Prop) (R FU : ℕ → ℝ)

/-- A state fits to a list of `m` places. -/
def Fits (m : ℕ) (σ : GrowSt F) : Prop := Near n σ.size m ∧ J₁ (2 * σ.size) σ.mem (σ.lay, σ.st)

/-- **The first `t` operations** from the state `σ0` for the list `xs`. -/
structure GoodRun (σ0 : GrowSt F) (xs : List (Option ℤ)) (adv : List ℕ → Edit) (t : ℕ) : Prop where
  rep : ∀ i < t, (growS F U n (ged F U n σ0 adv i) (gst F U n σ0 adv i)).val.2 = lis (vals (gls F U n σ0 xs adv (i+1)))
  set : ∀ i < t, isSet (ged F U n σ0 adv i) → (gct F U n σ0 adv i : ℝ) ≤ FU (gls F U n σ0 xs adv i).length
  sum : ∀ t' ≤ t, ∑ i ∈ range t', (if isSet (ged F U n σ0 adv i) then 0 else (gct F U n σ0 adv i : ℝ)) ≤ ∑ i ∈ range t', if isSet (ged F U n σ0 adv i) then 0 else FU (gls F U n σ0 xs adv i).length
  fits : ∀ i < t, Fits F n J₁ (gls F U n σ0 xs adv i).length (gst F U n σ0 adv i)
  op : ∀ i < t, J₂ (2 * (gst F U n σ0 adv i).size) (gst F U n σ0 adv i).mem ((gst F U n σ0 adv i).lay, (gst F U n σ0 adv i).st) (ged F U n σ0 adv i) ∧
    (gtn F U n σ0 adv i : ℝ) ≤ (((gst F U n σ0 adv i).size / 2 + 1 : ℕ) : ℝ) * R (gst F U n σ0 adv i).size
end

variable {F : Fam} {U n : ℕ} {J₁ : (N : ℕ) → F.Mem N → GapSt × F.St N → Prop} {J₂ : (N : ℕ) → F.Mem N → GapSt × F.St N → Edit → Prop} {R FU : ℕ → ℝ}

/-- **Good runs in parts.** -/
theorem GoodRun.append {σ0 : GrowSt F} {xs : List (Option ℤ)} {adv : List ℕ → Edit} {a b : ℕ} (h : GoodRun F U n J₁ J₂ R FU σ0 xs adv a)
    (h' : GoodRun F U n J₁ J₂ R FU (gst F U n σ0 adv a) (gls F U n σ0 xs adv a) (later F U n σ0 adv a) b) : GoodRun F U n J₁ J₂ R FU σ0 xs adv (a + b) := by
  have sp : ∀ {p : ℕ → Prop}, (∀ i < a, p i) → (∀ j < b, p (a + j)) → ∀ i < a + b, p i := fun h1 h2 i hi => by
    rcases Nat.lt_or_ge i a with g | g
    · exact h1 i g
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le g
      exact h2 j (by omega)
  refine ⟨sp h.rep fun j hj => ?_, sp h.set fun j hj => ?_, fun t' ht => ?_, sp h.fits fun j hj => ?_, sp h.op fun j hj => ?_⟩
  · rw [ged_add, (run_add F U n σ0 adv a j).1, Nat.add_assoc, gls_add]; exact h'.rep j hj
  · rw [ged_add, gct_add, gls_add]; exact h'.set j hj
  · rcases Nat.le_total t' a with g | g
    · exact h.sum t' g
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le g
      rw [sum_range_add, sum_range_add]
      refine add_le_add (h.sum a le_rfl) ?_
      have := h'.sum j (by omega)
      simp only [ged_add, gct_add, gls_add]
      exact this
  · rw [(run_add F U n σ0 adv a j).1, gls_add]; exact h'.fits j hj
  · rw [ged_add, gtn_add, (run_add F U n σ0 adv a j).1]; exact h'.op j hj

/-! ## Until the next build -/

theorem runS_take {σ : Type} {B : ℕ × ℤ → σ → Steps (σ × ℕ)} (S0 : GapSt × σ) (adv : List ℕ → Edit) : ∀ i, (runS U B S0 adv i).val.2.length = i ∧ ∀ t, i ≤ t → (runS U B S0 adv t).val.2.take i = (runS U B S0 adv i).val.2 := by
  have len : ∀ i, (runS U B S0 adv i).val.2.length = i := fun i => by
    induction i with
    | zero => rfl
    | succ i ih => rw [runS]; simp only [val_bind, val_pure, List.length_append, ih]; rfl
  refine fun i => ⟨len i, Nat.le_induction (List.take_of_length_le (len i).le) fun t h ih => ?_⟩
  rw [runS]; simp only [val_bind, val_pure]
  rw [List.take_append_of_le_length (by rw [len]; exact h), ih]

/-- The report number `i`. -/
theorem fine_rep {N : ℕ} {σ : Type} {B : ℕ × ℤ → σ → Steps (σ × ℕ)} {S0 : GapSt × σ} {xs : List (Option ℤ)} {adv : List ℕ → Edit} {t : ℕ}
    (h : ∀ i < t, (runS U B S0 adv t).val.2[i]? = some (lis (vals (listAt N xs adv (runS U B S0 adv t).val.2 (i+1))))) {i : ℕ} (hi : i < t) :
    (editS U B (ed U B S0 adv i) (runS U B S0 adv i).val.1).val.2 = lis (vals (listAt N xs adv (runS U B S0 adv (i+1)).val.2 (i+1))) := by
  have h1 := h i hi
  have h2 := (runS_take (U := U) (B := B) S0 adv (i+1)).2 t hi
  have h3 : (runS U B S0 adv t).val.2[i]? = (runS U B S0 adv (i+1)).val.2[i]? := by rw [← h2, List.getElem?_take_of_lt (Nat.lt_succ_self i)]
  have h4 : (runS U B S0 adv (i+1)).val.2 = (runS U B S0 adv i).val.2 ++ [(editS U B (ed U B S0 adv i) (runS U B S0 adv i).val.1).val.2] := by rw [runS]; rfl
  have h5 := (runS_take (U := U) (B := B) S0 adv i).1
  rw [h3, listAt_congr (r' := (runS U B S0 adv (i+1)).val.2) (i+1) (h2.trans (List.take_of_length_le (runS_take S0 adv (i+1)).1.le).symm)] at h1
  nth_rewrite 1 [h4] at h1
  rw [List.getElem?_append_right h5.le, h5, Nat.sub_self] at h1
  exact Option.some.inj h1

section epoch
variable {w : Bits} {xs : List (Option ℤ)} {adv : List ℕ → Edit} {P X : ℕ → ℝ} {t : ℕ}

/-- The reports and the list of `epoch`: they do not depend on the random bits after the first ones. -/
theorem epoch_list (hn : 1 ≤ n) (hx : ∀ v, some v ∈ xs → |v| ≤ (U : ℤ)) (ha : IsAdvL U adv) (lay : Holds (2 * max n xs.length) xs (F.start (2 * max n xs.length) (fun i => w i) xs).val.2.1)
    {a : ℕ} (hk : ∀ i < a, #(movesTo U (F.step _ (F.start (2 * max n xs.length) (fun i => w i) xs).val.1) (F.start (2 * max n xs.length) (fun i => w i) xs).val.2 adv i) ≤ max n xs.length / 2) :
    grp F U n (buildS F n w xs).val adv a = (runS U (F.step _ (F.start (2 * max n xs.length) (fun i => w i) xs).val.1) (F.start (2 * max n xs.length) (fun i => w i) xs).val.2 adv a).val.2 ∧
      (gls F U n (buildS F n w xs).val xs adv a).length ≤ 2 * max n xs.length ∧ (gls F U n (buildS F n w xs).val xs adv a).length ≤ xs.length + a := by
  rw [(build_facts w xs).1]
  have l1 : xs.length ≤ max n xs.length := le_max_right _ _
  have l2 : n ≤ max n xs.length := le_max_left _ _
  rcases Nat.eq_zero_or_pos a with rfl | h0
  · exact ⟨rfl, by change xs.length ≤ _; omega, le_rfl⟩
  obtain ⟨i, rfl⟩ : ∃ i, a = i + 1 := ⟨a - 1, by omega⟩
  have hi := hk i (Nat.lt_succ_self i)
  have ka := (card_filter_le (range i) fun i' => ¬ isSet (ed U (F.step _ (F.start (2 * max n xs.length) (fun i => w i) xs).val.1) (F.start (2 * max n xs.length) (fun i => w i) xs).val.2 adv i')).trans (card_range i).le
  have room : xs.length + max n xs.length / 2 + 1 ≤ 2 * max n xs.length := by omega
  have N := quiet_next (n := n) (v := fun i => w (i + F.need (2 * max n xs.length))) lay hx ha (by omega) room hi (quiet lay hx ha (by omega) room i hi)
  have h1 := N.up
  refine ⟨N.rp, ?_, ?_⟩
  · refine h1.trans ?_
    split_ifs <;> omega
  · refine h1.trans ?_
    unfold movesTo
    split_ifs <;> omega

/-- **A fine structure until the next build**: `a` operations, before the last of which at most `⌊ℓ/2⌋` insertions and deletions were done. If there are more after it, then it is the one that builds. -/
theorem epoch (hn : 1 ≤ n) (hx : ∀ v, some v ∈ xs → |v| ≤ (U : ℤ)) (ha : IsAdvL U adv) (hR : ∀ ℓ, 0 ≤ R ℓ) (hU : ∀ ℓ m, Near n ℓ m → X ℓ + 1 + R ℓ ≤ FU m)
    (lay : Holds (2 * max n xs.length) xs (F.start (2 * max n xs.length) (fun i => w i) xs).val.2.1) (h : Fine F U (2 * max n xs.length) (J₁ _) (J₂ _) (P (max n xs.length)) (X (max n xs.length)) xs adv t fun i => w i)
    {a : ℕ} (hat : a ≤ t) (hk : ∀ i < a, #(movesTo U (F.step _ (F.start (2 * max n xs.length) (fun i => w i) xs).val.1) (F.start (2 * max n xs.length) (fun i => w i) xs).val.2 adv i) ≤ max n xs.length / 2)
    (hb : max n xs.length / 2 < #(movesTo U (F.step _ (F.start (2 * max n xs.length) (fun i => w i) xs).val.1) (F.start (2 * max n xs.length) (fun i => w i) xs).val.2 adv a) →
      ((120 * max n xs.length + (buildS F n (fun i => w (i + F.need (2 * max n xs.length))) (gls F U n (buildS F n w xs).val xs adv a)).cost : ℕ) : ℝ) ≤ ((max n xs.length / 2 + 1 : ℕ) : ℝ) * R (max n xs.length)) :
    GoodRun F U n J₁ J₂ R FU (buildS F n w xs).val xs adv a ∧
      (#(movesTo U (F.step _ (F.start (2 * max n xs.length) (fun i => w i) xs).val.1) (F.start (2 * max n xs.length) (fun i => w i) xs).val.2 adv a) ≤ max n xs.length / 2 →
        Fits F n J₁ (gls F U n (buildS F n w xs).val xs adv a).length (gst F U n (buildS F n w xs).val adv a)) ∧
      (max n xs.length / 2 < #(movesTo U (F.step _ (F.start (2 * max n xs.length) (fun i => w i) xs).val.1) (F.start (2 * max n xs.length) (fun i => w i) xs).val.2 adv a) →
        gst F U n (buildS F n w xs).val adv a = (buildS F n (fun i => w (i + F.need (2 * max n xs.length))) (gls F U n (buildS F n w xs).val xs adv a)).val) := by
  obtain ⟨⟨-, f1⟩, -, f3, f4, f5, f6⟩ := h
  rw [(build_facts w xs).1] at hb ⊢
  have l1 : xs.length ≤ max n xs.length := le_max_right _ _
  have l2 : n ≤ max n xs.length := le_max_left _ _
  have room : xs.length + max n xs.length / 2 + 1 ≤ 2 * max n xs.length := by omega
  generalize hv : (fun i => w (i + F.need (2 * max n xs.length)) : Bits) = v at *
  generalize hS : (F.start (2 * max n xs.length) (fun i => w i) xs).val = S at *
  obtain ⟨x, G0, T0⟩ := S
  dsimp only at *
  have near : ∀ {k m : ℕ}, k ≤ max n xs.length / 2 → xs.length ≤ m + k → Near n (max n xs.length) m := fun h1 h2 => near_of h1 h2
  generalize hℓ : max n xs.length = ℓ at *
  have Q : ∀ i < a, Quiet U n x G0 T0 v xs adv (ℓ / 2) i #(movesTo U (F.step (2 * ℓ) x) (G0, T0) adv i) := fun i hi => quiet lay hx ha (by omega) room i (hk i hi)
  have N : ∀ i < a, Next U n x G0 T0 v xs adv (ℓ / 2) i #(movesTo U (F.step (2 * ℓ) x) (G0, T0) adv i) := fun i hi => quiet_next lay hx ha (by omega) room (hk i hi) (Q i hi)
  have fit : ∀ i ≤ a, #(movesTo U (F.step (2 * ℓ) x) (G0, T0) adv i) ≤ ℓ / 2 → Fits F n J₁ (gls F U n ⟨ℓ, ℓ / 2, x, G0, T0, v⟩ xs adv i).length (gst F U n ⟨ℓ, ℓ / 2, x, G0, T0, v⟩ adv i) := fun i hi hq => by
    obtain ⟨q1, -, -, -, q5⟩ := quiet (n := n) (v := v) lay hx ha (by omega : 1 ≤ ℓ) room i hq
    rw [q1]
    exact ⟨near hq q5, f5 i (hi.trans hat)⟩
  have Y0 : 0 ≤ ((ℓ / 2 + 1 : ℕ) : ℝ) * R ℓ := mul_nonneg (Nat.cast_nonneg _) (hR ℓ)
  -- the steps of a build
  have tn : ∀ i < a, (isSet (ed U (F.step (2 * ℓ) x) (G0, T0) adv i) ∨ #(movesTo U (F.step (2 * ℓ) x) (G0, T0) adv i) + 1 ≤ ℓ / 2 → gtn F U n ⟨ℓ, ℓ / 2, x, G0, T0, v⟩ adv i = 0) ∧
      (gtn F U n ⟨ℓ, ℓ / 2, x, G0, T0, v⟩ adv i : ℝ) ≤ ((ℓ / 2 + 1 : ℕ) : ℝ) * R ℓ := fun i hi => by
    refine ⟨fun g => ((N i hi).calm g).1, ?_⟩
    by_cases g : isSet (ed U (F.step (2 * ℓ) x) (G0, T0) adv i) ∨ #(movesTo U (F.step (2 * ℓ) x) (G0, T0) adv i) + 1 ≤ ℓ / 2
    · rw [((N i hi).calm g).1, Nat.cast_zero]; exact Y0
    · obtain ⟨g1, g2⟩ := not_or.1 g
      have mk := moves_succ (U := U) (B := F.step (2 * ℓ) x) (G0, T0) adv i
      rw [if_neg g1] at mk
      have ia : i + 1 = a := by
        by_contra c
        have := hk (i+1) (by omega)
        omega
      obtain ⟨-, t2⟩ := (N i hi).turn g1 (by have := hk i hi; omega)
      rw [ia] at t2 mk
      exact (Nat.cast_le.2 t2).trans (hb (by omega))
  -- the sums
  have s1 : ∀ t' ≤ a, ∑ i ∈ range t', (if isSet (ged F U n ⟨ℓ, ℓ / 2, x, G0, T0, v⟩ adv i) then 0 else (gct F U n ⟨ℓ, ℓ / 2, x, G0, T0, v⟩ adv i : ℝ)) ≤
      ((∑ i ∈ movesTo U (F.step (2 * ℓ) x) (G0, T0) adv t', ct U (F.step (2 * ℓ) x) (G0, T0) adv i : ℕ) : ℝ) + #(movesTo U (F.step (2 * ℓ) x) (G0, T0) adv t') +
        if #(movesTo U (F.step (2 * ℓ) x) (G0, T0) adv t') ≤ ℓ / 2 then 0 else ((ℓ / 2 + 1 : ℕ) : ℝ) * R ℓ := by
    intro t'
    induction t' with
    | zero => intro _; simp [movesTo]
    | succ t' ih =>
      intro ht
      have ih := ih (by omega)
      have mk := moves_succ (U := U) (B := F.step (2 * ℓ) x) (G0, T0) adv t'
      rw [if_pos (hk t' ht)] at ih
      rw [sum_range_succ, (N t' ht).op]
      by_cases g : isSet (ed U (F.step (2 * ℓ) x) (G0, T0) adv t')
      · have e : movesTo U (F.step (2 * ℓ) x) (G0, T0) adv (t'+1) = movesTo U (F.step (2 * ℓ) x) (G0, T0) adv t' := by
          unfold movesTo; rw [range_add_one, filter_insert, if_neg (not_not.2 g)]
        rw [if_pos g, e, if_pos (hk t' ht), add_zero]; exact ih
      · have e : ∑ i ∈ movesTo U (F.step (2 * ℓ) x) (G0, T0) adv (t'+1), ct U (F.step (2 * ℓ) x) (G0, T0) adv i = ct U (F.step (2 * ℓ) x) (G0, T0) adv t' + ∑ i ∈ movesTo U (F.step (2 * ℓ) x) (G0, T0) adv t', ct U (F.step (2 * ℓ) x) (G0, T0) adv i := by
          unfold movesTo; rw [range_add_one, filter_insert, if_pos g, sum_insert (by simp)]
        rw [if_neg g] at mk
        rw [if_neg g, e, (N t' ht).time, mk]
        obtain ⟨t1, t2⟩ := tn t' ht
        split_ifs with c
        · rw [t1 (Or.inr c)]; push_cast at ih ⊢; linarith
        · push_cast at ih t2 ⊢; linarith
  have s2 : ∀ t' ≤ a, (#(movesTo U (F.step (2 * ℓ) x) (G0, T0) adv t') : ℝ) * (X ℓ + 1 + R ℓ) ≤ ∑ i ∈ range t', if isSet (ged F U n ⟨ℓ, ℓ / 2, x, G0, T0, v⟩ adv i) then 0 else FU (gls F U n ⟨ℓ, ℓ / 2, x, G0, T0, v⟩ xs adv i).length := by
    intro t' ht
    rw [movesTo, card_filter, Nat.cast_sum, sum_mul]
    refine sum_le_sum fun i hi => ?_
    have hi := (mem_range.1 hi).trans_le ht
    rw [(N i hi).op]
    by_cases g : isSet (ed U (F.step (2 * ℓ) x) (G0, T0) adv i)
    · rw [if_pos g, if_neg (not_not.2 g), Nat.cast_zero, zero_mul]
    · rw [if_neg g, if_pos g, Nat.cast_one, one_mul]
      exact hU _ _ (near (hk i hi) (Q i hi).lo)
  refine ⟨⟨fun i hi => ?_, fun i hi hs => ?_, fun t' ht => (s1 t' ht).trans (le_trans ?_ (s2 t' ht)), fun i hi => fit i hi.le (hk i hi), fun i hi => ?_⟩, fit a le_rfl, fun hc => ?_⟩
  · rw [(N i hi).out, (N i hi).ls]; exact fine_rep f1 (hi.trans_le hat)
  · rw [(N i hi).op] at hs
    have h1 := f3 i (hi.trans_le hat) hs
    have h2 := hU ℓ _ (near (hk i hi) (Q i hi).lo)
    have h3 := hR ℓ
    rw [(N i hi).time, ((N i hi).calm (Or.inl hs)).1]
    push_cast; linarith
  · have h1 := f4 t' (ht.trans hat)
    have h2 := hR ℓ
    split_ifs with c
    · have := mul_nonneg (Nat.cast_nonneg (α := ℝ) #(movesTo U (F.step (2 * ℓ) x) (G0, T0) adv t')) h2
      linarith
    · have : ((ℓ / 2 + 1 : ℕ) : ℝ) * R ℓ ≤ (#(movesTo U (F.step (2 * ℓ) x) (G0, T0) adv t') : ℝ) * R ℓ := mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) h2
      linarith
  · rw [(N i hi).op, (Q i hi).st]
    exact ⟨f6 i (hi.trans_le hat), (tn i hi).2⟩
  · rcases Nat.eq_zero_or_pos a with rfl | h0
    · have : #(movesTo U (F.step (2 * ℓ) x) (G0, T0) adv 0) = 0 := rfl
      omega
    · obtain ⟨i, rfl⟩ : ∃ i, a = i + 1 := ⟨a - 1, by omega⟩
      have mk := moves_succ (U := U) (B := F.step (2 * ℓ) x) (G0, T0) adv i
      have := hk i (Nat.lt_succ_self i)
      have g : ¬ isSet (ed U (F.step (2 * ℓ) x) (G0, T0) adv i) := fun g => by rw [if_pos g] at mk; omega
      rw [if_neg g] at mk
      exact ((N i (Nat.lt_succ_self i)).turn g (by omega)).1

end epoch

end RangeLIS.PaperText.Cube.GrowList
