import RangeLIS.Short.CalcItem

/-!
# Short proof, thm:calc: boxes from west to east, and the flags

**Paper:** `sec:calc-helper`, "*Boxes*": "A box whose names do not all have the same first cut is flagged; there are at most `t` of them, since the list is ordered. … As soon as a box is refused, it is flagged and goes no further.  So group `f` adds `≲ k + Σ P_c`, and the sum over the groups is `≲ t k + Σ_c C_c`."

`lostAt`: `1` for a box that has a profile at the cut and no constant.  `step_spec`: one group adds the boxes refused by its program, those flagged by the starting helper, and at most one box over the first cut of the names (`mixed_one`).
-/

set_option autoImplicit false

namespace RangeLIS.Short.Calcul

open RangeLIS.Steps
open RangeLIS.Curve (Screen Box Ordered)
open RangeLIS.Curve.Ind (Truth Place)
open RangeLIS.Curve.Text (L)
open Grp (zipT optT there Opt zipT_spec)

section
variable {τ : Type} {b n ω κ cφ cρ : ℕ} {C : Calc} {W : Truth} {K : Desk τ} {X : Parts} {u D : ℕ} {src : ℕ → List PaperText.Below.Pt} {T : Trio τ} {dep ψ : ℕ}

local notation "EE" => envOf T n C W K X u D dep

variable (C) in
/-- `1` if the box is present at the cut `c` and has no constant. -/
def lostAt (c : ℕ) (q : Item) (o : Option ℤ) : ℕ := if C.fst c ≤ q.B.r₁ ∧ o = none then 1 else 0

variable (C) in
/-- `1` if some of the names begin at the cut `c + 1` and some are older. -/
def mixed (c : ℕ) (q : Item) : ℕ := if q.B.r₁ < C.fst c ∧ C.fst c ≤ q.B.r₂ then 1 else 0

/-- "there are at most `t` of them, since the list is ordered" -/
theorem mixed_one {N : ℕ} {q : Fin N → Item} (H : Items n C W X D ψ q) (c : ℕ) : ∑ i, mixed C c (q i) ≤ 1 := by
  unfold mixed
  rw [Finset.sum_boole]
  refine Finset.card_le_one.2 fun i hi j hj => ?_
  obtain ⟨-, a1, a2⟩ := Finset.mem_filter.1 hi
  obtain ⟨-, b1, b2⟩ := Finset.mem_filter.1 hj
  rcases lt_trichotomy i j with h | h | h
  · have := (H.ord i j h).1; omega
  · exact h
  · have := (H.ord j i h).1; omega

variable {N M : ℕ} {q : Fin N → Item}

theorem evts_zero (A : At b n ω κ cφ cρ C W K X u D src) (c : ℕ) (hc : c < C.t) : C.fst (c + 1) ≤ C.fst c := A.calc_.suffix.1 c hc

/-- **One group for the boxes.** -/
theorem step_spec (A : At b n ω κ cφ cρ C W K X u D src) (hT : TrioOk n κ cφ cρ C W K X u D T M) (H : Items n C W X D ψ q) {c : ℕ} (hc : c < C.t) {s : Fin N → Option ℤ} (hs : ∀ i, Const C u D (q i) c (s i)) (hM : 1 ≤ M) :
    ∃ s' : Fin N → Option ℤ, (stepB EE c (List.ofFn q) (List.ofFn s)).val = List.ofFn s' ∧ (∀ i, Const C u D (q i) (c + 1) (s' i)) ∧
      ∑ i, lostAt C (c + 1) (q i) (s' i) ≤ ∑ i, lostAt C c (q i) (s i) + M * ((C.I.own W u D).length + cφ * C.evts W u D (c + 1)) + cφ * C.evts W u D (c + 1) + 1 ∧
      (stepB EE c (List.ofFn q) (List.ofFn s)).cost ≤ 11 * M * load κ cφ cρ C W u D N (c + 1) := by
  set g : Item → Option ℤ → Option Block := fun q o => match o, q.w₁.at_ c, q.w₂.at_ c with
    | some ξ, some r, some r' => some (⟨q.at_ EE (c + 1), r, r', ξ⟩ : Block)
    | _, _, _ => none with hg
  set U : Fin N → Option Block := fun i => g (q i) (s i) with hU
  have yes : ∀ i ξ, s i = some ξ → ∃ x, U i = some x ∧ x.B = (q i).box C (c + 1) ∧ x.Ok C W (X.group (c + 1)) D (c + 1) u ∧ C.fst c ≤ (q i).B.r₁ := fun i ξ e => by
    have hi := hs i
    rw [e] at hi
    obtain ⟨r, r', e1, e2, h⟩ := block_ok A (H.ok i) H.few hc hi
    exact ⟨_, by simp only [hU, hg, e, e1, e2]; rfl, rfl, h, (hi ξ rfl).1⟩
  have some_ : ∀ i x, U i = some x → x.B = (q i).box C (c + 1) ∧ x.Ok C W (X.group (c + 1)) D (c + 1) u ∧ C.fst c ≤ (q i).B.r₁ := fun i x h => by
    cases e : s i with
    | none => simp only [hU, hg, e] at h; cases h
    | some ξ => obtain ⟨x', h1, h2⟩ := yes i ξ e; rw [h] at h1; cases h1; exact h2
  have fc := A.calc_.suffix.1 c hc
  have ord : Ordered ((there (List.ofFn U)).map Block.B) := List.pairwise_map.2 (Grp.reduce_pairwise fun i j ij x hx y hy => by
    obtain ⟨e1, -, h1⟩ := some_ i x hx
    obtain ⟨e2, -, -⟩ := some_ j y hy
    rw [e1, e2]
    exact box_before A (H.ok i) (H.ok j) (H.ord i j ij) hc (fc.trans h1))
  have tl := Grp.reduce_length U
  obtain ⟨g1, g2, g3⟩ := hT.boxes (c + 1) (by omega) hc (there (List.ofFn U)) (fun x hx => by obtain ⟨i, e⟩ := Grp.reduce_mem hx; exact (some_ i x e).2.1) ord (tl.trans H.small)
  obtain ⟨v, v1, v2, v3, v4⟩ := opt_fn flag ⟨g1, g3, (flag_sum _).trans_le g2⟩
  obtain ⟨w, w1, w2, w3, w4, w5⟩ := open_spec (T := T) (K := K) (dep := dep) A H (c := c + 1) hc
  have z1 : (zipT g (List.ofFn q) (List.ofFn s)).val = List.ofFn U := by rw [(zipT_spec _ _ _).1, Grp.zipWith_ofFn]
  have z1' : (zipT g (List.ofFn q) (List.ofFn s)).cost ≤ N + 1 := by have := (zipT_spec g (List.ofFn q) (List.ofFn s)).2; rwa [List.length_ofFn] at this
  have v1' : (optT (T.boxes ((EE).station c)) (List.ofFn U)).val = List.ofFn v := v1
  have v3' : (optT (T.boxes ((EE).station c)) (List.ofFn U)).cost ≤ _ := v3
  obtain ⟨y1, y2⟩ := zipT_spec (fun (a : Option (Option ℤ)) b => a.join <|> b) (List.ofFn v) (List.ofFn fun i => (w i).join)
  rw [Grp.zipWith_ofFn] at y1
  rw [List.length_ofFn] at y2
  refine ⟨fun i => (v i).join <|> (w i).join, ?_, fun i ξ hξ => ?_, ?_, ?_⟩
  · unfold stepB
    simp only [val_bind]
    change (zipT _ (optT (T.boxes ((EE).station c)) (zipT g (List.ofFn q) (List.ofFn s)).val).val (openT EE (c + 1) (List.ofFn q)).val).val = _
    rw [z1, v1', w1]; exact y1
  · replace hξ : ξ ∈ ((v i).join <|> (w i).join) := hξ
    cases e : (v i).join with
    | none => rw [e] at hξ; exact w2 i ξ (by simpa using hξ)
    | some ξ' =>
      rw [e] at hξ
      have : ξ' = ξ := by simpa using hξ
      subst this
      rcases v2 i with ⟨e', -⟩ | ⟨x, o, e1, e2, h⟩
      · rw [e'] at e; cases e
      · obtain ⟨a1, -, a3⟩ := some_ i x e1
        rw [e2] at e
        refine ⟨fc.trans a3, fun p z hp => ?_⟩
        exact h ξ' (by simpa using e) p z (by rw [a1]; exact hp)
  · have pt : ∀ i, lostAt C (c + 1) (q i) ((v i).join <|> (w i).join) ≤ lostAt C c (q i) (s i) + (v i).elim 0 flag + (w i).elim 0 flag + mixed C c (q i) := fun i => by
      by_cases a : C.fst (c + 1) ≤ (q i).B.r₁ ∧ ((v i).join <|> (w i).join) = none
      · unfold lostAt
        rw [if_pos a]
        obtain ⟨a1, a2⟩ := a
        have jv : (v i).join = none := by cases h : (v i).join with | none => rfl | some x => rw [h] at a2; simp at a2
        have jw : (w i).join = none := by rw [jv] at a2; simpa using a2
        by_cases f1 : C.fst c ≤ (q i).B.r₁
        · cases e : s i with
          | none => rw [if_pos ⟨f1, rfl⟩]; omega
          | some ξ =>
            obtain ⟨x, h1, -⟩ := yes i ξ e
            rcases v2 i with ⟨-, h2⟩ | ⟨x', o, -, h2, -⟩
            · rw [h1] at h2; cases h2
            · rw [h2] at jv ⊢
              have : o = none := by simpa using jv
              subst this
              simp [flag]; omega
        · by_cases f2 : (q i).B.r₂ < C.fst c
          · have h := w3 i a1 (Or.inr f2)
            cases e : w i with
            | none => exact absurd e h
            | some o =>
              rw [e] at jw
              have : o = none := by simpa using jw
              subst this
              simp [flag]; omega
          · have : (q i).B.r₁ < C.fst c ∧ C.fst c ≤ (q i).B.r₂ := ⟨by omega, by omega⟩
            unfold mixed; rw [if_pos this]; omega
      · unfold lostAt; rw [if_neg a]; omega
    have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => pt i
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib] at h
    have m := mixed_one H c
    unfold sumO at v4 w5
    show ∑ i, lostAt C (c + 1) (q i) ((v i).join <|> (w i).join) ≤ _
    omega
  · unfold stepB
    simp only [val_bind, cost_bind]
    change (zipT g (List.ofFn q) (List.ofFn s)).cost + ((optT (T.boxes ((EE).station c)) (zipT g (List.ofFn q) (List.ofFn s)).val).cost + ((openT EE (c + 1) (List.ofFn q)).cost +
      (zipT _ (optT (T.boxes ((EE).station c)) (zipT g (List.ofFn q) (List.ofFn s)).val).val (openT EE (c + 1) (List.ofFn q)).val).cost)) ≤ _
    rw [z1, v1', w1]
    have hκ := A.size.2.2
    have ld : groupN κ cφ cρ (there (List.ofFn U)).length (C.I.own W u D).length (C.evts W u D (c + 1)) ≤ load κ cφ cρ C W u D N (c + 1) := by
      unfold groupN load bulk; exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _
    have ld1 : κ * (N + 1) + cρ * C.evts W u D (c + 1) ≤ load κ cφ cρ C W u D N (c + 1) := by unfold load bulk; exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _
    have ld2 : N + 1 ≤ κ * (N + 1) := Nat.le_mul_of_pos_left _ hκ
    have ld3 := Nat.mul_le_mul_left M ld
    set S := load κ cφ cρ C W u D N (c + 1)
    have ld4 : S ≤ M * S := Nat.le_mul_of_pos_left _ hM
    have e : 11 * M * S = 11 * (M * S) := by ring
    rw [e]; omega

/-- **The constants at all cuts.** -/
theorem const_spec (A : At b n ω κ cφ cρ C W K X u D src) (hT : TrioOk n κ cφ cρ C W K X u D T M) (H : Items n C W X D ψ q) (hM : 1 ≤ M) : ∀ c ≤ C.t,
    ∃ s : Fin N → Option ℤ, (constT EE (List.ofFn q) c).val = List.ofFn s ∧ (∀ i, Const C u D (q i) c (s i)) ∧
      ∑ i, lostAt C c (q i) (s i) ≤ c + c * (M * (C.I.own W u D).length) + 2 * M * cφ * ∑ g ∈ Finset.range (c + 1), C.evts W u D g ∧
      (constT EE (List.ofFn q) c).cost ≤ 11 * M * ∑ g ∈ Finset.range (c + 1), load κ cφ cρ C W u D N g := by
  intro c
  induction c with
  | zero =>
    intro hc
    obtain ⟨w, w1, w2, w3, w4, w5⟩ := open_spec (T := T) (K := K) (dep := dep) A H hc
    refine ⟨_, w1, w2, ?_, ?_⟩
    · rw [Finset.sum_range_one]
      refine le_trans (Finset.sum_le_sum fun i _ => (?_ : lostAt C 0 (q i) (w i).join ≤ (w i).elim 0 flag)) ?_
      · unfold lostAt
        split_ifs with a
        · cases e : w i with
          | none => exact absurd e (w3 i a.1 (Or.inl rfl))
          | some o =>
            have : o = none := by have := a.2; rw [e] at this; simpa using this
            subst this; simp [flag]
        · omega
      · refine le_trans w5 ?_
        have : cφ * C.evts W u D 0 ≤ (2 * M) * (cφ * C.evts W u D 0) := Nat.le_mul_of_pos_left _ (by omega)
        calc _ ≤ _ := this
          _ = 2 * M * cφ * C.evts W u D 0 := by ring
          _ ≤ _ := by omega
    · rw [Finset.sum_range_one]
      refine le_trans w4 ?_
      have ld1 : κ * (N + 1) + cρ * C.evts W u D 0 ≤ load κ cφ cρ C W u D N 0 := by unfold load bulk; exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _
      have ld2 : N + 1 ≤ κ * (N + 1) := Nat.le_mul_of_pos_left _ A.size.2.2
      set S := load κ cφ cρ C W u D N 0
      have ld4 : S ≤ M * S := Nat.le_mul_of_pos_left _ hM
      have e : 11 * M * S = 11 * (M * S) := by ring
      rw [e]; omega
  | succ c ih =>
    intro hc
    obtain ⟨s, s1, s2, s3, s4⟩ := ih (by omega)
    obtain ⟨s', t1, t2, t3, t4⟩ := step_spec (T := T) (dep := dep) A hT H (by omega) s2 hM
    refine ⟨s', ?_, t2, ?_, ?_⟩
    · unfold constT; simp only [val_bind]; rw [s1, t1]
    · rw [Finset.sum_range_succ]
      have e1 : 2 * M * cφ * (∑ g ∈ Finset.range (c + 1), C.evts W u D g + C.evts W u D (c + 1)) = 2 * M * cφ * ∑ g ∈ Finset.range (c + 1), C.evts W u D g + 2 * (M * (cφ * C.evts W u D (c + 1))) := by ring
      have e2 : (c + 1) * (M * (C.I.own W u D).length) = c * (M * (C.I.own W u D).length) + M * (C.I.own W u D).length := by ring
      have e3 : cφ * C.evts W u D (c + 1) ≤ M * (cφ * C.evts W u D (c + 1)) := Nat.le_mul_of_pos_left _ hM
      rw [Nat.mul_add] at t3
      omega
    · rw [Finset.sum_range_succ, Nat.mul_add]
      unfold constT; simp only [val_bind, cost_bind]; rw [s1]; omega

end

end RangeLIS.Short.Calcul
