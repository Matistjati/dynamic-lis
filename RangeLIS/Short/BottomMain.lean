import RangeLIS.Short.BottomSide
import RangeLIS.Short.BottomCost

/-!
# Bottom units, part 7: **`BottomOk`**

**Paper (short proof):** `sec:sizes`, `lem:units` (a), `lem:prices`: "A bottom unit has at most `2S` points … After each event all its legs are computed anew, for `≲ S`".
-/

set_option autoImplicit false

namespace RangeLIS.Short.Bottom

open RangeLIS.Curve hiding Place
open RangeLIS.Curve.Text (L pow_mono const_le six_le)
open RangeLIS.Curve.Ind (Truth Place)

variable {b : ℕ} {W : Truth} {r : Life}

/-- The points of a unit whose lifetime is not over. -/
theorem few (h : r.Right W) (hW : W.Ok b) (hq : (r.G.I.own W r.G.I.D₀ r.now).length ≤ r.G.N.S) {k : ℕ} (D : ℕ) (hD : D = r.date k ∨ D = r.saved k) : (ptsOf W r.G.I D).length ≤ r.G.Z.length + r.G.N.S := by
  have d := h.dates k
  have s := h.saved_le k
  have h1 : r.G.I.D₀ ≤ D ∧ D ≤ r.now := by rcases hD with rfl | rfl <;> [exact ⟨d.1.1, d.1.2⟩; exact ⟨s.1, s.2.trans d.1.2⟩]
  rw [← Clock.after_dated hW h1.1, ← h.list]
  refine (Clock.after_len _ _).trans (Nat.add_le_add_left ?_ _)
  rw [Curve.Ind.Comp.dated_length h1.1]
  rw [Place.own_split h1.1 h1.2, List.length_append] at hq
  omega

theorem play_none (hs : r.G.src = []) : ∀ k, r.splay bottom k = none
  | 0 => by change (birthT r.G).val = _; unfold birthT; rw [hs]; rfl
  | k + 1 => by
    unfold Life.splay
    split
    · rename_i c _
      rw [play_none hs k]; obtain ⟨D, c⟩ := c; cases c <;> rfl
    · exact play_none hs k

/-- The price of a command is that of `actT`. -/
theorem price_act {k D : ℕ} {c : Cmd} (e : r.cs[k]? = some (D, c)) : r.sprice bottom k = (actT (r.splay bottom k) c).cost := by unfold Life.sprice; rw [e]; rfl
theorem act_event (s : BSt) (v : PaperText.Below.Ev) : (actT (some s) (.event v)).cost = (s.event v).cost := by simp only [actT, Steps.cost_bind, Steps.cost_pure, Nat.add_zero]
theorem act_renew (s : BSt) : (actT (some s) .renew).cost = 0 := rfl
theorem act_finish (s : BSt) : (actT (some s) .finish).cost = 0 := rfl

theorem bottom_ok : BottomOk bottom := by
  intro b
  obtain ⟨a₁, h₁⟩ := state_good (b := b)
  obtain ⟨a₂, h₂⟩ := birth_cost (b := b)
  obtain ⟨a₃, h₃⟩ := event_cost (b := b)
  refine ⟨2 * a₁ + 1, 2 * (a₁ + a₂ + a₃) + 2, fun n H K hn hK => ?_⟩
  have six := six_le n
  -- the numbers
  have num : ∀ {W : Truth} {r : Life}, r.Ok W ⟨b, n, H⟩ → (r.G.Z.length ≤ 2 * r.G.N.S ∧ r.G.x = 1 ∧ r.Quota W) → (r.G.I.own W r.G.I.D₀ r.now).length ≤ r.G.N.S ∧ r.G.N.S ≤ n ∧ r.G.src.length ≤ r.G.N.S := by
    rintro W r hr ⟨-, x1, q⟩
    have z := hr.nums.2
    have e : 16 ≤ r.G.N.g := z.g16
    refine ⟨?_, ?_, ?_⟩
    · unfold Life.Quota lifetime at q
      rw [x1, Nat.mul_one] at q
      exact q.trans (Nat.div_le_self _ _)
    · have := z.root; change r.G.N.S ^ 2 ≤ n at this; nlinarith
    · have := hr.right.few; nlinarith
  have fits : ∀ {W : Truth} {r : Life}, r.Ok W ⟨b, n, H⟩ → (r.G.Z.length ≤ 2 * r.G.N.S ∧ r.G.x = 1 ∧ r.Quota W) → r.G.src ≠ [] → ∀ k, Fits W r.G (r.saved k) (r.date k) (3 * r.G.N.S) := fun {W r} hr hP hs k => by
    obtain ⟨n1, n2, n3⟩ := num hr hP
    have w := hr.right
    exact ⟨w.place, w.seed, w.srcs, hs, (w.saved_le k).2, (few w hr.truth n1 (k := k) _ (Or.inr rfl)).trans (by omega), (few w hr.truth n1 (k := k) _ (Or.inl rfl)).trans (by omega)⟩
  have P : ∀ a, a ≤ a₁ + a₂ + a₃ → 36 * L (12 * n) ^ a ≤ K := fun a ha => by
    refine le_trans ?_ hK
    rw [pow_add]
    calc 36 * L (12 * n) ^ a ≤ (L n) ^ 2 * L n ^ (2 * a) := Nat.mul_le_mul (by nlinarith) (L_twelve n a)
      _ ≤ (L n) ^ 2 * L n ^ (2 * (a₁ + a₂ + a₃)) := Nat.mul_le_mul_left _ (pow_mono _ (by omega))
      _ = _ := Nat.mul_comm _ _
  have K1 : 1 ≤ K := (L_one n _).trans hK
  refine ⟨fun W r hr hP => ?_, fun W r hr hP k hk => ?_, fun W r hr hP k hk => ?_⟩
  · -- the birth
    by_cases hs : r.G.src = []
    · have : (bottom.birth r.G).cost = 0 := by change (birthT r.G).cost = 0; unfold birthT; rw [hs]; rfl
      rw [this]; exact Nat.zero_le _
    · have f := fits hr hP hs 0
      rw [Life.saved_zero, Life.date_zero] at f
      have := h₂ hr.truth f hr.right.list
      rw [show W.n = n from hr.size] at this
      exact this.trans (Nat.mul_le_mul_right _ (by have := P a₂ (by omega); omega))
  · -- the events
    by_cases hs : r.G.src = []
    · have : ∀ i ∈ Finset.range k, r.sprice bottom i = 0 := fun i _ => by
        unfold Life.sprice
        split
        · rename_i c _
          rw [play_none hs i]; obtain ⟨D, c⟩ := c; cases c <;> rfl
        · rfl
      rw [Finset.sum_eq_zero this]; exact Nat.zero_le _
    · obtain ⟨n1, n2, n3⟩ := num hr hP
      have w := hr.right
      have p := paid (f := r.sprice bottom) (C := L (12 * n) ^ a₃ * (5 * r.G.N.S)) w (fun i D v e => ?_) (fun i D e => ?_) (fun i D e => ?_) k hk
      · have := P a₃ (by omega)
        unfold runB
        simp only [Nat.mul_zero, Nat.add_zero]
        have h5 : 36 * L (12 * n) ^ a₃ * (r.events k * r.G.N.S) ≤ K * (r.events k * r.G.N.S) := Nat.mul_le_mul_right _ this
        have h6 : 2 * (L (12 * n) ^ a₃ * (5 * r.G.N.S)) * r.events k = 10 * (L (12 * n) ^ a₃ * (r.events k * r.G.N.S)) := by ring
        have h7 : 36 * L (12 * n) ^ a₃ * (r.events k * r.G.N.S) = 36 * (L (12 * n) ^ a₃ * (r.events k * r.G.N.S)) := by ring
        omega
      · have hi : i < r.cs.length := (List.getElem?_eq_some_iff.1 e).1
        have f := fits hr hP hs (i + 1)
        have f0 := fits hr hP hs i
        rw [Life.saved_succ e, Life.date_succ e] at f
        have := h₃ (t := r.date i) (v := v) hr.truth f (by rw [show W.n = n from hr.size]; change 3 * r.G.N.S ≤ 4 * n; omega) f0.few.2 (pts_event w hr.truth e)
        rw [show W.n = n from hr.size] at this
        rw [price_act e, play_state w hr.truth hs i hi.le, act_event]
        have h16 : 32 ≤ r.G.N.S := by
          have g : 16 ≤ r.G.N.g := hr.nums.2.g16
          have l := List.length_pos_iff.2 hs
          have := w.few; nlinarith
        exact this.trans (Nat.mul_le_mul_left _ (by omega))
      · have hi : i < r.cs.length := (List.getElem?_eq_some_iff.1 e).1
        rw [price_act e, play_state w hr.truth hs i hi.le, act_renew]
      · have hi : i < r.cs.length := (List.getElem?_eq_some_iff.1 e).1
        rw [price_act e, play_state w hr.truth hs i hi.le, act_finish]; exact Nat.zero_le _
  · -- the helper
    intro e
    have w := hr.right
    have hω : 2 * L (12 * n) ^ a₁ ≤ L n ^ (2 * a₁ + 1) := by
      rw [pow_succ, Nat.mul_comm]; exact Nat.mul_le_mul (L_twelve n a₁) (by omega)
    have o := L_one (12 * n) a₁
    have PK := P a₁ (by omega)
    by_cases hs : r.G.src = []
    · have q : bottom.side (r.splay bottom k) = idleSide := by rw [play_none hs k]; rfl
      rw [q]
      refine idle_good (fun i z f => ?_) (legs_path hr.truth w.place w.srcs (w.saved_le k).2).near (by split_ifs <;> omega)
      have := (feas_full.1 f).1; rw [hs] at this; simp only [List.length_nil, Nat.cast_zero] at this; omega
    · obtain ⟨n1, n2, n3⟩ := num hr hP
      have q : bottom.side (r.splay bottom k) = (stateAt W r.G (r.saved k) (r.date k)).side := by rw [play_state w hr.truth hs k hk]; rfl
      have := h₁ (r.fin k) hr.truth (fits hr hP hs k) (by rw [show W.n = n from hr.size]; change 3 * r.G.N.S ≤ 4 * n; omega)
      rw [show W.n = n from hr.size] at this
      rw [q]
      refine this.mono (by omega) ?_ ?_ ?_
      · split_ifs <;> omega
      · refine Nat.mul_le_mul_right _ ?_
        split_ifs <;> omega
      · refine Nat.mul_le_mul_right _ ?_
        split_ifs
        · omega
        · have : K * 1 ≤ K * K := Nat.mul_le_mul_left _ K1
          omega

end RangeLIS.Short.Bottom
