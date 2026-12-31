import RangeLIS.PaperText.SweepCost

/-!
# Costs of a move, of an insertion, and of the start
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Sweep
open Steps Gap

variable {p : Par} {C τ : ℕ → ℕ}

theorem rankL_in {i : ℕ} : ∀ (l : List (T i)) (q : ℕ), (rankL l q).val.1 ≤ l.length ∧ ∀ y, l[(rankL l q).val.1]? = some y → (rankL l q).val.2 < cnt i y
  | [], q => by simp [rankL]
  | y :: l, q => by
    by_cases c : q < cnt i y
    · simp [rankL, cntS_val, c]
    · obtain ⟨a, b⟩ := rankL_in l (q - cnt i y)
      simp only [rankL, val_bind, cntS_val, if_neg c, val_pure, List.length_cons]
      exact ⟨by omega, fun w hw => b w (by simpa using hw)⟩

theorem atL_none {β γ : Type} (f : β → ℕ → Steps (β × γ)) (s : ℕ) (e : γ) : ∀ (l : List β) (off j : ℕ), l[j]? = none → (atL f s e off j l).val = (l, e) ∧ (atL f s e off j l).cost = l.length + 1
  | [], _, _, _ => by simp [atL]
  | y :: l, off, 0, h => by simp at h
  | y :: l, off, j + 1, h => by
    obtain ⟨a, b⟩ := atL_none f s e l (off + s) j (by simpa using h)
    simp [atL, a, b]; omega

theorem Fits.cnt_le {x : T 0} (h : Fits p 0 x) : cnt 0 x ≤ p.P := h

/-- Taking away or replacing: it is enough that the pages are not too long. -/
theorem sub_cost (o : Option ℤ) : ∀ {i : ℕ} {x : T i} {q : ℕ}, i ≤ p.h → Fits p i x → q ≤ cnt i x → ∀ off,
    Fits p i (sub p o i x q off).val.1 ∧ (sub p o i x q off).cost ≤ (i + 1) * (3 * p.Y ^ 2) ∧ (sub p o i x q off).val.2.2.length ≤ p.P := by
  intro i
  obtain ⟨-, y2, y3, y4⟩ := Y_facts p
  induction i with
  | zero =>
    intro x q _ h hq off
    have key : ∀ l : List ℤ, l.length ≤ p.P → q ≤ l.length → List.length (α := ℤ) (sub p o 0 l q off).val.1 ≤ p.P ∧ (sub p o 0 l q off).cost ≤ 8 * p.P + 16 ∧ (sub p o 0 l q off).val.2.2.length ≤ p.P := fun l h hq => by
      rcases hd : l.drop q with _ | ⟨y, b⟩
      · have e : (sub p o 0 l q off).val = (l, 0, []) ∧ (sub p o 0 l q off).cost = 1 + ((q + 1) + (q + 1)) := by
          simp only [sub, val_bind, cost_bind, cost_tick, cost_takeL, cost_dropL, val_dropL, hd]; exact ⟨rfl, rfl⟩
        rw [e.1, e.2]; exact ⟨h, by omega, Nat.zero_le _⟩
      · have hl : (l.take q ++ (o.toList ++ b)).length ≤ p.P := by
          have h1 := congrArg List.length hd
          have : o.toList.length ≤ 1 := by cases o <;> simp
          simp at h1 ⊢; omega
        obtain ⟨a1, -, a3⟩ := pageS_cost off (show (l.take q ++ (o.toList ++ b)).length ≤ p.P + 1 by omega)
        have e : (sub p o 0 l q off).val = ((l.take q ++ (o.toList ++ b) : List ℤ), y, (pageS p.P off (l.take q ++ (o.toList ++ b))).val) ∧
            (sub p o 0 l q off).cost = 1 + ((q + 1) + ((q + 1) + ((l.take q).length + 1 + (pageS p.P off (l.take q ++ (o.toList ++ b))).cost))) := by
          simp only [sub, val_bind, cost_bind, cost_tick, cost_takeL, val_takeL, cost_dropL, val_dropL, hd, val_appendL, cost_appendL]; exact ⟨rfl, rfl⟩
        rw [e.1, e.2]
        exact ⟨hl, by rw [List.length_take]; omega, a3 hl⟩
    obtain ⟨a, b, c⟩ := key x h hq
    exact ⟨a, by omega, c⟩
  | succ i ih =>
    intro x q hi h hq off
    have l1 : (Nd.sl x).length = p.K := h.1
    obtain ⟨r1, r2⟩ := rankL_in (Nd.sl x) q
    have r3 := rankL_cost (Nd.sl x) q h.2
    rw [l1] at r1 r3
    simp only [sub, val_bind, cost_bind, cost_tick, szS_val, szS_cost]
    have rec' : (i + 1 + 1) * (3 * p.Y ^ 2) = (i + 1) * (3 * p.Y ^ 2) + 3 * p.Y ^ 2 := Nat.succ_mul _ _
    rcases hy : (Nd.sl x)[(rankL (Nd.sl x) q).val.1]? with _ | y
    · obtain ⟨a, b⟩ := atL_none (fun y off => sub p o i y (rankL (Nd.sl x) q).val.2 off) (p.sz i) (0, []) (Nd.sl x) off _ hy
      rw [b, a]
      exact ⟨h, by simp only [cost_pure]; omega, Nat.zero_le _⟩
    · obtain ⟨s1, s2, s3⟩ := ih (by omega) (h.2 y (List.mem_iff_getElem?.2 ⟨_, hy⟩)) (r2 y hy).le (off + (rankL (Nd.sl x) q).val.1 * p.sz i)
      rw [atL_cost_at _ _ _ _ hy, atL_val _ _ _ _ _ _ _ hy]
      refine ⟨⟨(List.length_set ..).trans l1, fun w hw => ?_⟩, by simp only [cost_pure]; omega, s3⟩
      rcases List.mem_or_eq_of_mem_set hw with hw | rfl
      · exact h.2 w hw
      · exact s1

def Par.M (p : Par) : ℕ := (6 * p.h + 12) * p.Y ^ 2

theorem move_cost {i : ℕ} (hi : i < p.h) {x : Nd (T i)} (h : Fits p (i + 1) x) (hm : x.m ≤ p.K) (off : ℕ) : (move p x off).cost ≤ p.M ∧ (move p x off).val.2.length ≤ 2 * p.P + 1 := by
  obtain ⟨y1, y2, y3, y4⟩ := Y_facts p
  have l1 : x.sl.length = p.K := h.1
  have k := seekS_cost (p := p) x.d (f := x.m + 1) h.2
  rw [l1] at k
  have hM : p.M = 6 * (p.h * p.Y ^ 2) + 12 * p.Y ^ 2 := by unfold Par.M; ring
  have hh : (i + 1) * (3 * p.Y ^ 2) ≤ 3 * (p.h * p.Y ^ 2) := by
    calc _ ≤ p.h * (3 * p.Y ^ 2) := Nat.mul_le_mul_right _ hi
      _ = _ := by ring
  rcases ho : (seekS x.d (x.m + 1) x.sl).val with _ | j
  · have e : (move p x off).val.2 = [] ∧ (move p x off).cost = (seekS x.d (x.m + 1) x.sl).cost := by simp only [move, val_bind, cost_bind, ho]; exact ⟨rfl, rfl⟩
    rw [e.1, e.2]; exact ⟨by omega, Nat.zero_le _⟩
  · obtain ⟨a1, a2⟩ := adv_cost hi h
    generalize hx1 : (adv p x).val = x1 at a1
    have l2 : x1.sl.length = p.K := a1.1
    set f1 : T i → ℕ → Steps (T i × ℤ × Moves) := fun y off => do let n ← cntS i y; sub p none i y (if x1.d then 0 else n - 1) off with hf1
    have q0 : ∀ y : T i, (if x1.d then 0 else (cntS i y).val - 1) ≤ cnt i y := fun y => by rw [cntS_val]; split <;> omega
    have b1 := atL_cost (f := f1) (s := p.sz i) (e := (0, [])) (c := p.P + 1 + (i + 1) * (3 * p.Y ^ 2)) (Fits p i) (fun y hy off => Nat.add_le_add (cntS_cost hy) (sub_cost none (by omega) hy (q0 y) off).2.1) x1.sl off (ab x1.d p.K j) a1.2
    have b2 := atL_all (f := f1) (s := p.sz i) (e := (0, [])) (Fits p i) (fun y hy off => (sub_cost none (by omega) hy (q0 y) off).1) x1.sl off (ab x1.d p.K j) a1.2
    have b3 := atL_out (f := f1) (s := p.sz i) (e := (0, [])) (Fits p i) (fun w => w.2.length) (w := p.P) (by simp) (fun y hy off => (sub_cost none (by omega) hy (q0 y) off).2.2) x1.sl off (ab x1.d p.K j) a1.2
    generalize hw : atL f1 (p.sz i) (0, []) off (ab x1.d p.K j) x1.sl = w at b1 b2 b3
    have c1 := atL_cost (f := put p x1.d w.val.2.1 i) (s := p.sz i) (e := []) (Fits p i) (fun y hy off => (put_cost x1.d w.val.2.1 (by omega) hy off).1) w.val.1 off (ab x1.d p.K x1.m) b2.1
    have c2 := atL_out (f := put p x1.d w.val.2.1 i) (s := p.sz i) (e := []) (Fits p i) List.length (w := p.P + 1) (by simp) (fun y hy off => (put_cost x1.d w.val.2.1 (by omega) hy off).2) w.val.1 off (ab x1.d p.K x1.m) b2.1
    generalize hu : atL (put p x1.d w.val.2.1 i) (p.sz i) [] off (ab x1.d p.K x1.m) w.val.1 = u at c1 c2
    have e : (move p x off).val.2 = w.val.2.2 ++ u.val.2 ∧ (move p x off).cost = (seekS x.d (x.m + 1) x.sl).cost + ((adv p x).cost + (i + 1 + (w.cost + (u.cost + (w.val.2.2.length + 1 + 0))))) := by
      simp only [move, val_bind, cost_bind, ho, hx1, szS_val, szS_cost, ← hw, ← hu]; exact ⟨rfl, rfl⟩
    rw [e.1, e.2, List.length_append]
    rw [b2.2] at c1
    exact ⟨by omega, by omega⟩

theorem loop_cost (z : Sizes p C τ) (hK : p.K = p.k + 2) (hk : 1 ≤ p.k) {i : ℕ} (hi : i < p.h) (off : ℕ) : ∀ (t : ℕ) {x : Nd (T i)}, Nod p C τ t none x →
    (loop p off t x).cost ≤ t * (p.M + 2 * p.P + 3) + 1 ∧ (loop p off t x).val.2.length ≤ t * (2 * p.P + 1)
  | 0, x, h => by simp [loop]
  | t + 1, x, h => by
    by_cases c : x.sw = true
    · obtain ⟨a1, -⟩ := move_spec z hK hk hi h c off
      obtain ⟨m1, m2⟩ := move_cost hi ⟨h.len, h.fits z hi⟩ (by have := h.num.room; omega) off
      obtain ⟨b1, b2⟩ := loop_cost z hK hk hi off t a1
      have e : (loop p off (t + 1) x).val.2 = (move p x off).val.2 ++ (loop p off t (move p x off).val.1).val.2 ∧
          (loop p off (t + 1) x).cost = 1 + ((move p x off).cost + ((loop p off t (move p x off).val.1).cost + ((move p x off).val.2.length + 1 + 0))) := by
        simp only [loop, val_bind, cost_bind, cost_tick, if_pos c]; exact ⟨rfl, rfl⟩
      rw [e.1, e.2, List.length_append, Nat.succ_mul t (p.M + 2 * p.P + 3), Nat.succ_mul t (2 * p.P + 1)]
      exact ⟨by omega, by omega⟩
    · have e : (loop p off (t + 1) x).val.2 = [] ∧ (loop p off (t + 1) x).cost = 1 + 0 := by simp only [loop, val_bind, cost_bind, cost_tick, if_neg c]; exact ⟨rfl, rfl⟩
      rw [e.1, e.2]; exact ⟨by omega, Nat.zero_le _⟩

end RangeLIS.PaperText.Sweep
