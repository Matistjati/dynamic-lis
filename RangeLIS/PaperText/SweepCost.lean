import RangeLIS.PaperText.SweepRead

/-!
# Costs of the single steps

`Y = h + K + P + 3`.  To put a record into a node, or to take one away, costs at most `3 Y²` for each level (`put_cost`, `sub_cost`), a move `(6 h + 8) Y²` (`move_cost`).  Each of them writes at most `P + 1` positions, or `2 P + 1`.
-/

set_option autoImplicit false

namespace RangeLIS.PaperText.Sweep
open Steps Gap

variable {p : Par} {C τ : ℕ → ℕ}

def Par.Y (p : Par) : ℕ := p.h + p.K + p.P + 3

theorem powS_cost (x i : ℕ) : (powS x i).cost = i + 1 := by induction i with
  | zero => rfl
  | succ i ih => simp [powS, ih]; omega
theorem FS_cost (i : ℕ) : (FS p i).cost = i + 1 := by simp [FS, powS_cost]
theorem szS_cost (i : ℕ) : (szS p i).cost = i + 1 := by simp [szS, powS_cost]

theorem cntS_cost {i : ℕ} {x : T i} (h : Fits p i x) : (cntS i x).cost ≤ p.P + 1 := by
  cases i with
  | zero => exact Nat.succ_le_succ h
  | succ i => show 1 ≤ _; omega

section lists
variable {β γ : Type} {f : β → ℕ → Steps (β × γ)} {s c : ℕ} {e : γ}

theorem atL_cost (Pr : β → Prop) (h : ∀ y, Pr y → ∀ off, (f y off).cost ≤ c) : ∀ (l : List β) (off j : ℕ), (∀ y ∈ l, Pr y) → (atL f s e off j l).cost ≤ l.length + 1 + c
  | [], _, _, _ => by simp [atL]
  | y :: l, off, 0, hl => by have := h y (hl y List.mem_cons_self) off; simp [atL]; omega
  | y :: l, off, j + 1, hl => by
    have := atL_cost Pr h l (off + s) j fun y hy => hl y (List.mem_cons_of_mem _ hy)
    simp [atL]; omega

theorem atL_all (Pr : β → Prop) (h : ∀ y, Pr y → ∀ off, Pr (f y off).val.1) : ∀ (l : List β) (off j : ℕ), (∀ y ∈ l, Pr y) → (∀ y ∈ (atL f s e off j l).val.1, Pr y) ∧ (atL f s e off j l).val.1.length = l.length
  | [], _, _, _ => by simp [atL]
  | y :: l, off, 0, hl => by
    refine ⟨fun w hw => ?_, by simp [atL]⟩
    rcases List.mem_cons.1 (show w ∈ (f y off).val.1 :: l from hw) with rfl | hw
    · exact h y (hl y List.mem_cons_self) off
    · exact hl w (List.mem_cons_of_mem _ hw)
  | y :: l, off, j + 1, hl => by
    obtain ⟨a1, a2⟩ := atL_all Pr h l (off + s) j fun y hy => hl y (List.mem_cons_of_mem _ hy)
    refine ⟨fun w hw => ?_, congrArg (· + 1) a2⟩
    rcases List.mem_cons.1 (show w ∈ y :: (atL f s e (off + s) j l).val.1 from hw) with rfl | hw
    · exact hl w List.mem_cons_self
    · exact a1 w hw

theorem atL_out (Pr : β → Prop) (m : γ → ℕ) {w : ℕ} (he : m e ≤ w) (h : ∀ y, Pr y → ∀ off, m (f y off).val.2 ≤ w) : ∀ (l : List β) (off j : ℕ), (∀ y ∈ l, Pr y) → m (atL f s e off j l).val.2 ≤ w
  | [], _, _, _ => by simpa [atL] using he
  | y :: _, off, 0, hl => h y (hl y List.mem_cons_self) off
  | _ :: l, off, j + 1, hl => atL_out Pr m he h l (off + s) j fun y hy => hl y (List.mem_cons_of_mem _ hy)

theorem atL_cost_at : ∀ (l : List β) (off j : ℕ) (y : β), l[j]? = some y → (atL f s e off j l).cost = j + 1 + (f y (off + j * s)).cost
  | [], _, _, _, h => by simp at h
  | x :: l, off, 0, y, h => by simp at h; subst h; simp [atL]
  | x :: l, off, j + 1, y, h => by
    have := atL_cost_at l (off + s) j y (by simpa using h)
    have e : off + (j + 1) * s = off + s + j * s := by rw [Nat.succ_mul]; omega
    simp [atL, this, e]; omega

theorem revT_cost : ∀ l acc : List β, (revT l acc).cost = l.length + 1
  | [], _ => rfl
  | y :: l, acc => by simp [revT, revT_cost l]; omega

end lists

theorem rankL_cost {i : ℕ} : ∀ (l : List (T i)) (q : ℕ), (∀ y ∈ l, Fits p i y) → (rankL l q).cost ≤ l.length * (p.P + 2) + 1
  | [], _, _ => by simp [rankL]
  | y :: l, q, h => by
    have h1 := cntS_cost (h y List.mem_cons_self)
    have h2 := rankL_cost l (q - (cntS i y).val) fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [rankL, cost_bind, cost_tick, List.length_cons, Nat.succ_mul]
    split_ifs
    · simp only [cost_pure]; omega
    · simp only [cost_bind, cost_pure]; omega

theorem firstL_cost {i : ℕ} : ∀ l : List (T i), (∀ y ∈ l, Fits p i y) → (firstL l).cost ≤ l.length * (p.P + 2) + 1
  | [], _ => by simp [firstL]
  | y :: l, h => by
    have h1 := cntS_cost (h y List.mem_cons_self)
    have h2 := firstL_cost l fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [firstL, cost_bind, cost_tick, List.length_cons, Nat.succ_mul]
    split_ifs
    · simp only [cost_pure]; omega
    · simp only [cost_bind, cost_pure]; omega

theorem seekS_cost {i : ℕ} (d : Bool) {f : ℕ} {sl : List (T i)} (h : ∀ y ∈ sl, Fits p i y) : (seekS d f sl).cost ≤ sl.length + f + sl.length * (p.P + 2) + 3 := by
  have h1 := firstL_cost (p := p) ((phs d sl).drop f) fun y hy => h y (by have := List.mem_of_mem_drop hy; cases d <;> simpa [phs] using this)
  have h2 : ((phs d sl).drop f).length * (p.P + 2) ≤ sl.length * (p.P + 2) := Nat.mul_le_mul_right _ (by rw [List.length_drop, phs_length]; omega)
  have h3 : (seekS d f sl).cost ≤ (sl.length + 1) + (f + 1) + (firstL ((phs d sl).drop f)).cost := by cases d <;> simp [seekS, phs, revT_val, revT_cost] <;> omega
  omega

/-! ### Pages -/

theorem wrS_len : ∀ (s : List (Option ℤ)) (off : ℕ), (wrS off s).val.length = s.length ∧ (wrS off s).cost = s.length + 1
  | [], _ => ⟨rfl, rfl⟩
  | c :: s, off => by obtain ⟨a, b⟩ := wrS_len s (off + 1); simp [wrS, a, b]; omega

theorem pageS_cost {l : List ℤ} (off : ℕ) (h : l.length ≤ p.P + 1) : (pageS p.P off l).cost ≤ 5 * p.P + 10 ∧ (pageS p.P off l).val.length ≤ p.P + 1 ∧ (l.length ≤ p.P → (pageS p.P off l).val.length ≤ p.P) := by
  simp only [pageS, cost_bind, val_bind, cost_lenL, val_lenL, cost_replicateL, val_replicateL, cost_mapL, val_mapL, cost_appendL, val_appendL, wrS_len, List.length_append, List.length_map, List.length_replicate]
  omega

/-! ### `fresh`, `adv`, `put` -/

theorem fresh_cost (d : Bool) : ∀ {i : ℕ} {x : T i}, Fits p i x → Fits p i (fresh p d i x).val ∧ (fresh p d i x).cost ≤ (i + 1) * (p.K + 2) := by
  intro i
  induction i with
  | zero => intro x h; exact ⟨h, by show 1 ≤ _; omega⟩
  | succ i ih =>
    intro x h
    have c := atL_cost (f := fun y _ => do let y ← fresh p d i y; return (y, ())) (s := 0) (e := ()) (c := (i + 1) * (p.K + 2)) (Fits p i) (fun y hy _ => by simpa using (ih hy).2) (Nd.sl x) 0 (ab d p.K 0) h.2
    have a := atL_all (f := fun y _ => do let y ← fresh p d i y; return (y, ())) (s := 0) (e := ()) (Fits p i) (fun y hy _ => (ih hy).1) (Nd.sl x) 0 (ab d p.K 0) h.2
    refine ⟨⟨a.2.trans h.1, a.1⟩, ?_⟩
    rw [h.1] at c
    simp only [fresh, cost_bind, cost_tick, cost_pure]
    rw [Nat.succ_mul]; omega

theorem adv_cost {i : ℕ} (hi : i < p.h) {x : Nd (T i)} (h : Fits p (i + 1) x) : Fits p (i + 1) (adv p x).val ∧ (adv p x).cost ≤ (p.h + 1) * (p.K + 3) := by
  have c := atL_cost (f := fun y _ => do let y ← fresh p x.d i y; return (y, ())) (s := 0) (e := ()) (c := (i + 1) * (p.K + 2)) (Fits p i) (fun y hy _ => by simpa using (fresh_cost x.d hy).2) x.sl 0 (ab x.d p.K (x.m + 1)) h.2
  have a := atL_all (f := fun y _ => do let y ← fresh p x.d i y; return (y, ())) (s := 0) (e := ()) (Fits p i) (fun y hy _ => (fresh_cost x.d hy).1) x.sl 0 (ab x.d p.K (x.m + 1)) h.2
  have h1 : x.sl.length = p.K := h.1
  rw [h1] at c
  have m : (i + 1) * (p.K + 2) ≤ p.h * (p.K + 2) := Nat.mul_le_mul_right _ hi
  have e : (p.h + 1) * (p.K + 3) = p.h * (p.K + 2) + p.h + p.K + 3 := by ring
  by_cases q : x.g = p.F i
  · simp only [adv, val_bind, cost_bind, FS_val, FS_cost, if_pos q, cost_pure]
    exact ⟨⟨a.2.trans h1, a.1⟩, by omega⟩
  · simp only [adv, val_bind, cost_bind, FS_val, FS_cost, if_neg q, cost_pure]
    exact ⟨h, by omega⟩

theorem Y_facts (p : Par) : (p.h + 1) * (p.K + 3) + p.h + p.K + 2 ≤ 2 * p.Y ^ 2 ∧ p.K * (p.P + 2) + p.h + p.K + 4 ≤ 2 * p.Y ^ 2 ∧ 8 * p.P + 16 ≤ 3 * p.Y ^ 2 ∧ 2 * p.K + p.h + 2 * p.P + 8 ≤ p.Y ^ 2 := by
  unfold Par.Y
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [Nat.zero_le (p.h * p.K), Nat.zero_le (p.h * p.P), Nat.zero_le (p.K * p.P), Nat.zero_le (p.h * p.h), Nat.zero_le (p.K * p.K), Nat.zero_le (p.P * p.P)]

theorem put_cost (d : Bool) (v : ℤ) : ∀ {i : ℕ} {x : T i}, i ≤ p.h → Fits p i x → ∀ off, (put p d v i x off).cost ≤ (i + 1) * (3 * p.Y ^ 2) ∧ (put p d v i x off).val.2.length ≤ p.P + 1 := by
  intro i
  obtain ⟨y1, -, y3, -⟩ := Y_facts p
  induction i with
  | zero =>
    intro x _ h off
    have key : ∀ l : List ℤ, l.length ≤ p.P → (put p d v 0 l off).cost ≤ 6 * p.P + 12 ∧ (put p d v 0 l off).val.2.length ≤ p.P + 1 := fun l h => by
      have e : (ext d l v).length ≤ p.P + 1 := by cases d <;> simp [ext, h]
      obtain ⟨a, b, -⟩ := pageS_cost off e
      have e1 : (put p d v 0 l off).val.2 = (pageS p.P off (ext d l v)).val := by cases d <;> rfl
      have e2 : (put p d v 0 l off).cost ≤ 1 + (l.length + 1) + (pageS p.P off (ext d l v)).cost := by cases d <;> simp [put, ext] <;> omega
      rw [e1]; exact ⟨by omega, b⟩
    obtain ⟨a, b⟩ := key x h
    exact ⟨by omega, b⟩
  | succ i ih =>
    intro x hi h off
    obtain ⟨a1, a2⟩ := adv_cost (by omega) h
    have c := atL_cost (f := put p d v i) (s := p.sz i) (e := []) (Fits p i) (fun y hy off => (ih (by omega) hy off).1) (adv p x).val.sl off (ab (adv p x).val.d p.K (adv p x).val.m) a1.2
    have o := atL_out (f := put p d v i) (s := p.sz i) (e := []) (Fits p i) List.length (w := p.P + 1) (by simp) (fun y hy off => (ih (by omega) hy off).2) (adv p x).val.sl off (ab (adv p x).val.d p.K (adv p x).val.m) a1.2
    have l1 : (adv p x).val.sl.length = p.K := a1.1
    rw [l1] at c
    simp only [put, val_bind, cost_bind, cost_tick, cost_pure, szS_val, szS_cost]
    refine ⟨?_, o⟩
    rw [Nat.succ_mul (i + 1)]; omega

end RangeLIS.PaperText.Sweep
