import RangeLIS.Machine.BelowRoomTurn

/-!
# All phases of an assignment: `Loop.Push` for the program of the theorem

The state before turn `k` is `st zs F m k`: the frame and the ledger of `FrameSpace.lean` after `k` phases. The invariant: the word stands for this frame, and its epoch reaches at most `S₀ + gain · now` pairs, where `now` are
the counted steps of the present epoch. A phase of `c` steps that goes on with the epoch adds at most `gain · c`; a phase that begins a new epoch, or gives it up, starts again from the mirror (`cap_step`).
So the bound does not grow with the number of phases, but only with the ledger, for which `Remembers` (`FrameReach.lean`) has a bound on every tape.

`push_ok`: the hypothesis of `Loop.loop_space`, with this invariant, and `turnS` pairs for one turn, if `now` and the steps of the next phase are together at most `M₁`.
-/

set_option autoImplicit false
set_option maxRecDepth 20000

namespace RangeLIS.Machine.BelowRoom

open V Space Sim CubeRoom
open RangeLIS.BelowHalf (Phase)
open RangeLIS.BelowHalf.Frame (Ledger goF goF_append pushF)
open RangeLIS.BelowHalf.Frame.Layers (GFrame hPush hPush_eq E stepWith goF_last)
open Final (Heap)
open Final.Word

variable {M : Final.Machine} {σ : Setting} {h : Heap} {S : ℕ}

/-! ### The states -/

def zAt (zs : List Phase) (k : ℕ) : Phase := zs.getD k ⟨0, 0, false⟩

/-- The frame and the ledger before turn `k`. -/
noncomputable def st (zs : List Phase) (F : GFrame) (m : Ledger) (k : ℕ) : GFrame × Ledger := goF E (zs.take k) F m

/-- The counted steps of turn `k`. -/
noncomputable def costAt (zs : List Phase) (F : GFrame) (m : Ledger) (k : ℕ) : ℕ := (hPush (st zs F m k).1 (zAt zs k)).cost

variable {zs : List Phase} {F : GFrame} {m : Ledger} {k : ℕ}

theorem take_next (hk : k < zs.length) : zs.take (k + 1) = zs.take k ++ [zAt zs k] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk]
  unfold zAt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl

/-! The next equations are proved in small steps, with `stepWith` for a phase (`BelowWith.lean`): `rfl` for `st_next` is accepted by Lean's kernel, but two of the other kernels do not finish it. -/

theorem st_step (hk : k < zs.length) : st zs F m (k + 1) = stepWith hPush (zAt zs k) (st zs F m k) := by
  rw [hPush_eq]
  unfold st
  rw [take_next hk]
  exact goF_last E _ _ F m

theorem stepWith_eq (f : GFrame → Phase → Steps GFrame) (z : Phase) (s : GFrame × Ledger) : stepWith f z s = ((f s.1 z).val, s.2.add (f s.1 z).cost (f s.1 z).val) := rfl
theorem costAt_eq (zs : List Phase) (F : GFrame) (m : Ledger) (k : ℕ) : costAt zs F m k = (hPush (st zs F m k).1 (zAt zs k)).cost := rfl

theorem st_next (hk : k < zs.length) : st zs F m (k + 1) = ((hPush (st zs F m k).1 (zAt zs k)).val, (st zs F m k).2.add (costAt zs F m k) (hPush (st zs F m k).1 (zAt zs k)).val) := by
  rw [costAt_eq]
  exact (st_step hk).trans (stepWith_eq hPush _ _)

theorem push_env (F : GFrame) (z : Phase) : (hPush F z).val.env = F.env ∧ (hPush F z).val.mirror.size = F.mirror.size := by
  rw [hPush_eq]
  have hm : (BelowHalf.mirS F.mirror z).val.size = F.mirror.size := by simp [BelowHalf.mirS]
  cases hl : F.live with
  | none => simp only [pushF, hl, Steps.val_bind, Steps.val_pure, BelowHalf.Frame.Frame.off]; exact ⟨trivial, hm⟩
  | some x =>
    simp only [pushF, hl, Steps.val_bind]
    cases (BelowHalf.Guard.meterS (F.credit + F.U) (E.push F.env x z.head z.fill)).val with
    | none => simp only [Steps.val_pure, BelowHalf.Frame.Frame.off]; exact ⟨trivial, hm⟩
    | some r =>
      obtain ⟨y, v⟩ := r
      by_cases h : F.age + 1 < F.env.E
      · simp only [h, ite_true, Steps.val_pure]; exact ⟨trivial, hm⟩
      · simp only [h, ite_false, Steps.val_bind, Steps.val_pure]; exact ⟨trivial, hm⟩

theorem push_cost (F : GFrame) (z : Phase) : 1 ≤ (hPush F z).cost := by
  rw [hPush_eq]
  simp only [pushF, Steps.cost_bind, Steps.cost_tick]
  omega

theorem st_env : ∀ k ≤ zs.length, (st zs F m k).1.env = F.env ∧ (st zs F m k).1.mirror.size = F.mirror.size
  | 0, _ => ⟨rfl, rfl⟩
  | k + 1, hk => by
    obtain ⟨h1, h2⟩ := st_env k (by omega)
    obtain ⟨h3, h4⟩ := push_env (st zs F m k).1 (zAt zs k)
    rw [st_next hk]
    exact ⟨h3.trans h1, h4.trans h2⟩

/-- `now` after a phase. -/
theorem now_next (hk : k < zs.length) : (st zs F m (k + 1)).2.now ≤ (st zs F m k).2.now + costAt zs F m k ∧ costAt zs F m k ≤ (st zs F m (k + 1)).2.now ∧
    ((st zs F m (k + 1)).1.age ≠ 0 → (st zs F m (k + 1)).2.now = (st zs F m k).2.now + costAt zs F m k) := by
  rw [st_next hk]
  unfold Ledger.add
  split_ifs with e
  · exact ⟨Nat.le_add_left _ _, le_rfl, fun ne => absurd e ne⟩
  · exact ⟨le_rfl, Nat.le_add_left _ _, fun _ => rfl⟩

/-- The domain of the loop. -/
theorem dom_at {D : GFrame → Phase → Prop} : ∀ (zs : List Phase) (F : GFrame) (m : Ledger), Loop.Dom hPush D F zs → ∀ k < zs.length, D (st zs F m k).1 (zAt zs k)
  | [], _, _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | z :: zs, F, m, h, 0, _ => h.1
  | z :: zs, F, m, h, k + 1, hk => by
    have := dom_at zs _ (m.add (hPush F z).cost (hPush F z).val) h.2 k (Nat.lt_of_succ_lt_succ hk)
    have e : st (z :: zs) F m (k + 1) = st zs (hPush F z).val (m.add (hPush F z).cost (hPush F z).val) k := by
      unfold st; rw [hPush_eq]; rfl
    rw [e]; exact this

theorem st_cons (z : Phase) (zs : List Phase) (F : GFrame) (m : Ledger) (k : ℕ) : st (z :: zs) F m (k + 1) = st zs (hPush F z).val (m.add (hPush F z).cost (hPush F z).val) k := by
  unfold st; rw [hPush_eq]; rfl

theorem costAt_cons (z : Phase) (zs : List Phase) (F : GFrame) (m : Ledger) (k : ℕ) : costAt (z :: zs) F m (k + 1) = costAt zs (hPush F z).val (m.add (hPush F z).cost (hPush F z).val) k := by
  unfold costAt; rw [st_cons]; rfl

theorem st_zero (zs : List Phase) (F : GFrame) (m : Ledger) : (st zs F m 0).1 = F := rfl
theorem zAt_zero (z : Phase) (zs : List Phase) : zAt (z :: zs) 0 = z := rfl

theorem costAt_zero (z : Phase) (zs : List Phase) (F : GFrame) (m : Ledger) : costAt (z :: zs) F m 0 = (hPush F z).cost := by rw [costAt_eq, st_zero, zAt_zero]

/-- The steps of the loop. (By `induction`, not by a call of itself: with that, two of the three other kernels of `scripts/kernels.sh` unfold the program and need more than 100 GB.) -/
theorem fold_cost (zs : List Phase) : ∀ (F : GFrame) (m : Ledger), (Loop.foldS hPush F zs).cost = zs.length + 1 + ∑ k ∈ Finset.range zs.length, costAt zs F m k := by
  induction zs with
  | nil => exact fun _ _ => rfl
  | cons z zs ih =>
    intro F m
    simp only [Loop.foldS, Steps.cost_bind, Steps.cost_tick]
    rw [ih _ (m.add (hPush F z).cost (hPush F z).val), List.length_cons, Finset.sum_range_succ' _ zs.length]
    simp only [costAt_cons, costAt_zero]
    omega

theorem fold_val (zs : List Phase) : ∀ (F : GFrame) (m : Ledger), (Loop.foldS hPush F zs).val = (st zs F m zs.length).1 := by
  induction zs with
  | nil => exact fun _ _ => rfl
  | cons z zs ih =>
    intro F m
    simp only [Loop.foldS, Steps.val_bind]
    rw [ih _ (m.add (hPush F z).cost (hPush F z).val)]
    unfold st; rw [hPush_eq]; rfl

/-! ### What the epoch reaches -/

noncomputable def codeS : ℕ := goR 0 0 0 + newR 0 0 0 + 7
noncomputable def timeS : ℕ := timeK + C.RangeLIS.BelowHalf.Frame.Layers.hPush.req + 1
/-- Pairs for each counted step. `D`: what the parameters reach. -/
noncomputable def gain (σ : Setting) (D : ℕ) : ℕ := D + codeS + 6 * (σ.L * timeS)

theorem phase_le {c : ℕ} (hc : 1 ≤ c) : phaseT' σ c ≤ σ.L * timeS * c := by
  unfold phaseT' timeS
  have hL : 1 ≤ σ.L := (by norm_num : 1 ≤ 1024).trans σ.pos
  have h1 : timeK ≤ timeK * c := Nat.le_mul_of_pos_right _ hc
  calc σ.L * (timeK + C.RangeLIS.BelowHalf.Frame.Layers.hPush.req * c) + 1 ≤ σ.L * (timeK * c + C.RangeLIS.BelowHalf.Frame.Layers.hPush.req * c) + σ.L * c :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_pos hL hc)
    _ = _ := by ring

theorem gain_le {D c : ℕ} (hc : 1 ≤ c) : D + codeS + 6 * phaseT' σ c ≤ gain σ D * c := by
  have h1 := phase_le (σ := σ) hc
  have h2 : D + codeS ≤ (D + codeS) * c := Nat.le_mul_of_pos_right _ hc
  unfold gain
  rw [Nat.add_mul, Nat.mul_assoc 6]
  omega

theorem go_le (D S T : ℕ) : goR D S T + 0 + 1 ≤ S + (D + codeS + 6 * T) := by unfold codeS goR; omega
theorem new_le (D S T : ℕ) : newR D S T ≤ S + (D + codeS + 6 * T) := by unfold codeS newR mirR; omega

/-- The bound for the epoch before turn `k`. -/
noncomputable def cap (σ : Setting) (S₀ : ℕ) (zs : List Phase) (F : GFrame) (m : Ledger) (k : ℕ) : ℕ := S₀ + gain σ (envS F) * (st zs F m k).2.now

theorem envs_at (hk : k ≤ zs.length) : envS (st zs F m k).1 = envS F ∧ mirS (st zs F m k).1 = mirS F := by
  obtain ⟨h1, h2⟩ := st_env (F := F) (m := m) k hk
  unfold envS mirS
  rw [h1, h2]; exact ⟨rfl, rfl⟩

theorem cap_step {S₀ S' : ℕ} (hS : mirS F ≤ S₀) (hk : k < zs.length) (h : let T := phaseT' σ (costAt zs F m k); let a := (hPush (st zs F m k).1 (zAt zs k)).val.age
    a = (st zs F m k).1.age + 1 ∧ S' = goR (envS (st zs F m k).1) (cap σ S₀ zs F m k) T + 0 + 1 ∨ S' = newR (envS (st zs F m k).1) (mirS (st zs F m k).1) T) : S' ≤ cap σ S₀ zs F m (k + 1) := by
  obtain ⟨n1, n2, n3⟩ := now_next (F := F) (m := m) hk
  obtain ⟨e1, e2⟩ := envs_at (F := F) (m := m) hk.le
  rw [e1, e2] at h
  have g := gain_le (σ := σ) (D := envS F) (c := costAt zs F m k) (push_cost _ _)
  unfold cap at h ⊢
  rcases h with ⟨h1, rfl⟩ | rfl
  · have ne : (st zs F m (k + 1)).1.age ≠ 0 := by rw [st_next hk]; change (hPush _ _).val.age ≠ 0; omega
    rw [n3 ne, Nat.mul_add]
    have := go_le (envS F) (S₀ + gain σ (envS F) * (st zs F m k).2.now) (phaseT' σ (costAt zs F m k))
    omega
  · have := new_le (envS F) (mirS F) (phaseT' σ (costAt zs F m k))
    have := Nat.mul_le_mul_left (gain σ (envS F)) n2
    omega

end RangeLIS.Machine.BelowRoom
