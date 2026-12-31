module

public import RangeLIS.BelowHalf.FrameGuard

/-!
# Range LIS with both operations below `√n`: the memory of the index

The measure for the sampled structure is the second one of `COST_MODEL.md`: the steps that made what is stored, since it was last built from an array. One step makes at most a
constant number of words. The mirror and the words are arrays, and their cells are counted exactly.

* `ledger` runs beside the program and is not used by it: `now` are the steps of the present epoch, its construction included, `last` those of the epoch before, which may be freed in
  parts. The proof on paper keeps "old epoch allocations through replacement"; the phase that replaces an epoch is counted in both.
* **`stored`**: the ledger counts everything that is stored, on every tape. After any phases there are `past` and `new`, at most `E` phases, such that the live structure *is* the one
  built from the mirror after `past` and given the phases `new`, by equations, and `now` is at least the steps of just that (`epochWork`). So a program that keeps something older does not
  satisfy it.
* This needs that credit expires with its epoch: else an epoch could spend what others have saved. **`ledger_room`**: the same bound with the steps of the next phase or query added, so
  it holds in the middle of an operation too.
-/

@[expose] public section

set_option autoImplicit false

namespace RangeLIS.BelowHalf.Frame

open Steps WaveLIS
open Guard (stopS meterS stopS_le meterS_le meterS_some stopS_val)

variable (O : EpochOps)

/-! ### The ledger -/

/-- The steps of the present epoch and of the one before. -/
structure Ledger where
  now : ℕ
  last : ℕ

/-- One phase of `cost` steps, after which the frame is `F`; `age = 0` says that the epoch has changed. -/
def Ledger.add {ε : Type} (m : Ledger) (cost : ℕ) (F : Frame ε) : Ledger := if F.age = 0 then ⟨cost, m.now + cost⟩ else ⟨m.now + cost, m.last⟩

/-- The frame and the ledger after some phases. -/
def goF : List Phase → Frame O.State → Ledger → Frame O.State × Ledger
  | [], F, m => (F, m)
  | z :: zs, F, m => goF zs (pushF O F z).val (m.add (pushF O F z).cost (pushF O F z).val)

theorem goF_append (zs zs' : List Phase) : ∀ (F : Frame O.State) (m : Ledger), goF O (zs ++ zs') F m = goF O zs' (goF O zs F m).1 (goF O zs F m).2 := by
  induction zs with
  | nil => intro F m; rfl
  | cons z zs ih => intro F m; exact ih _ _

/-- The frame is that of the index. -/
theorem goF_index (K e a c : ℕ) (zs : List Phase) : ∀ (F : Frame O.State) (m : Ledger), (goF O zs F m).1 = ((index O K e a c).pushS F zs).val := by
  induction zs with
  | nil => intro F m; rfl
  | cons z zs ih => intro F m; exact ih _ _

/-! ### What is stored -/

/-- The mirror after some phases. -/
def mirrorAt (M : Array (Option ℕ)) (zs : List Phase) : Array (Option ℕ) := zs.foldl (fun M z => (mirS M z).val) M

/-- The structure that is built from the mirror `M` and given the phases `zs`. -/
def epochAt (env : Env) (M : Array (Option ℕ)) (zs : List Phase) : O.State := zs.foldl (fun x z => (O.push env x z.head z.fill).val) (renewS O env M).val

/-- The steps of just that. -/
def epochWork (env : Env) (M : Array (Option ℕ)) : List Phase → ℕ → O.State → ℕ
  | [], w, _ => w
  | z :: zs, w, x => epochWork env M zs (w + (O.push env x z.head z.fill).cost) (O.push env x z.head z.fill).val

theorem epochWork_snoc (env : Env) (M : Array (Option ℕ)) (z : Phase) (zs : List Phase) : ∀ (w : ℕ) (x : O.State), epochWork O env M (zs ++ [z]) w x =
    epochWork O env M zs w x + (O.push env (zs.foldl (fun x z => (O.push env x z.head z.fill).val) x) z.head z.fill).cost := by
  induction zs with
  | nil => intro w x; rfl
  | cons y zs ih => intro w x; exact ih _ _

/-- **What the frame `F` holds**, if it began with the mirror `M₀` and the parameters `env` and was given the phases `past ++ new`. -/
structure Stored (env : Env) (M₀ : Array (Option ℕ)) (past new : List Phase) (F : Frame O.State) (m : Ledger) : Prop where
  told : F.env = env
  mirror : F.mirror = mirrorAt M₀ (past ++ new)
  age : new.length = F.age
  young : F.age ≤ env.E
  live : ∀ x, F.live = some x → x = epochAt O env (mirrorAt M₀ past) new
  work : ∀ x, F.live = some x → epochWork O env (mirrorAt M₀ past) new (renewS O env (mirrorAt M₀ past)).cost (renewS O env (mirrorAt M₀ past)).val ≤ m.now

theorem mirrorAt_snoc (M : Array (Option ℕ)) (zs : List Phase) (z : Phase) : mirrorAt M (zs ++ [z]) = (mirS (mirrorAt M zs) z).val := by
  simp only [mirrorAt, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem Stored.push {env : Env} {M₀ : Array (Option ℕ)} {past new : List Phase} {F : Frame O.State} {m : Ledger} (h : Stored O env M₀ past new F m) (z : Phase) :
    ∃ past' new', past' ++ new' = past ++ new ++ [z] ∧ Stored O env M₀ past' new' (pushF O F z).val (m.add (pushF O F z).cost (pushF O F z).val) := by
  have m1 : (mirS F.mirror z).val = mirrorAt M₀ (past ++ new ++ [z]) := by rw [mirrorAt_snoc, h.mirror]
  have off : ∀ m', Stored O env M₀ (past ++ new ++ [z]) [] (F.off (mirS F.mirror z).val) m' := fun m' =>
    ⟨h.told, by rw [List.append_nil]; exact m1, rfl, Nat.zero_le _, fun x hx => by simp [Frame.off] at hx, fun x hx => by simp [Frame.off] at hx⟩
  cases hl : F.live with
  | none =>
    refine ⟨_, [], List.append_nil _, ?_⟩
    have e : (pushF O F z).val = F.off (mirS F.mirror z).val := by simp only [pushF, hl, val_bind, val_pure]
    rw [e]; exact off _
  | some x =>
    have hx := h.live x hl
    have hw := h.work x hl
    cases hr : (meterS (F.credit + F.U) (O.push F.env x z.head z.fill)).val with
    | none =>
      refine ⟨_, [], List.append_nil _, ?_⟩
      have e : (pushF O F z).val = F.off (mirS F.mirror z).val := by simp only [pushF, hl, val_bind, val_pure, hr]
      rw [e]; exact off _
    | some r =>
      obtain ⟨y, v⟩ := r
      obtain ⟨h1, h2, -, h3⟩ := meterS_some hr
      by_cases hE : F.age + 1 < F.env.E
      · refine ⟨past, new ++ [z], (List.append_assoc ..).symm, ?_⟩
        have e : (pushF O F z).val = ⟨F.env, F.U, F.Q, (mirS F.mirror z).val, F.age + 1, F.credit + F.U - v, some y⟩ := by
          simp only [pushF, hl, val_bind, val_pure, hr, hE, if_true]
        have c1 : v ≤ (pushF O F z).cost := by simp only [pushF, hl, cost_bind, val_bind, hr, h3]; omega
        rw [e]
        refine ⟨h.told, by rw [← List.append_assoc]; exact m1, by simp only [List.length_append, List.length_singleton, h.age], by rw [← h.told]; exact hE.le, ?_, ?_⟩
        · rintro _ ⟨⟩
          rw [h1, h.told, hx]
          simp only [epochAt, List.foldl_append, List.foldl_cons, List.foldl_nil]
        · rintro _ ⟨⟩
          rw [epochWork_snoc]
          have e2 : (new.foldl (fun x z => (O.push env x z.head z.fill).val) (renewS O env (mirrorAt M₀ past)).val) = x := hx.symm
          rw [e2, ← h.told, ← h2, h.told]
          simp only [Ledger.add, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, if_false]
          omega
      · refine ⟨_, [], List.append_nil _, ?_⟩
        have e : (pushF O F z).val = ⟨F.env, F.U, F.Q, (mirS F.mirror z).val, 0, 0, (stopS (F.credit + F.U - v) (renewS O F.env (mirS F.mirror z).val)).val⟩ := by
          simp only [pushF, hl, val_bind, val_pure, hr, hE, if_false]
        rw [e]
        have key : ∀ w, (stopS (F.credit + F.U - v) (renewS O F.env (mirS F.mirror z).val)).val = some w →
            w = (renewS O env (mirrorAt M₀ (past ++ new ++ [z]))).val ∧ (renewS O env (mirrorAt M₀ (past ++ new ++ [z]))).cost ≤ (pushF O F z).cost := fun w hw => by
          rw [stopS_val] at hw
          split_ifs at hw with hc
          have c2 : (renewS O F.env (mirS F.mirror z).val).cost ≤ (pushF O F z).cost := by
            simp only [pushF, hl, cost_bind, val_bind, hr, hE, if_false, (Guard.stopS_enough hc).2]; omega
          rw [m1, h.told] at hw c2
          exact ⟨(Option.some.inj hw).symm, c2⟩
        refine ⟨h.told, by rw [List.append_nil]; exact m1, rfl, Nat.zero_le _, fun w hw => (key w hw).1, fun w hw => ?_⟩
        simp only [Ledger.add, if_true]
        exact (key w hw).2

/-- **The ledger counts everything that is stored.** -/
theorem stored (env : Env) (M₀ : Array (Option ℕ)) : ∀ (zs past new : List Phase) (F : Frame O.State) (m : Ledger), Stored O env M₀ past new F m →
    ∃ past' new', past' ++ new' = past ++ new ++ zs ∧ Stored O env M₀ past' new' (goF O zs F m).1 (goF O zs F m).2
  | [], past, new, F, m, h => ⟨past, new, (List.append_nil _).symm, h⟩
  | z :: zs, past, new, F, m, h => by
    obtain ⟨p, q, e, h'⟩ := h.push O z
    obtain ⟨p', q', e', h''⟩ := stored env M₀ zs p q _ _ h'
    exact ⟨p', q', by rw [e', e, List.append_assoc]; rfl, h''⟩

/-! ### Its size -/

/-- `D = 3 U + 4` is the price of a phase, `G` that of a construction. -/
def Holds {ε : Type} (D G : ℕ) (F : Frame ε) (m : Ledger) : Prop :=
  3 * F.U + 4 = D ∧ 3 * F.credit ≤ F.age * D ∧ m.now + 3 * F.credit ≤ G + F.age * D ∧ m.last ≤ G + F.env.E * D ∧ F.age < F.env.E

theorem push_age (F : Frame O.State) (z : Phase) (hE : 0 < F.env.E) : (pushF O F z).val.env = F.env ∧ (pushF O F z).val.age < F.env.E ∧
    ((pushF O F z).val.age = 0 ∧ (pushF O F z).val.credit = 0 ∨ (pushF O F z).val.age = F.age + 1) := by
  cases hl : F.live with
  | none => simp only [pushF, hl, val_bind, val_pure, Frame.off]; exact ⟨trivial, hE, .inl ⟨trivial, trivial⟩⟩
  | some x =>
    simp only [pushF, hl, val_bind]
    cases (meterS (F.credit + F.U) (O.push F.env x z.head z.fill)).val with
    | none => simp only [val_pure, Frame.off]; exact ⟨trivial, hE, .inl ⟨trivial, trivial⟩⟩
    | some r =>
      obtain ⟨y, v⟩ := r
      by_cases h : F.age + 1 < F.env.E
      · simp only [h, if_true, val_pure]; exact ⟨trivial, trivial, .inr trivial⟩
      · simp only [h, if_false, val_bind, val_pure]; exact ⟨trivial, hE, .inl ⟨trivial, trivial⟩⟩

theorem Holds.push {D G : ℕ} {F : Frame O.State} {m : Ledger} (h : Holds D G F m) (hG : F.env.E * D ≤ G) (z : Phase) :
    Holds D G (pushF O F z).val (m.add (pushF O F z).cost (pushF O F z).val) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨a1, -, a3⟩ := push_cheap O F z
  obtain ⟨b1, b2, b3⟩ := push_age O F z (by omega)
  have e : (F.age + 1) * D ≤ F.env.E * D := Nat.mul_le_mul_right _ h5
  rw [Nat.add_mul, Nat.one_mul] at e
  rw [Holds, a1, b1]
  refine ⟨h1, ?_, ?_, ?_, b2⟩
  · rcases b3 with ⟨b3, b4⟩ | b3
    · rw [b3, b4]; omega
    · rw [b3, Nat.add_mul]; omega
  · unfold Ledger.add
    rcases b3 with ⟨b3, b4⟩ | b3
    · rw [if_pos b3, b3, b4]; dsimp only; omega
    · rw [if_neg (by omega), b3, Nat.add_mul]; dsimp only; omega
  · unfold Ledger.add
    split_ifs <;> dsimp only <;> omega

theorem Holds.go {D G : ℕ} : ∀ (zs : List Phase) {F : Frame O.State} {m : Ledger}, Holds D G F m → F.env.E * D ≤ G →
    Holds D G (goF O zs F m).1 (goF O zs F m).2 ∧ (goF O zs F m).1.env = F.env ∧ (goF O zs F m).1.Q = F.Q
  | [], _, _, h, _ => ⟨h, rfl, rfl⟩
  | z :: zs, F, m, h, hG => by
    have b1 := (push_age O F z (by have := h.2.2.2.2; omega)).1
    obtain ⟨h1, h2, h3⟩ := Holds.go zs (h.push O hG z) (by rw [b1]; exact hG)
    exact ⟨h1, h2.trans b1, h3.trans (push_cheap O F z).2.1⟩

/-- **The ledger on every tape, with room for one more phase or query**: the steps of the next phase `z`, whatever it is, and `D`, which is more than those of a query. -/
theorem ledger_room {D G : ℕ} (zs : List Phase) {F : Frame O.State} {m : Ledger} (h : Holds D G F m) (hG : F.env.E * D ≤ G) : let r := goF O zs F m
    r.2.now + r.2.last + D ≤ 2 * G + 2 * (F.env.E * D) ∧ ∀ z, r.2.now + r.2.last + (pushF O r.1 z).cost ≤ 2 * G + 2 * (F.env.E * D) := by
  intro r
  obtain ⟨⟨-, h2, h3, h4, h5⟩, e, -⟩ := h.go O zs hG
  have a : (r.1.age + 1) * D ≤ F.env.E * D := by rw [← e]; exact Nat.mul_le_mul_right _ h5
  rw [Nat.add_mul, Nat.one_mul] at a
  rw [e] at h4
  change r.2.now + 3 * r.1.credit ≤ G + r.1.age * D at h3
  change r.2.last ≤ G + F.env.E * D at h4
  refine ⟨by omega, fun z => ?_⟩
  have p := (push_cheap O r.1 z).2.2
  have u : 3 * r.1.U + 4 = D := (h.go O zs hG).1.1
  omega

end RangeLIS.BelowHalf.Frame
