import RangeLIS.Short.TimeTree

/-!
# Short proof, the bill: a save, and all moments

**Paper:** `lem:suspend`, `lem:structure-time` ("for every `k` the first `k` events of an epoch, with all saves, cost …").

`spent_le`: what was spent for a unit is covered by its coins, and a suspended one has the price of its successors left; `tree_renew`: so a save adds nothing.  **`money_all`**: after each prefix of the commands, `money ≤ (ρ + 2)(1 + m + g |src|) + events · (ℓ + 2) · (S + c + ρ)`.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Clock

open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve.Ind (Place Truth)

variable {b u ρ τ D D' ℓ k : ℕ} {W : Truth} {G : Given} {fin : Prop} {U : Part} {v : Ev} {r : Life}

def spent (Js : List Job) : ℕ := (Js.map Job.money).sum

theorem spent_append (A B : List Job) : spent (A ++ B) = spent A + spent B := by unfold spent; rw [List.map_append, List.sum_append]

theorem job_events (J : Job) : J.life.events J.len = (evs J.life.cs).length := by unfold Life.events Job.len; rw [List.take_length, evs_count]

/-- **What was spent is covered.** -/
theorem spent_le {c : ℕ} (h : Fit u W G τ D fin U) (g : U.Good G.N) : spent (U.jobs D) + (match U.sus with | some f => f.save ρ | none => 0) ≤ U.coin ρ c := by
  have nf : ¬ (U.kind = .fixTrans ∨ U.kind = .fixLeg) := by
    unfold Part.Good at g
    rintro (q | q) <;> rw [q] at g <;> exact g
  have m : ∀ now, (⟨U.kind, ⟨U.G, U.cs, now⟩⟩ : Job).money = U.base + U.G.N.S * U.age := fun now => by
    unfold Job.money
    rw [job_events]
    show (1 + _ * if U.kind = .fixTrans ∨ U.kind = .fixLeg then 1 else 0) * U.base + _ = _
    rw [ite_eq_right nf, Nat.mul_zero, Nat.add_zero, Nat.one_mul, Nat.mul_comm U.G.N.S]; rfl
  unfold Part.coin Part.jobs
  cases hs : U.sus with
  | none =>
    show spent [_] + 0 ≤ _
    unfold spent; rw [List.map_singleton, List.sum_singleton, m]; exact Nat.add_le_add_left (Nat.zero_le _) _
  | some f =>
    have o := (h.old f hs).2
    have fk : U.fixKind = .fixTrans ∨ U.fixKind = .fixLeg := by unfold Part.fixKind; cases U.kind <;> simp
    have m' : (⟨U.fixKind, ⟨f.G, f.cs, D⟩⟩ : Job).money ≤ 2 * f.base + U.G.N.S * (evs f.cs).length := by
      unfold Job.money
      rw [job_events]
      have c : (⟨f.G, f.cs, D⟩ : Life).finishes f.cs.length ≤ 1 := by unfold Life.finishes; rw [List.take_length]; exact o.once.2.1
      have e : (⟨U.fixKind, ⟨f.G, f.cs, D⟩⟩ : Job).base = f.base := by
        unfold Job.base; rw [ite_eq_right (by rcases fk with q | q <;> rw [show (⟨U.fixKind, ⟨f.G, f.cs, D⟩⟩ : Job).kind = _ from q] <;> intro h <;> cases h)]; rfl
      have eS : f.G.N.S = U.G.N.S := by rw [o.made]; rfl
      rw [ite_eq_left fk, e]
      show (1 + (⟨f.G, f.cs, D⟩ : Life).finishes f.cs.length * 1) * f.base + (evs f.cs).length * f.G.N.S ≤ _
      rw [eS, Nat.mul_comm (evs f.cs).length]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
    show spent [_, _] + f.save ρ ≤ _
    unfold spent; rw [List.map_cons, List.map_singleton, List.sum_cons, List.sum_singleton, m]
    show _ ≤ U.base + U.G.N.S * U.age + (2 * f.base + U.G.N.S * (evs f.cs).length + f.save ρ)
    omega

theorem Tree.Ok.finish_sum (hW : W.Ok b) (hn : Nice W.n G.N.S) : ∀ {t : Tree} {d e : ℤ}, t.Ok (quota W.n G.N.S) W G τ D False d e →
    (t.finish (paper (quota W.n G.N.S)) τ D).sum (Part.coin ρ (coinC ρ W.n G.N.S)) ≤ t.sum (Part.coin ρ (coinC ρ W.n G.N.S)) := by
  have one : ∀ {U : Part}, Fit (quota W.n G.N.S) W G τ D False U → U.Good G.N → (U.finish (paper (quota W.n G.N.S)) τ D).coin ρ (coinC ρ W.n G.N.S) ≤ U.coin ρ (coinC ρ W.n G.N.S) := fun {U} f g => by
    have := coin_finish (ρ := ρ) (τ := τ) (D := D) (f.fine hW hn g)
    unfold coinC; rwa [f.same.1] at this
  intro t
  induction t with
  | leaf U =>
    rintro d e h
    obtain ⟨f, g⟩ := h.good U (List.mem_singleton.2 rfl)
    unfold Tree.finish; rw [Tree.sum_leaf, Tree.sum_leaf]; exact one f g
  | cross U lo hi ih ih' =>
    rintro d e h
    obtain ⟨f, g⟩ := h.good U List.mem_cons_self
    obtain ⟨-, -, -, y, a, a'⟩ := h
    unfold Tree.finish; rw [Tree.sum_cross, Tree.sum_cross]
    exact Nat.add_le_add (one f g) (Nat.add_le_add (ih a) (ih' a'))

theorem deads_cons (U : Part) (Us : List Part) : deads D (U :: Us) = (if U.sus.isSome then U.jobs D else []) ++ deads D Us := by
  unfold deads; rw [List.filter_cons]; split_ifs <;> simp

theorem deads_append (A B : List Part) : deads D (A ++ B) = deads D A ++ deads D B := by unfold deads; rw [List.filter_append, List.flatMap_append]

theorem points_len (f : Fix) : f.points.length ≤ f.G.Z.length + (evs f.cs).length := after_len _ _

/-- **A save adds nothing**: the units that are gone, and the new tree, are covered by the coins of the old tree. -/
theorem tree_renew {c : ℕ} : ∀ {t : Tree} {d e : ℤ}, t.Ok u W G τ D True d e → e - d < 2 ^ ℓ →
    spent (deads D t.parts) + (t.renew D G).sum (Part.coin (4 * (ℓ + 1)) c) ≤ t.sum (Part.coin (4 * (ℓ + 1)) c) := by
  intro t
  induction t with
  | leaf U =>
    rintro d e h hl
    obtain ⟨f, g⟩ := h.good U (List.mem_singleton.2 rfl)
    have s := spent_le (ρ := 4 * (ℓ + 1)) (c := c) f g
    obtain ⟨⟨rfl, rfl⟩, -⟩ := h
    show spent (deads D [U]) + _ ≤ _
    rw [deads_cons, Tree.sum_leaf]
    unfold Tree.renew
    cases hs : U.sus with
    | none => rw [Tree.sum_leaf, coin_renew]; simp [deads, spent]
    | some q =>
      rw [hs] at s
      have B := build_coin (G := G) (D := D) (ρ := 4 * (ℓ + 1)) (c := c) (U.G.I.e - U.G.I.d).toNat ℓ (Z := q.points) hl
      have P := Nat.mul_le_mul_left (4 * (ℓ + 1)) (points_len q)
      have e : q.save (4 * (ℓ + 1)) = 4 * (ℓ + 1) + 4 * (ℓ + 1) * (q.G.Z.length + (evs q.cs).length) + q.G.N.g * q.G.src.length + q.G.N.S ^ 2 := by unfold Fix.save; ring
      simp only [Option.isSome_some, if_true]
      rw [show deads D [] = [] from rfl, List.append_nil]
      dsimp only at s ⊢
      omega
  | cross U lo hi ih ih' =>
    rintro d e h hl
    obtain ⟨f, g⟩ := h.good U List.mem_cons_self
    have s := spent_le (ρ := 4 * (ℓ + 1)) (c := c) f g
    obtain ⟨r, -, -, y, a, a'⟩ := h
    have i := ih a (by omega)
    have i' := ih' a' (by omega)
    show spent (deads D (U :: (lo.parts ++ hi.parts))) + _ ≤ _
    rw [deads_cons, deads_append, spent_append, spent_append]
    unfold Tree.renew
    rw [Tree.sum_cross, Tree.sum_cross]
    have k : spent (if U.sus.isSome then U.jobs D else []) + (Tree.recross D G U).coin (4 * (ℓ + 1)) c ≤ U.coin (4 * (ℓ + 1)) c := by
      unfold Tree.recross
      cases hs : U.sus with
      | none => dsimp only; rw [coin_renew]; simp [spent]
      | some q =>
        rw [hs] at s
        have P := points_len q
        have o := (f.old q hs).2
        have eS : q.G.N.S = G.N.S := by rw [o.made]; exact congrArg Nums.S f.same.1
        have e : q.save (4 * (ℓ + 1)) = 4 * (ℓ + 1) + 4 * (ℓ + 1) * (q.G.Z.length + (evs q.cs).length) + q.G.N.g * q.G.src.length + G.N.S ^ 2 := by unfold Fix.save; rw [eS]; ring
        have P' : 1 * (q.G.Z.length + (evs q.cs).length) ≤ 4 * (ℓ + 1) * (q.G.Z.length + (evs q.cs).length) := Nat.mul_le_mul_right _ (by omega)
        simp only [Option.isSome_some, if_true]
        dsimp only at s ⊢
        rw [coin_new, if_pos rfl]
        omega
    omega

/-! ### The whole group -/

def State.coins (ρ c : ℕ) (s : State) : ℕ := spent s.old + s.tree.sum (Part.coin ρ c) + (s.start.toList.map (Part.coin ρ c)).sum

theorem coin_start {Z : List PaperText.Below.Pt} {c : ℕ} : (startOf G D Z).coin ρ c = 1 + Z.length + G.N.g * G.src.length := by
  unfold startOf; split_ifs <;> (unfold Part.coin Part.age Part.base Job.base evs; simp)

theorem coins_birth {c : ℕ} (hl : r.G.I.e - r.G.I.d < 2 ^ ℓ) : (State.birth r.G).coins (4 * (ℓ + 1)) c ≤ (4 * (ℓ + 1) + 2) * (1 + r.G.Z.length + r.G.N.g * r.G.src.length) := by
  have B := build_coin (G := r.G) (D := r.G.I.D₀) (ρ := 4 * (ℓ + 1)) (c := c) (r.G.I.e - r.G.I.d).toNat ℓ (Z := r.G.Z) hl
  have s : ((State.birth r.G).start.toList.map (Part.coin (4 * (ℓ + 1)) c)).sum ≤ 1 + r.G.Z.length + r.G.N.g * r.G.src.length := by
    unfold State.birth; dsimp only
    split_ifs
    · exact Nat.zero_le _
    · simp only [Option.toList_some, List.map_singleton, List.sum_singleton]; rw [coin_start]
  have e : (4 * (ℓ + 1) + 2) * (1 + r.G.Z.length + r.G.N.g * r.G.src.length) = 4 * (ℓ + 1) + 4 * (ℓ + 1) * r.G.Z.length + 4 * (ℓ + 1) * (r.G.N.g * r.G.src.length) + 2 * (1 + r.G.Z.length + r.G.N.g * r.G.src.length) := by ring
  unfold State.coins
  rw [e]
  have o : spent (State.birth r.G).old = 0 := rfl
  have t : (State.birth r.G).tree = build r.G r.G.I.D₀ (r.G.I.e - r.G.I.d).toNat r.G.I.d r.G.I.e r.G.Z := rfl
  rw [o, t]; omega

end RangeLIS.Short.Clock
