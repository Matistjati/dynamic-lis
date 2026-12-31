import RangeLIS.Short.PlanChild

/-!
# Short proof, contract 12: the parts of a calculation as programs

**Paper:** `sec:periods` ("for each unit that the event concerns"; "for each unit with an event in the period").

A calculation keeps its groups (`Seat`) and, for a low calculation or a crossing, its leg calculations (`Chair`), each with the number `k` of events since its own last save.  A command goes to a part exactly as `thin` says.
**`seat_play`, `chair_play`** (proved): the state of a part is that of the life `Life.child`.  With `child_right` this is all that is needed to use the claims of the part.

| words of the text | here |
|---|---|
| "in each calculation one group": a command costs one step for each part, and the parts it concerns act | `Seat.step`, `Chair.step`, `stepsT` |
| "If `k_c = 0`, nothing has changed, and we need no helper" | `Seat.view`, `Chair.side`: the still view |
| "their terms take the place of the old ones"; "one ordinary term" for a suspended unit | `Seat.new`: the names of the terms that the last command made |
-/

set_option autoImplicit false

namespace RangeLIS.Short

open Steps
open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve.Ind (Truth Place Seed)

/-- A group in a calculation. -/
structure Seat (A : GMaker) where
  G : Given
  s : A.State
  k : ℕ
  new : List ℕ

/-- A part with one matrix. -/
structure Chair (A : SMaker) where
  G : Given
  s : A.State
  k : ℕ

/-- What a part does with a command of its parent: the command for it, and its new number of events. -/
def hears (sd : Seed) (g : Bool) (J : Place) (k : ℕ) : Cmd → Option (Cmd × ℕ)
  | .event v => (toward sd.X sd.n g J v).map fun v' => (.event v', k + 1)
  | .finish => if k = 0 then none else some (.finish, k)
  | .renew => if k = 0 then none else some (.renew, 0)

def Seat.step {A : GMaker} (sd : Seed) (g : Bool) (D : ℕ) (c : Cmd) (x : Seat A) : Steps (Seat A) := do
  tick
  match hears sd g x.G.I x.k c with
  | some (c', k') =>
    let r ← A.act x.s D c'
    return ⟨x.G, r.1, k', r.2⟩
  | none => return { x with new := [] }

def Chair.step {A : SMaker} (sd : Seed) (g : Bool) (D : ℕ) (c : Cmd) (x : Chair A) : Steps (Chair A) := do
  tick
  match hears sd g x.G.I x.k c with
  | some (c', k') =>
    let r ← A.act x.s D c'
    return ⟨x.G, r, k'⟩
  | none => return x

/-- Through a list of parts. -/
def stepsT {α β : Type} (f : α → Steps β) : List α → Steps (List β)
  | [] => do tick; return []
  | x :: l => do
    let y ← f x
    let r ← stepsT f l
    return y :: r

/-- The view of a group: still, if no event has concerned it since the last save. -/
def Seat.view {A : GMaker} (x : Seat A) : GView := if x.k = 0 then (A.view x.s).still else A.view x.s
def Chair.side {A : SMaker} (x : Chair A) : Side := if x.k = 0 then (A.side x.s).still else A.side x.s

/-- Birth of a part. -/
def seatT (A : GMaker) (G : Given) : Steps (Seat A) := do
  let s ← A.birth G
  let js ← (A.view s).all
  return ⟨G, s, 0, js⟩
def chairT (A : SMaker) (G : Given) : Steps (Chair A) := do
  let s ← A.birth G
  return ⟨G, s, 0⟩

/-! ### The parts live as `Life.child` says -/

/-- `gplay` of a longer list, in terms of the last command. -/
theorem gplay_append (A : GMaker) (G : Given) (now now' : ℕ) (cs cs' : List (ℕ × Cmd)) : ∀ k ≤ cs.length, (⟨G, cs ++ cs', now'⟩ : Life).gplay A k = (⟨G, cs, now⟩ : Life).gplay A k
  | 0, _ => rfl
  | k + 1, h => by
    show (match (cs ++ cs')[k]? with | some c => _ | none => _) = (match cs[k]? with | some c => _ | none => _)
    rw [List.getElem?_append_left (by omega), gplay_append A G now now' cs cs' k (by omega)]

theorem splay_append (A : SMaker) (G : Given) (now now' : ℕ) (cs cs' : List (ℕ × Cmd)) : ∀ k ≤ cs.length, (⟨G, cs ++ cs', now'⟩ : Life).splay A k = (⟨G, cs, now⟩ : Life).splay A k
  | 0, _ => rfl
  | k + 1, h => by
    show (match (cs ++ cs')[k]? with | some c => _ | none => _) = (match cs[k]? with | some c => _ | none => _)
    rw [List.getElem?_append_left (by omega), splay_append A G now now' cs cs' k (by omega)]

theorem gplay_snoc (A : GMaker) (G : Given) (now now' : ℕ) (cs : List (ℕ × Cmd)) (c : ℕ × Cmd) :
    (⟨G, cs ++ [c], now'⟩ : Life).gplay A (cs.length + 1) = (A.act ((⟨G, cs, now⟩ : Life).gplay A cs.length) c.1 c.2).val.1 := by
  show (match (cs ++ [c])[cs.length]? with | some c => _ | none => _) = _
  rw [gplay_append A G now now' cs [c] _ le_rfl]; simp

theorem splay_snoc (A : SMaker) (G : Given) (now now' : ℕ) (cs : List (ℕ × Cmd)) (c : ℕ × Cmd) :
    (⟨G, cs ++ [c], now'⟩ : Life).splay A (cs.length + 1) = (A.act ((⟨G, cs, now⟩ : Life).splay A cs.length) c.1 c.2).val := by
  show (match (cs ++ [c])[cs.length]? with | some c => _ | none => _) = _
  rw [splay_append A G now now' cs [c] _ le_rfl]; simp

/-- The flag of `thin` after a list of commands. -/
def flagOf (F : Ev → Option Ev) (b : Bool) : List (ℕ × Cmd) → Bool
  | [] => b
  | (_, .event v) :: l => flagOf F (b || (F v).isSome) l
  | (_, .finish) :: l => flagOf F b l
  | (_, .renew) :: l => flagOf F false l

theorem thin_append (F : Ev → Option Ev) : ∀ (l l' : List (ℕ × Cmd)) (b : Bool), thin F b (l ++ l') = thin F b l ++ thin F (flagOf F b l) l'
  | [], _, _ => rfl
  | (D, .event v) :: l, l', b => by
    cases h : F v with
    | none => simp [thin, flagOf, h, thin_append F l l' b]
    | some w => simp [thin, flagOf, h, thin_append F l l' true]
  | (D, .finish) :: l, l', b => by cases b <;> simp [thin, flagOf, thin_append F l l']
  | (D, .renew) :: l, l', b => by cases b <;> simp [thin, flagOf, thin_append F l l' false]

theorem flagOf_append (F : Ev → Option Ev) : ∀ (l l' : List (ℕ × Cmd)) (b : Bool), flagOf F b (l ++ l') = flagOf F (flagOf F b l) l'
  | [], _, _ => rfl
  | (_, .event _) :: l, l', _ => flagOf_append F l l' _
  | (_, .finish) :: l, l', _ => flagOf_append F l l' _
  | (_, .renew) :: l, l', _ => flagOf_append F l l' _

/-- The parts after a list of commands. -/
def Seat.run {A : GMaker} (sd : Seed) (g : Bool) (x : Seat A) (l : List (ℕ × Cmd)) : Seat A := l.foldl (fun x c => (x.step sd g c.1 c.2).val) x
def Chair.run {A : SMaker} (sd : Seed) (g : Bool) (x : Chair A) (l : List (ℕ × Cmd)) : Chair A := l.foldl (fun x c => (x.step sd g c.1 c.2).val) x

/-- **A group of a calculation is played as its life says**, and `k` is positive exactly if an event has concerned it since its last save. -/
theorem seat_play (A : GMaker) (sd : Seed) (g : Bool) (G : Given) (now : ℕ) (js : List ℕ) (l : List (ℕ × Cmd)) :
    let F := toward sd.X sd.n g G.I; let x := (⟨G, (A.birth G).val, 0, js⟩ : Seat A).run sd g l
    x.G = G ∧ x.s = (⟨G, thin F false l, now⟩ : Life).gplay A (thin F false l).length ∧ (flagOf F false l = decide (0 < x.k)) := by
  intro F
  induction l using List.reverseRecOn with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | append_singleton l c ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    obtain ⟨D, c⟩ := c
    set y := (⟨G, (A.birth G).val, 0, js⟩ : Seat A).run sd g l with hy
    have e : (⟨G, (A.birth G).val, 0, js⟩ : Seat A).run sd g (l ++ [(D, c)]) = (y.step sd g D c).val := by rw [hy]; simp [Seat.run]
    show (Seat.run sd g _ (l ++ _)).G = G ∧ (Seat.run sd g _ (l ++ _)).s = _ ∧ _ = decide (0 < (Seat.run sd g _ (l ++ _)).k)
    rw [e, thin_append, flagOf_append, h3]
    have snoc : ∀ c' : Cmd, (⟨G, thin F false l ++ [(D, c')], now⟩ : Life).gplay A ((thin F false l).length + 1) = (A.act y.s D c').val.1 := fun c' => by
      rw [gplay_snoc A G now now, ← h2]
    have hF : toward sd.X sd.n g y.G.I = F := by rw [h1]
    unfold Seat.step hears
    rw [hF]
    cases c with
    | event v => cases hv : F v with
      | none => simp [thin, flagOf, hv, h1, h2]
      | some w => simp [thin, flagOf, hv, h1, snoc]
    | finish => rcases Nat.eq_zero_or_pos y.k with h | h
                · simp [thin, flagOf, h, h1, h2]
                · simp [thin, flagOf, h, h1, snoc, Nat.pos_iff_ne_zero.1 h]
    | renew => rcases Nat.eq_zero_or_pos y.k with h | h
               · simp [thin, flagOf, h, h1, h2]
               · simp [thin, flagOf, h, h1, snoc, Nat.pos_iff_ne_zero.1 h]

theorem chair_play (A : SMaker) (sd : Seed) (g : Bool) (G : Given) (now : ℕ) (l : List (ℕ × Cmd)) :
    let F := toward sd.X sd.n g G.I; let x := (⟨G, (A.birth G).val, 0⟩ : Chair A).run sd g l
    x.G = G ∧ x.s = (⟨G, thin F false l, now⟩ : Life).splay A (thin F false l).length ∧ (flagOf F false l = decide (0 < x.k)) := by
  intro F
  induction l using List.reverseRecOn with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | append_singleton l c ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    obtain ⟨D, c⟩ := c
    set y := (⟨G, (A.birth G).val, 0⟩ : Chair A).run sd g l with hy
    have e : (⟨G, (A.birth G).val, 0⟩ : Chair A).run sd g (l ++ [(D, c)]) = (y.step sd g D c).val := by rw [hy]; simp [Chair.run]
    show (Chair.run sd g _ (l ++ _)).G = G ∧ (Chair.run sd g _ (l ++ _)).s = _ ∧ _ = decide (0 < (Chair.run sd g _ (l ++ _)).k)
    rw [e, thin_append, flagOf_append, h3]
    have snoc : ∀ c' : Cmd, (⟨G, thin F false l ++ [(D, c')], now⟩ : Life).splay A ((thin F false l).length + 1) = (A.act y.s D c').val := fun c' => by
      rw [splay_snoc A G now now, ← h2]
    have hF : toward sd.X sd.n g y.G.I = F := by rw [h1]
    unfold Chair.step hears
    rw [hF]
    cases c with
    | event v => cases hv : F v with
      | none => simp [thin, flagOf, hv, h1, h2]
      | some w => simp [thin, flagOf, hv, h1, snoc]
    | finish => rcases Nat.eq_zero_or_pos y.k with h | h
                · simp [thin, flagOf, h, h1, h2]
                · simp [thin, flagOf, h, h1, snoc, Nat.pos_iff_ne_zero.1 h]
    | renew => rcases Nat.eq_zero_or_pos y.k with h | h
               · simp [thin, flagOf, h, h1, h2]
               · simp [thin, flagOf, h, h1, snoc, Nat.pos_iff_ne_zero.1 h]

end RangeLIS.Short
