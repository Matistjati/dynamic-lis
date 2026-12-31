module

public import RangeLIS.LowerWhole.TapesDefs

/-!
# Consistency of finite tape prefixes

Adding bits cannot change a completed script with a bit to spare. The shorter prefix
charges exactly the smaller of its length and the longer run's tick count.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small RangeLIS.Lower.Final
open RangeLIS.Lower.Rand Finset

namespace Tapes

def Consistent (f : List Bool → Result) : Prop :=
  ∀ u v, (f u).2 = min u.length (f (u ++ v)).2 ∧
    ((f u).2 < u.length → f (u ++ v) = f u)

theorem Consistent.cert {f : List Bool → Result} (hf : Consistent f) {j r : ℕ}
    (u v : List Bool) (hc : Cert f j r u) : Cert f j r (u ++ v) := by
  unfold Cert
  rw [(hf u v).2 hc.1, List.length_append]
  exact ⟨hc.1.trans_le (Nat.le_add_right _ _), hc.2⟩

namespace Machine

variable (D : Machine)

def left : D.Live → ℕ
  | none => 0
  | some (_, u) => u.length

def extend (v : List Bool) : D.Live → D.Live
  | none => none
  | some (s, u) => some (s, u ++ v)

/-- Relation between two evaluations of the same request. -/
def Coupled (m : ℕ) (v : List Bool) (x y : Reply D.Live) : Prop :=
  x.2 + D.left x.1.2 = m ∧ x.2 ≤ y.2 ∧
    (x.2 < m → y.1.1 = x.1.1 ∧ y.1.2 = D.extend v x.1.2 ∧ y.2 = x.2)

theorem sim_coupled (v : List Bool) : ∀ (u : List Bool) (q : D.Work),
    D.Coupled u.length v (D.simulate q u) (D.simulate q (u ++ v))
  | [], _ => by simp [Coupled, simulate, left]
  | b :: u, q => by
    rw [List.cons_append, simulate, simulate]
    cases h : D.tick q b with
    | inr r =>
      rcases r with ⟨y, s⟩
      simp [Coupled, left, extend, Nat.add_comm]
    | inl q' =>
      obtain ⟨e, le, fin⟩ := sim_coupled v u q'
      simp only [Coupled, List.length_cons]
      refine ⟨by omega, by omega, ?_⟩
      intro hx
      obtain ⟨h1, h2, h3⟩ := fin (by omega)
      exact ⟨h1, h2, congrArg (· + 1) h3⟩

theorem next_coupled (v : List Bool) (s : D.Live) (o : WOp) :
    D.Coupled (D.left s) v (D.next s o) (D.next (D.extend v s) o) := by
  rcases s with _ | ⟨s, u⟩
  · simp [Coupled, left, extend, next]
  · exact D.sim_coupled v u (D.request s o)

/-- Combine the charge of a request and the charge of its continuation. -/
def prepend (showBit : Bool) (x : Reply D.Live) (f : D.Live → Result) : Result :=
  let t := f x.1.2
  (if showBit then x.1.1 :: t.1 else t.1, x.2 + t.2)

def Stable (m : ℕ) (x y : Result) : Prop :=
  x.2 = min m y.2 ∧ (x.2 < m → y = x)

theorem prepend_stable {m : ℕ} {v : List Bool} {x y : Reply D.Live}
    (h : D.Coupled m v x y) (showBit : Bool) (f : D.Live → Result)
    (ih : ∀ s, Stable (D.left s) (f s) (f (D.extend v s))) :
    Stable m (D.prepend showBit x f) (D.prepend showBit y f) := by
  obtain ⟨e, le, fin⟩ := h
  obtain ⟨he, ht⟩ := ih x.1.2
  simp only [Stable, prepend]
  by_cases hx : x.2 < m
  · obtain ⟨h1, h2, h3⟩ := fin hx
    rw [h1, h2, h3]
    refine ⟨by omega, fun h => ?_⟩
    rw [ht (by omega)]
  · exact ⟨by omega, fun h => by omega⟩

theorem play_stable (a : Bool) (v : List Bool) : ∀ (ops : List WOp) (s : D.Live),
    Stable (D.left s) (play D.next a s ops) (play D.next a (D.extend v s) ops)
  | [], _ => by simp [Stable, play]
  | o :: os, s => D.prepend_stable (D.next_coupled v s o) (emits a o)
      (fun s => play D.next a s os) (play_stable a v os)

/-- All prefixes evaluate the same computation until their individual timeouts. -/
theorem consistent (K : ℕ) (a : List ℤ) (automatic : Bool) (ops : List WOp) :
    Consistent (D.trace K a automatic ops) :=
  fun u v => D.prepend_stable (D.sim_coupled v u (D.start K a)) false
    (fun s => play D.next automatic s ops) (D.play_stable automatic v ops)

end Machine

end Tapes
end RangeLIS.Lower.Whole
