import RangeLIS.Short.ClockJobs

/-!
# Short proof, the bill: the potential of one unit

**Paper:** `lem:suspend`: "The suspension costs `≤ K(S²x + S + Sk)`, and `S + Sk` is paid by these `k ≥ 1` events … Its age is at least `ux/2 ≥ Sx/(4M)`, so `S²x ≤ 4MS·(age)`.  We charge `KS` to each event of its life … the unit that replaces it costs `≤ K S²(x+1)`.  If a leaf is divided, all the new units of its node together cost no more: they have at most `S² + u` points."

`coin U`: what has been spent for a unit (`Job.money`) and what is saved.  A unit in use has saved `c` for each event of its life; a suspended one has saved the price of the units that will replace it.
* `pay`: the savings are enough when a unit is suspended;
* `coin_event`: an event adds at most `S + c + ρ`; `coin_finish`: *Save*, lines 1 to 4, adds nothing.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Clock

open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve.Ind (Place Truth)

/-- **Suspension is paid**: `a` age, `x` size, `Z` points at the birth, `z` at the last save, `k` events since then, `q = g |src|`; `M`, `u` with `S ≤ 2 M u`. -/
theorem pay {S M u x Z z q a k ρ : ℕ} (hS : 1 ≤ S) (hM : 1 ≤ M) (hu : 1 ≤ u) (hx : 1 ≤ x) (hSu : S ≤ 2 * M * u) (hZ : Z ≤ S ^ 2 * x) (hq : q ≤ S) (ha : u * x ≤ 2 * a) (hz : z + k ≤ Z + a) (hk : k ≤ a) :
    2 * (1 + z + q) + S * k + (ρ * (1 + z + k) + q + S ^ 2) ≤ (20 + 6 * ρ) * M * S * a := by
  obtain ⟨m, hm⟩ : ∃ m, m = M * S * a := ⟨_, rfl⟩
  have a1 : 1 ≤ a := by have := Nat.mul_pos hu hx; omega
  have MS : 1 ≤ M * S := Nat.mul_pos hM hS
  have m1 : a ≤ m := by rw [hm]; exact Nat.le_mul_of_pos_left _ MS
  have m2 : S ≤ m := by rw [hm]; calc S = 1 * S * 1 := by ring
      _ ≤ M * S * a := Nat.mul_le_mul (Nat.mul_le_mul_right _ hM) a1
  have m3 : S * k ≤ m := by rw [hm]; calc S * k ≤ S * a := Nat.mul_le_mul_left _ hk
      _ = 1 * S * a := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hM)
  have m4 : S ^ 2 * x ≤ 4 * m := by
    rw [hm]
    calc S ^ 2 * x = S * x * S := by ring
      _ ≤ 2 * M * u * x * S := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hSu)
      _ = 2 * M * S * (u * x) := by ring
      _ ≤ 2 * M * S * (2 * a) := Nat.mul_le_mul_left _ ha
      _ = _ := by ring
  have m5 : S ^ 2 ≤ 4 * m := (Nat.le_mul_of_pos_right _ hx).trans m4
  have r : ρ * (1 + z + k) ≤ ρ * (6 * m) := Nat.mul_le_mul_left _ (by omega)
  have e : (20 + 6 * ρ) * M * S * a = 20 * m + ρ * (6 * m) := by rw [hm]; ring
  rw [e]; omega

/-! ### The coins -/

/-- `1 + m + g |src|` for the structure of lem:fixed. -/
def Fix.base (f : Fix) : ℕ := 1 + f.G.Z.length + f.G.N.g * f.G.src.length

/-- Saved for the units that replace a suspended one: `ρ` for each point, the sources, and `S²` for a crossing. -/
def Fix.save (ρ : ℕ) (f : Fix) : ℕ := ρ * (1 + f.G.Z.length + (evs f.cs).length) + f.G.N.g * f.G.src.length + f.G.N.S ^ 2

def Part.base (U : Part) : ℕ := (⟨U.kind, ⟨U.G, U.cs, 0⟩⟩ : Job).base

/-- **Spent and saved for a unit.** -/
def Part.coin (ρ c : ℕ) (U : Part) : ℕ := U.base + U.G.N.S * U.age + match U.sus with
  | some f => 2 * f.base + U.G.N.S * (evs f.cs).length + f.save ρ
  | none => c * U.age

/-- What a unit has when it can be suspended. -/
structure Part.Fine (M u : ℕ) (U : Part) : Prop where
  S1 : 1 ≤ U.G.N.S
  M1 : 1 ≤ M
  u1 : 1 ≤ u
  Su : U.G.N.S ≤ 2 * M * u
  x1 : 1 ≤ U.G.x
  few : U.G.N.g * U.G.src.length ≤ U.G.N.S
  size : U.G.Z.length ≤ U.G.N.S ^ 2 * U.G.x

variable {ρ M u τ D : ℕ} {U : Part} {v : Ev}

/-- The price of a suspension is there. -/
theorem coin_suspend (h : U.Fine M u) (hs : U.sus = none) (ha : u * U.G.x ≤ 2 * U.age) :
    (U.suspend τ D).coin ρ ((20 + 6 * ρ) * M * U.G.N.S) ≤ U.coin ρ ((20 + 6 * ρ) * M * U.G.N.S) := by
  unfold Part.coin
  rw [hs]
  show U.base + U.G.N.S * U.age + (2 * (1 + (after U.G.Z _).length + U.G.N.g * U.G.src.length) + U.G.N.S * (evs (told _)).length + (ρ * (1 + (after U.G.Z _).length + (evs (told _)).length) + U.G.N.g * U.G.src.length + U.G.N.S ^ 2)) ≤ _
  rw [evs_told]
  refine Nat.add_le_add_left ?_ _
  have a := after_len U.G.Z ((evs U.cs).filter fun v => decide (v.1 ≤ τ))
  have b : ((evs U.cs).filter fun v => decide (v.1 ≤ τ)).length + ((evs U.cs).filter fun v => decide (τ < v.1)).length = U.age := by
    unfold Part.age
    generalize evs U.cs = l
    induction l with
    | nil => rfl
    | cons v l ih =>
      simp only [List.filter_cons, decide_eq_true_eq, List.length_cons]
      by_cases q : v.1 ≤ τ
      · have q' : ¬ τ < v.1 := by omega
        simp only [q, q', if_true, if_false, List.length_cons]; omega
      · have q' : τ < v.1 := by omega
        simp only [q, q', if_true, if_false, List.length_cons]; omega
  exact pay h.S1 h.M1 h.u1 h.x1 h.Su h.size h.few ha (by omega) (by omega)

/-- **An event** adds at most `S + c + ρ`. -/
theorem coin_event (h : U.Fine M u) (ha : U.sus = none → U.age < u * U.G.x) :
    (U.event (paper u) τ D v).coin ρ ((20 + 6 * ρ) * M * U.G.N.S) ≤ U.coin ρ ((20 + 6 * ρ) * M * U.G.N.S) + (U.G.N.S + (20 + 6 * ρ) * M * U.G.N.S + ρ) := by
  cases hs : U.sus with
  | some f =>
    have e : U.event (paper u) τ D v = { U with k := U.k + 1, sus := some { f with cs := f.cs ++ [(D, .event v)] } } := by unfold Part.event; rw [hs]
    have l : (evs (f.cs ++ [(D, .event v)])).length = (evs f.cs).length + 1 := by rw [evs_push, List.length_append]; rfl
    rw [e]; unfold Part.coin; rw [hs]
    show U.base + U.G.N.S * U.age + (2 * f.base + U.G.N.S * (evs (f.cs ++ [(D, .event v)])).length + (ρ * (1 + f.G.Z.length + (evs (f.cs ++ [(D, .event v)])).length) + f.G.N.g * f.G.src.length + f.G.N.S ^ 2)) ≤
      U.base + U.G.N.S * U.age + (2 * f.base + U.G.N.S * (evs f.cs).length + (ρ * (1 + f.G.Z.length + (evs f.cs).length) + f.G.N.g * f.G.src.length + f.G.N.S ^ 2)) + _
    rw [l]
    have e1 : U.G.N.S * ((evs f.cs).length + 1) = U.G.N.S * (evs f.cs).length + U.G.N.S := by ring
    have e2 : ρ * (1 + f.G.Z.length + ((evs f.cs).length + 1)) = ρ * (1 + f.G.Z.length + (evs f.cs).length) + ρ := by ring
    rw [e1, e2]; omega
  | none =>
    have := ha hs
    obtain ⟨V, hV⟩ : ∃ V : Part, V = { U with cs := U.cs ++ [(D, .event v)], k := U.k + 1 } := ⟨_, rfl⟩
    have e : U.event (paper u) τ D v = if (paper u).expire V.age V.G.x then V.suspend τ D else V := by rw [hV]; unfold Part.event; simp only [hs]
    have age : V.age = U.age + 1 := by rw [hV]; unfold Part.age; rw [evs_push, List.length_append]; rfl
    have g1 : V.G = U.G := by rw [hV]
    have g2 : V.base = U.base := by rw [hV]; rfl
    have g4 : V.sus = none := by rw [hV]; exact hs
    have c : V.coin ρ ((20 + 6 * ρ) * M * U.G.N.S) ≤ U.coin ρ ((20 + 6 * ρ) * M * U.G.N.S) + (U.G.N.S + (20 + 6 * ρ) * M * U.G.N.S + ρ) := by
      unfold Part.coin; rw [g4, hs, g1, g2, age]
      dsimp only
      rw [Nat.mul_succ, Nat.mul_succ]; omega
    rw [e]
    split_ifs with q
    · have q' : V.age = u * V.G.x := by simpa [paper] using q
      have := coin_suspend (ρ := ρ) (M := M) (u := u) (U := V) (τ := τ) (D := D) ⟨by rw [g1]; exact h.S1, h.M1, h.u1, by rw [g1]; exact h.Su, by rw [g1]; exact h.x1, by rw [g1]; exact h.few, by rw [g1]; exact h.size⟩ g4 (by omega)
      rw [g1] at this
      exact this.trans c
    · exact c

/-- *Save*, lines 1 to 4: all that this costs has been spent before. -/
theorem coin_finish (h : U.Fine M u) : (U.finish (paper u) τ D).coin ρ ((20 + 6 * ρ) * M * U.G.N.S) ≤ U.coin ρ ((20 + 6 * ρ) * M * U.G.N.S) := by
  have no : ∀ cs : List (ℕ × Cmd), evs (cs ++ [(D, .finish)]) = evs cs := fun cs => by rw [evs_push]; simp [Cmd.event?]
  have one : ∀ (V : Part) (f : Fix), V.sus = some f → ({ V with sus := some { f with cs := f.cs ++ [(D, .finish)] } } : Part).coin ρ ((20 + 6 * ρ) * M * U.G.N.S) = V.coin ρ ((20 + 6 * ρ) * M * U.G.N.S) := fun V f hf => by
    unfold Part.coin; rw [hf]
    show V.base + V.G.N.S * V.age + (2 * f.base + V.G.N.S * (evs (f.cs ++ _)).length + (ρ * (1 + f.G.Z.length + (evs (f.cs ++ _)).length) + _ + _)) = _
    rw [no]; rfl
  unfold Part.finish; dsimp only
  by_cases q : U.sus.isNone ∧ (paper u).tired U.age U.G.x
  · rw [ite_eq_left q]
    have q' : u * U.G.x ≤ 2 * U.age := by simpa [paper] using q.2
    have c := coin_suspend (ρ := ρ) (τ := τ) (D := D) h (Option.isNone_iff_eq_none.1 q.1) q'
    split
    · rename_i f hf; rw [one _ f hf]; exact c
    · rename_i hf; cases hf
  · rw [ite_eq_right q]
    split
    · rename_i f hf; exact (one _ f hf).le
    · rename_i hf
      split_ifs
      · exact le_rfl
      · unfold Part.coin Part.age; dsimp only; rw [no, hf]; exact le_rfl

theorem coin_renew {c : ℕ} : (U.renew D).coin ρ c = U.coin ρ c := by
  unfold Part.renew; split_ifs
  · rfl
  · have : evs (U.cs ++ [(D, .renew)]) = evs U.cs := by rw [evs_push]; simp [Cmd.event?]
    unfold Part.coin Part.age; dsimp only; rw [this]; rfl

end RangeLIS.Short.Clock
