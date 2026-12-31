import RangeLIS.Short.UnitPrice

/-!
# Short proof, units, part 22: the bill of one unit

**Paper:** `lem:suspend`, `lem:units` (d): what a unit does is paid by its own work, by its events, and by births.

`money X P`: what has been paid for the unit `P` up to now: `X` for its birth and for each event, twice the prices of its programs, and the same for the structure in its place.  `credit c m P = c m k`: saved for the end of the period, `m = 2` before `finish`, `1` after it, `0` after `renew`.  For each command: price `+ money + credit' ≤ money' + credit`.  `pay`: the steps of a program of a unit with the weights of the names that it gives, and what it costs to write them down.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Clock.Pay

open Steps
open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve.Ind (Place Truth)
open RangeLIS.Curve (revT revT_spec)

variable {b u t τ D D' ω K Λ X e : ℕ} {W : Truth} {G : Given} {A : Makers} {P : Part} {fin : Prop} {κ : Kind} {cs : List (ℕ × Cmd)} {c : ℕ × Cmd} {v : Ev}

/-- What has been paid for a unit. -/
def money (A : Makers) (X : ℕ) (P : Part) : ℕ := X * birthB (P.kind, P.G) + 2 * runA A P.kind P.G P.cs + X * (evs P.cs).length + match P.sus with
  | none => 0
  | some f => X * (evs P.cs).length + 2 * runA A (UPart.fixOf P.kind) f.G f.cs + X * (evs f.cs).length + 2 * X * birthB (UPart.fixOf P.kind, f.G)

/-- What is paid when a suspended unit is replaced. -/
def gone (A : Makers) (X : ℕ) (P : Part) : ℕ := match P.sus with
  | none => 0
  | some f => money A X P + X * (evs f.cs).length + X * birthB (UPart.fixOf P.kind, f.G)

def credit (c m : ℕ) (P : Part) : ℕ := c * m * P.k

/-- The price of names: one step for each and one at the end, and the weights. -/
def toll (V : GView) (js : List ℕ) : ℕ := js.length + 1 + (js.map fun j => wt (V.term j).val).sum

/-- The births of a unit have the prices of the contracts. -/
def Cheap (A : Makers) (K : ℕ) (P : Part) : Prop := A.birth (P.kind, P.G) ≤ K * birthB (P.kind, P.G) ∧ ∀ f, P.sus = some f → A.birth (UPart.fixOf P.kind, f.G) ≤ K * birthB (UPart.fixOf P.kind, f.G)

/-- Each term weighs at least 1. -/
def Heavy (V : GView) : Prop := ∀ j, 1 ≤ wt (V.term j).val

theorem toll_still {V V₀ : GView} (h : OrStill V V₀) (js : List ℕ) : toll V js = toll V₀ js := by
  unfold toll; rw [List.map_congr_left fun j _ => still_wt h j]

theorem toll_heavy {V : GView} (h : Heavy V) (js : List ℕ) : toll V js ≤ 2 * (js.map fun j => wt (V.term j).val).sum + 1 := by
  have : js.length ≤ (js.map fun j => wt (V.term j).val).sum := by
    induction js with
    | nil => exact Nat.zero_le _
    | cons j js ih => rw [List.map_cons, List.sum_cons, List.length_cons]; have := h j; omega
  unfold toll; omega

/-- One command and its names. -/
theorem act_pay (h : Heavy ((A.maker κ).view (run (A.maker κ) G (cs ++ [c])))) : ((A.maker κ).act (run (A.maker κ) G cs) c.1 c.2).cost +
    toll ((A.maker κ).view (run (A.maker κ) G (cs ++ [c]))) ((A.maker κ).act (run (A.maker κ) G cs) c.1 c.2).val.2 ≤ 2 * stepC A κ G cs c + 1 := by
  have := toll_heavy h ((A.maker κ).act (run (A.maker κ) G cs) c.1 c.2).val.2
  unfold stepC; omega

theorem act_step : ((A.maker κ).act (run (A.maker κ) G cs) c.1 c.2).cost ≤ stepC A κ G cs c := Nat.le_add_right _ _

/-! ### The structure in its place -/

theorem sole_state (B : SMaker) (cs : List (ℕ × Cmd)) : (run (soleG B) G cs).points = G.Z.length := by
  induction cs using List.reverseRecOn with
  | nil => show (lenL G.Z).val = _; exact val_lenL _
  | append_singleton cs c ih => rw [run_push]; exact ih

/-- Its names cost a constant and its points. -/
theorem fix_toll {V : GView} (cs cs' : List (ℕ × Cmd)) (h : OrStill V ((A.maker (UPart.fixOf κ)).view (run (A.maker (UPart.fixOf κ)) G cs))) :
    toll V ((A.maker (UPart.fixOf κ)).view (run (A.maker (UPart.fixOf κ)) G cs')).all.val + ((A.maker (UPart.fixOf κ)).view (run (A.maker (UPart.fixOf κ)) G cs')).all.cost ≤ 3 + birthB (UPart.fixOf κ, G) := by
  rw [toll_still h]
  have two : UPart.fixOf κ = .fixLeg ∨ UPart.fixOf κ = .fixTrans := by cases κ <;> simp [UPart.fixOf]
  rcases two with q | q <;> rw [q]
  · show 0 + 1 + 0 + (1 + 0) ≤ _; omega
  · have e : wt (((soleG A.fixTrans).view (run (soleG A.fixTrans) G cs)).term 0).val = 1 + (run (soleG A.fixTrans) G cs).points := rfl
    rw [sole_state] at e
    show 1 + 1 + (wt (((soleG A.fixTrans).view (run (soleG A.fixTrans) G cs)).term 0).val + 0) + (1 + 0) ≤ 3 + (1 + G.Z.length)
    omega

theorem fixKind_eq : P.fixKind = UPart.fixOf P.kind := by unfold Part.fixKind UPart.fixOf; cases P.kind <;> rfl

/-- The view shows the programs that work now. -/
theorem up_some {f : Fix} (h : P.sus = some f) : OrStill (upOf A P τ).view ((A.maker (UPart.fixOf P.kind)).view (run (A.maker (UPart.fixOf P.kind)) f.G f.cs)) := by
  rw [← Part.shows_some (D := 0) h]; exact up_still
theorem up_none (h : P.sus = none) : OrStill (upOf A P τ).view ((A.maker P.kind).view (run (A.maker P.kind) P.G P.cs)) := by
  rw [← Part.shows_none (D := 0) h]; exact up_still

/-- The numbers of the constants. -/
structure Rates (ω K Λ X e : ℕ) : Prop where
  large : 3 * Λ + 4 * K + 2 * (ω * K) + 2 * ω + 8 * e + 20 ≤ X
  small : 20 ≤ e

/-- **Suspend, with the new name.** -/
theorem sole_pay (hW : W.Ok b) (hΛ : Sorts W Λ) (hX : Rates ω K Λ X e) (hs : P.sus = none) (h : (⟨P.G, P.cs, D⟩ : Life).Right W) (h1 : P.G.I.D₀ ≤ τ) (h2 : τ ≤ D) (hc : Cheap A K (P.suspend τ D)) {V : GView} {f : Fix} (hf : (P.suspend τ D).sus = some f) (cs' : List (ℕ × Cmd))
    (hV : OrStill V ((A.maker (UPart.fixOf P.kind)).view (run (A.maker (UPart.fixOf P.kind)) f.G cs'))) :
    ((upOf A P τ).soleT τ).cost + toll V ((upOf A P τ).soleT τ).val.2 + money A X P + e ≤ money A X (P.suspend τ D) := by
  have c0 := suspend_cost (A := A) hW hΛ hs h h1 h2 hc.2 f hf
  have v0 := suspend_val (A := A) hW hs h h1 h2
  have a1 : ((upOf A P τ).soleT τ).val.2 = (upOf A (P.suspend τ D) τ).view.all.val := by rw [← v0]; rfl
  have a2 : ((upOf A P τ).soleT τ).cost = ((upOf A P τ).suspendT τ).cost + ((upOf A (P.suspend τ D) τ).view.all.cost + 0) := by rw [← v0]; rfl
  have a3 := (up_some (A := A) (τ := τ) hf).all
  rw [a1, a2, a3]
  have k0 : (P.suspend τ D).kind = P.kind := rfl
  rw [k0] at a3 ⊢
  have p := fix_toll cs' f.cs hV
  have m : money A X (P.suspend τ D) = money A X P + (X * (evs P.cs).length + 2 * runA A (UPart.fixOf P.kind) f.G f.cs + X * (evs f.cs).length + 2 * X * birthB (UPart.fixOf P.kind, f.G)) := by
    unfold money; rw [hs, hf]; rfl
  rw [m]
  have b1 := birthB_one (UPart.fixOf P.kind, f.G)
  dsimp only at b1
  generalize birthB (UPart.fixOf P.kind, f.G) = B at *
  generalize (evs P.cs).length = o at *
  have l := hX.large
  have m1 : (3 * Λ + K + 6) * B + (e + 4) * B + e * B ≤ X * B := by rw [← Nat.add_mul, ← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have m2 : (2 * Λ + 2) * o ≤ X * o := Nat.mul_le_mul_right _ (by omega)
  have m3 : (e + 4) * 1 ≤ (e + 4) * B := Nat.mul_le_mul_left _ (by omega)
  have m4 : 2 * X * B = X * B + X * B := by ring
  have m5 : 1 * B ≤ X * B := Nat.mul_le_mul_right _ (by omega)
  omega

end RangeLIS.Short.Clock.Pay
