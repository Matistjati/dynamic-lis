import RangeLIS.Short.ClaimsLeg
import RangeLIS.Short.ClockRight

/-!
# Short proof, contract 14: the program of a low calculation

**Paper:** `sec:low-calculation`, lines 1 to 7 of *Save* for one low calculation, `lem:inputs`, `lem:sweep`, the paragraph after `lem:advance`.

**`lowOf kit A Dv`**: from a kit for low desks, the programs of the groups, and the programs `Dv` of a leg calculation, used for the divider profile (one source, turned grid).

| line of the text | here |
|---|---|
| *Event* | `LowState.act`, case `event`: groups, divider, then the terms that suspensions have made |
| *Save*, line 1, 3, 4 for the groups and the divider | case `finish`, first command |
| line 5: "replace the suspended units"; line 7: "*Sweep* its low calculation, with the *new* terms, and *Finish* it" | case `finish`: at once also `renew` for groups and divider, then `kit.sweep` |
| "with the description by at most `2 V'` rectangles at both saves lem:signed, lem:history give the finished helper" | `overT`, stored in `LowState.last` |

**Trap.** The parts of a low rectangle get `finish` *and* `renew` when the rectangle gets `finish`; then nothing is left for its own `renew`.  So the lives of the parts are not `Life.child` for the prefix of the parent that ends with `finish`, but have one `renew` more: `child_ahead`.
-/

set_option autoImplicit false

namespace RangeLIS.Short

open Steps
open RangeLIS.PaperText.Below (Ev turnPt)
open RangeLIS.Curve (Screen Rect rectsT sumScreen full)
open RangeLIS.Curve.Low (turnPtsT)
open RangeLIS.Curve.Ind (Truth Place Seed)

/-- The place of the divider calculation: heights `(d, μ]`, turned. -/
def dividerPlace (sd : Seed) (I : Place) (μ : ℤ) : Place := ⟨!I.g, sd.X - I.b, sd.X - I.a, sd.n - μ, sd.n - I.d, I.D₀⟩

/-- What is given to the divider calculation: one source, the corner. -/
def dividerGivenT (G : Given) : Steps Given := do
  let Z ← filterL (fun c => decide (G.I.d < c.2 ∧ c.2 ≤ G.mid)) G.Z
  let Z ← turnPtsT G.sd.X G.sd.n Z []
  let J := dividerPlace G.sd G.I G.mid
  return ⟨G.N, G.sd, J, Z, [(J.a, J.d)], 0, G.x, 0⟩

/-- The change of the rectangle between two saves, exact: "present minus old" as signed rectangles. -/
def overT (d μ e : ℤ) (old new : List Rect) : Steps (Screen × Curve.BoxTest) := do
  let rs ← mapL (fun x : Rect => (x.1, -x.2)) old
  let rs ← appendL rs new
  let A ← rectsT d (μ - 1) μ e rs
  return (sumScreen [A.testT], A.testT)

/-- **The state of a low calculation.** -/
structure LowState (kit : LowKit) (A : GMaker) (Dv : SMaker) where
  G : Given
  C : CalcData
  seats : Array (Seat A)
  divider : Chair Dv
  st : kit.St
  k : ℕ
  /-- after `finish`: the old reads, and the exact change of the period -/
  last : Option (Curve.Entry × Screen × Curve.BoxTest)

variable {kit : LowKit} {A : GMaker} {Dv : SMaker}

/-- The divider profile `d(x)`, `x ≤ μ`, from the side of the turned leg calculation. -/
def dividerRead (n : ℕ) (r : Curve.Entry) (x : ℤ) : Steps ℤ := r 0 (n - x)

/-- The inputs `ω_i(x) = min(0, d(i) - d(x))`, `d(x) = d(min(x, μ))`. -/
def inputRead (n : ℕ) (μ : ℤ) (r : Curve.Entry) : Curve.Entry := fun i x => do
  tick
  let a ← dividerRead n r (min i μ)
  let b ← dividerRead n r (min x μ)
  return min 0 (a - b)

/-- The helper of the inputs (lem:inputs), prepared for each list that is asked. -/
def LowState.inputs (V : Solvers) (s : LowState kit A Dv) : Side :=
  let n := s.G.sd.n
  let v := s.divider.side
  let Q := V.input n s.G.I.d s.G.I.e s.G.mid v.diff s.k
  ⟨inputRead n s.G.mid v.old, inputRead n s.G.mid v.new, ⟨fun l => do let Q ← Q; Q.points l, fun l => do let Q ← Q; Q.test l⟩, fun _ => return none⟩

def LowState.parts (V : Solvers) (s : LowState kit A Dv) : Parts := ⟨viewAt s.seats, fun f => if f = 0 then s.inputs V else idleSide⟩

def lowBirth (kit : LowKit) (A : GMaker) (Dv : SMaker) (G : Given) : Steps (LowState kit A Dv) := do
  let r ← cutT G.N.g G.I G.Z false [] G.I.d G.mid
  let xs ← seatsT A G r.1 false 0 r.2
  let xs ← toArrayL xs
  let g ← dividerGivenT G
  let v ← chairT Dv g
  let s ← kit.sweep G.sd.n r.1 G.I G.mid (dividerRead G.sd.n v.side.old) (viewAt xs)
  return ⟨G, r.1, xs, v, s, 0, none⟩

def LowState.act (s : LowState kit A Dv) (D : ℕ) (c : Cmd) : Steps (LowState kit A Dv) := do
  let n := s.G.sd.n
  match c with
  | .event _ =>
    let xs ← stepsT (Seat.step s.G.sd s.G.I.g D c) s.seats.toList
    let v ← Chair.step s.G.sd s.G.I.g D c s.divider
    let st ← coldsT (fun st f j τ => kit.cold n st s.C s.G.I f j τ) 1 xs s.st
    let xs ← toArrayL xs
    return { s with seats := xs, divider := v, st := st, k := s.k + 1, last := none }
  | .finish =>
    let xs ← stepsT (Seat.step s.G.sd s.G.I.g D .finish) s.seats.toList
    let v ← Chair.step s.G.sd s.G.I.g D .finish s.divider
    let xs ← stepsT (Seat.step s.G.sd s.G.I.g D .renew) xs
    let v ← Chair.step s.G.sd s.G.I.g D .renew v
    let xs ← toArrayL xs
    let st ← kit.sweep n s.C s.G.I s.G.mid (dividerRead n v.side.old) (viewAt xs)
    let q ← overT s.G.I.d s.G.mid s.G.I.e (kit.rects s.st) (kit.rects st)
    return { s with seats := xs, divider := v, st := st, last := some (kit.read s.st, q) }
  | .renew => return { s with k := 0, last := none }

/-- The scores of the low rectangle at the two dates. -/
def LowState.side (V : Solvers) (s : LowState kit A Dv) : Side := match s.last with
  | some (old, q) => ⟨old, kit.read s.st, q.1, q.2⟩
  | none => let p := kit.read s.st
    if s.k = 0 then ⟨p, p, Curve.calmScreen, fun _ => return some 0⟩
    else ⟨p, p, V.screen s.G.sd.n s.C s.G.I.d s.G.I.e (kit.desk s.st (viewAt s.seats)) (s.parts V) s.k, fun _ => return none⟩

/-- **A low calculation from any kit, any groups and any leg calculation.** -/
def lowWith (V : Solvers) (kit : LowKit) (A : GMaker) (Dv : SMaker) : SMaker := ⟨LowState kit A Dv, lowBirth kit A Dv, LowState.act, LowState.side V⟩
def lowOf (kit : LowKit) (A : GMaker) (Dv : SMaker) : SMaker := lowWith solvers kit A Dv

/-! ### The lives of the parts of a low rectangle -/

/-- The commands for the parts of a low rectangle: `finish` becomes `finish`, `renew`. -/
def ahead : List (ℕ × Cmd) → List (ℕ × Cmd)
  | [] => []
  | (D, .finish) :: l => (D, .finish) :: (D, .renew) :: ahead l
  | (_, .renew) :: l => ahead l
  | c :: l => c :: ahead l

/-- `renew` may come at once. -/
theorem right_ahead {G : Given} {cs : List (ℕ × Cmd)} {W : Truth} {D now : ℕ} (h : (⟨G, cs ++ [(D, .finish)], now⟩ : Life).Right W) (e : D = now) : (⟨G, cs ++ [(D, .finish), (D, .renew)], now⟩ : Life).Right W := by
  have := Clock.Right.push (c := (D, .renew)) h le_rfl h.span.2 e
    (by rw [Place.dated]; simp [Cmd.event?]) (fun _ => rfl) (fun _ => by rw [e]; simp) (fun q => by cases q)
  simpa using this

theorem ahead_alt {l : List (ℕ × Cmd)} (h : Alt l) : ahead l = l ∨ ∃ l' D, l = l' ++ [(D, .finish)] ∧ ahead l = l' ++ [(D, .finish), (D, .renew)] := by
  induction h with
  | nil => exact .inl rfl
  | event D v _ ih =>
    rcases ih with ih | ⟨l', D', e, a⟩
    · exact .inl (by simp [ahead, ih])
    · exact .inr ⟨(D, .event v) :: l', D', by simp [e], by simp [ahead, a]⟩
  | last D => exact .inr ⟨[], D, rfl, rfl⟩
  | save D _ ih =>
    rcases ih with ih | ⟨l', D', e, a⟩
    · exact .inl (by simp [ahead, ih])
    · exact .inr ⟨(D, .finish) :: (D, .renew) :: l', D', by simp [e], by simp [ahead, a]⟩

/-- **The parts of a low rectangle are used rightly.** -/
theorem child_ahead {r : Life} {W : Truth} {k : ℕ} {G : Given} (h : r.Right W) (f : G.Fits W r.G.I.D₀ r.G) :
    (⟨G, thin (toward W.X W.n r.G.I.g G.I) false (ahead (r.cs.take k)), r.date k⟩ : Life).Right W := by
  have form : Form r.cs := ⟨fun k D a => (h.finish k D a).2, h.renew⟩
  have h0 : ∀ D, r.cs[0]? ≠ some (D, .renew) := fun D e => absurd (h.renew 0 D e).1 (by omega)
  have alt : Alt (r.cs.take k) := by simpa using (form.segment (k₁ := k) h0).alt
  have R : (r.child W G 0 k).Right W := child_right h (Nat.zero_le k) h0 f
  have R : (⟨G, thin (toward W.X W.n r.G.I.g G.I) false (r.cs.take k), r.date k⟩ : Life).Right W := R
  rcases ahead_alt alt with e | ⟨l, D, e, a⟩
  · rw [e]; exact R
  have date : D = r.date k := by unfold Life.date; rw [e]; simp
  rw [a, show l ++ [(D, Cmd.finish), (D, .renew)] = l ++ [(D, .finish)] ++ [(D, .renew)] by simp, thin_append]
  rw [e, thin_append] at R
  rw [thin_append, flagOf_append]
  cases b : flagOf (toward W.X W.n r.G.I.g G.I) false l with
  | false => simpa [b, thin, flagOf] using R
  | true =>
    rw [b] at R
    simpa [thin, flagOf] using right_ahead (by simpa [thin] using R) date

end RangeLIS.Short
