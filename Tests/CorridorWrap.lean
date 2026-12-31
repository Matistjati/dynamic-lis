module

public import RangeLIS.Headline.Corridor
public meta import RangeLIS.Headline.Corridor

/-!
# Test of the wrapper (`Corridor/WrapDefs.lean`) against brute force. Not part of the library.

`S` is a brute-force `SnapAlg` that also refuses what `SnapAlg.Good` does not promise: a list with a repeated cell or a cell outside the
array gets a wrong answer. Steps declared: `(n + 1) Φ` for making, `(1 + e) Φ` for asking, `Φ = 7`. Checked for periods from 1 to more than
the number of assignments: every answer; age, snapshot and number of changed cells against `snapAt`, `changed`; every bound of
`Corridor/Wrap.lean`. Wrong variants that must be caught: a snapshot taken before the write; a list that keeps the content of the first assignment;
no marks; marks that are not cleared. Slow variants that must break a bound: a snapshot at every assignment; the list without marks.
At the end: the hypothesis of the final theorem can be satisfied, and the axioms.
-/

@[expose] public section

open RangeLIS RangeLIS.Corridor RangeLIS.Corridor.Wrap Steps

def Φ₀ : ℕ := 7

def brute : SnapAlg where
  St := Arr
  build a := ⟨a, (a.length + 1) * Φ₀⟩
  ask a ch l r := ⟨if (ch.map Prod.fst).Nodup ∧ ∀ c ∈ ch, c.1 < a.length then rangeLis (opsApply a ch) l r else 999,
    (1 + ch.length) * Φ₀⟩

/-- The snapshot is taken before the write. -/
def stale (W : State brute) (x : ℕ) (v : Option ℤ) : State brute :=
  let R := (assign brute W x v).val
  if R.age = 0 then { R with inst := W.arr.toList } else R

/-- No marks: a cell is put into the list at every assignment. -/
def unmarked (W : State brute) (x : ℕ) (v : Option ℤ) : State brute :=
  let R := (assign brute W x v).val
  if R.age = 0 then R else { R with dirty := x :: W.dirty }

/-- The marks stay when a new snapshot is taken. -/
def keptMarks (W : State brute) (x : ℕ) (v : Option ℤ) : State brute :=
  let R := (assign brute W x v).val
  if R.age = 0 then { R with mark := W.mark } else R

def rnd (s : ℕ) : ℕ := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

#eval show IO Unit from do
  let mut s := 5; let mut asked := 0; let mut bad := 0; let mut rebuilds := 0; let mut outside := 0; let mut again := 0
  let mut b1 := 0; let mut b2 := 0; let mut b3 := 0; let mut b4 := 0; let mut cost := 0; let mut form := 0; let mut big := 0; let mut slow1 := 0; let mut slow2 := 0
  for i in [0:240] do
    let n := i % 9
    let E := [1, 2, 3, 5, n + 1, 1000, 0].getD (i % 7) 1
    let per := if E = 0 then rootPer else fixed E
    let E := if E = 0 then Nat.sqrt n + 1 else E
    let mut a : Arr := []
    for _ in [0:n] do
      s := rnd s
      a := (if s / 2 ^ 20 % 5 = 0 then none else some ((s / 2 ^ 30 % 7 : ℕ) - 3 : ℤ)) :: a
    let a₀ := a
    let B := build brute per a
    if B.cost > (n + 1) * (Φ₀ + 7) then cost := cost + 1
    let mut W := B.val
    let mut W1 := W; let mut W2 := W; let mut W3 := W; let mut first : List (ℕ × Option ℤ) := []
    let mut ops : List (ℕ × Option ℤ) := []
    let mut sum := 0; let mut sum1 := 0
    for _ in [0:17] do
      s := rnd s; let x := s / 2 ^ 20 % (n + 1)
      if x = n then outside := outside + 1
      s := rnd s
      let v : Option ℤ := if s / 2 ^ 20 % 5 = 0 then none else some ((s / 2 ^ 30 % 7 : ℕ) - 3 : ℤ)
      a := a.set x v
      let c := (assign brute W x v).cost
      if x ∈ W.dirty then again := again + 1
      W := (assign brute W x v).val
      W1 := stale W1 x v; W2 := unmarked W2 x v; W3 := keptMarks W3 x v
      ops := ops ++ [(x, v)]
      sum := sum + c
      sum1 := sum1 + (assign brute { W with period := 1 } x v).cost
      if sum1 > ops.length * ((n / E + 1) * (Φ₀ + 6)) then slow1 := slow1 + 1
      first := if W.age = 0 then [] else if x < n ∧ x ∉ first.map Prod.fst then (x, v) :: first else first
      if W.age = 0 then rebuilds := rebuilds + 1
      -- the form of the state
      let e := changed E n ops
      if e ≥ 3 then big := big + 1
      if W.age ≠ ops.length % E ∨ (show Arr from W.inst) ≠ opsApply a₀ (ops.take (snapAt E ops)) ∨ W.arr.toList ≠ a ∨ W.dirty.length ≠ e ∨
          W.dirty.toFinset ≠ touched n (ops.drop (snapAt E ops)) ∨ e ≥ E then form := form + 1
      -- the bounds
      if c > (if ops.length % E = 0 then (n + 1) * (Φ₀ + 5) else 3) ∨ sum > ops.length * ((n / E + 1) * (Φ₀ + 6)) ∨
          total brute per a₀ ops ≠ sum ∨ memory brute per a₀ ops > (n + 1) * (Φ₀ + 8) + 3 * E then cost := cost + 1
      for l in [0:n + 1] do for r in [0:n + 1] do
        asked := asked + 1
        let right := rangeLis a l r
        let q := query brute W l r
        if q.val ≠ right then bad := bad + 1
        if q.cost > (1 + e) * (Φ₀ + 2) then cost := cost + 1
        if (query brute W2 l r).cost > (1 + e) * (Φ₀ + 2) then slow2 := slow2 + 1
        if (query brute W1 l r).val ≠ right then b1 := b1 + 1
        if (query brute W2 l r).val ≠ right then b2 := b2 + 1
        if (query brute W3 l r).val ≠ right then b3 := b3 + 1
        if (brute.ask W.inst first l r).val ≠ right then b4 := b4 + 1
  IO.println s!"{asked} queries, {bad} wrong; {form} states of a wrong form, {cost} bounds broken; {rebuilds} rebuilds, \
    {outside} assignments outside, {again} to a cell in the list, {big} states with 3 or more changed cells; \
    caught: old snapshot {b1}, no marks {b2}, kept marks {b3}, first content {b4}; slow: every time {slow1}, no marks {slow2}"
  unless bad = 0 ∧ form = 0 ∧ cost = 0 ∧ rebuilds > 500 ∧ outside > 200 ∧ again > 200 ∧ big > 200 ∧ b1 > 100 ∧ b2 > 100 ∧ b3 > 100 ∧
    b4 > 100 ∧ slow1 > 100 ∧ slow2 > 100 do throw (IO.userError "FAILED")

/-- `SnapAlg.Good` is about the steps that `S` declares: brute force that declares none satisfies it. So the final theorem is not vacuous, and it
says nothing about the time of an `S` whose own steps have not been checked (`Checks/Charges.lean`). -/
def free : SnapAlg where
  St := Arr
  build a := pure a
  ask a ch l r := pure (rangeLis (opsApply a ch) l r)

example : free.Good (Phi 0) := fun _ => ⟨Nat.zero_le _, fun _ _ _ _ _ => ⟨rfl, Nat.zero_le _⟩⟩
