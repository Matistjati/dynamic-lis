import Tests.Short.LegRunToys

/-!
# The whole program against brute force, part 1: what is true

Tables by patience sorting, and the comparison of a `Side` and of a `GView` with the truth.  All codes that are returned are errors; a window of rows and columns that depends on a seed is looked at, not everything.
-/

set_option autoImplicit false

namespace RangeLIS.Short.Whole

open RangeLIS.PaperText.Below (Ev)
open RangeLIS.Curve (Box)
open RangeLIS.Curve.Ind (Place Seed)

abbrev P2 := PaperText.Below.Pt

def next (s : ℕ) : ℕ := (s * 1103515245 + 12345) % 2 ^ 31
/-- A number below `k`. -/
def draw (s k : ℕ) : ℕ := (next (next s) / 2 ^ 11) % (max k 1)

/-- The first index with `t[i] ≥ h`. -/
def lower (t : Array ℤ) (h : ℤ) : ℕ := Id.run do
  let mut lo := 0
  let mut hi := t.size
  for _ in [0:40] do
    if lo < hi then
      let m := (lo + hi) / 2
      if t.getD m 0 < h then lo := m + 1 else hi := m
  return lo

/-- Tails of the points (by slots) in slots `(s, b]`, heights `> h`. -/
def tails (Z : List P2) (s h b : ℤ) : Array ℤ := Id.run do
  let mut t : Array ℤ := #[]
  for c in Z do
    if s < c.1 && c.1 ≤ b && h < c.2 then
      let i := lower t c.2
      if i < t.size then t := t.set! i c.2 else t := t.push c.2
  return t

/-- The extended leg from `v` to `(b, z)` for `z = c₀, …`, `k` values. -/
def legRow (Ω : ℤ) (Z : List P2) (b : ℤ) (v : P2) (c₀ : ℤ) (k : ℕ) : Array ℤ :=
  let t := tails Z v.1 v.2 b
  (Array.range k).map fun i : ℕ => let z := c₀ + (i : ℤ); if v.2 ≤ z then (lower t (z + 1) : ℤ) else -Ω * (v.2 - z)

/-- The extended first legs from `(a, x)` to `v` for `x = r₀, …`. -/
def firstCol (Ω : ℤ) (Z : List P2) (a : ℤ) (v : P2) (r₀ : ℤ) (k : ℕ) : Array ℤ :=
  let Z' := Z.reverse.map fun c => ((1 - c.1, 1 - c.2) : P2)
  let t := tails Z' (-v.1) (-v.2) (-a)
  (Array.range k).map fun i : ℕ => let x := r₀ + (i : ℤ); if x ≤ v.2 then (lower t (-x + 1) : ℤ) else -Ω * (x - v.2)

abbrev Tab := Array (Array ℤ)
def Tab.at (T : Tab) (i j : ℕ) : ℤ := (T.getD i #[]).getD j 0

/-- A window of at most `w` numbers in `lo … hi`. -/
def window (w : ℕ) (lo hi : ℤ) (s : ℕ) : ℤ × ℕ :=
  let m := (hi - lo + 1).toNat
  if m ≤ w then (lo, m) else (lo + (draw s (m - w + 1) : ℕ), w)

/-- The errors of a side on the window with the corner `(r₀, c₀)`; `A`: at the last save, `B`: now.  The number: flags where the change is constant. -/
def checkSide (sd : Side) (r₀ c₀ : ℤ) (A B : Tab) (fin : Bool) (seed : ℕ) : List String × ℕ × ℕ := Id.run do
  let R := A.size
  let C := (A.getD 0 #[]).size
  if R = 0 || C = 0 then return ([], 0, 0)
  let mut e : List String := []
  let mut moved := 0
  for i in [0:R] do
    for j in [0:C] do
      if A.at i j ≠ B.at i j then moved := moved + 1
      if (sd.old (r₀ + i) (c₀ + j)).val ≠ A.at i j then e := "old" :: e
      if fin then if (sd.new (r₀ + i) (c₀ + j)).val ≠ B.at i j then e := "new" :: e
  let D := fun (i j : ℕ) => B.at i j - A.at i j
  let mut s := next seed
  -- a monotone list of points
  for q in [seed / 4096 % 2:seed / 4096 % 2 + 1] do
    let mut l : List (ℕ × ℕ) := []
    let mut i := 0
    let mut j := 0
    for _ in [0:R + C + 4] do
      if i < R ∧ j < C then
        l := (i, j) :: l
        s := next s
        let k := draw s 5
        if k = 0 then i := i + 1 + q else if k = 1 then j := j + 1 + q else if k = 2 then (i, j) := (i + 1, j + 1) else if k = 3 then j := j + 1
    let l' := l.reverse
    if (sd.diff.points (l'.map fun x => ((r₀ + x.1, c₀ + x.2) : ℤ × ℤ))).val ≠ l'.map fun x => D x.1 x.2 then e := "points" :: e
  -- a monotone list of boxes, which may touch
  let mut flags := 0
  for q in [seed / 8192 % 2:seed / 8192 % 2 + 1] do
    let mut l : List (ℕ × ℕ × ℕ × ℕ) := []
    let mut i := 0
    let mut j := 0
    for _ in [0:R + C] do
      if i < R ∧ j < C then
        s := next s
        let i' := min (R - 1) (i + draw s (2 + 3 * q))
        s := next s
        let j' := min (C - 1) (j + draw s (2 + 3 * q))
        l := (i, i', j, j') :: l
        s := next s
        i := i' + draw s 2
        s := next s
        j := j' + draw s 2
    let bs := l.reverse
    let mk := fun (x : ℕ × ℕ × ℕ × ℕ) => (⟨r₀ + x.1, r₀ + x.2.1, c₀ + x.2.2.1, c₀ + x.2.2.2⟩ : Box)
    let os := (sd.diff.test (bs.map mk)).val
    if os.length ≠ bs.length then e := "length" :: e
    for (x, o) in bs.zip os do
      let c := D x.1 x.2.2.1
      let mut flat := true
      for a in [x.1:x.2.1 + 1] do
        for b in [x.2.2.1:x.2.2.2 + 1] do
          if D a b ≠ c then flat := false
      match o with
      | some c' => if ¬ flat ∨ c' ≠ c then e := "test" :: e
      | none => if flat then flags := flags + 1
      if fin then if (sd.flat (mk x)).val ≠ (if flat then some c else none) then e := "flat" :: e
  return (e.eraseDups, moved, flags)

/-- The window of the second legs from the sources `src` (names from `i₀`). -/
def srcTab (Ω : ℤ) (Z : List P2) (b : ℤ) (src : Array P2) (i₀ r₀ : ℤ) (R : ℕ) (c₀ : ℤ) (C : ℕ) : Tab :=
  (Array.range R).map fun i : ℕ => legRow Ω Z b (src.getD (r₀ + i - i₀).toNat (0, 0)) c₀ C

def transTab (Ω : ℤ) (Z : List P2) (a b r₀ : ℤ) (R : ℕ) (c₀ : ℤ) (C : ℕ) : Tab := (Array.range R).map fun i : ℕ => legRow Ω Z b (a, r₀ + i) c₀ C

def firstTab (Ω : ℤ) (Z : List P2) (a : ℤ) (ps : Array P2) (r₀ : ℤ) (R : ℕ) (c₀ : ℤ) (C : ℕ) : Tab :=
  let T := (Array.range C).map fun j : ℕ => firstCol Ω Z a (ps.getD (c₀ + j - 1).toNat (0, 0)) r₀ R
  (Array.range R).map fun i : ℕ => (Array.range C).map fun j : ℕ => Tab.at T j i

def same (l l' : List ℕ) : Bool := l.mergeSort (· ≤ ·) == l'.mergeSort (· ≤ ·)

def bodyName : Body → String
  | .ord _ => "ord"
  | .high _ => "high"

/-- **Everything that a view offers**; `vs`: heights of the events since the last save.  First the errors; then notes: high terms and those where the layers miss the score. -/
def checkView (w : ℕ) (cross : Bool) (G : Given) (old now : List P2) (vs : List ℤ) (V : GView) (fin : Bool) (seed : ℕ) : List String × List String := Id.run do
  let I := G.I
  let Ω := Om G.sd.n
  let mut e : List String := []
  let mut notes : List String := []
  let all := V.all.val
  let ts := all.filterMap fun j => (V.term j).val.map fun τ => (j, τ)
  if ts.length ≠ all.length then e := "names" :: e
  if all.eraseDups.length ≠ all.length then e := "twice" :: e
  let (z₀, k) := window w I.d I.e seed
  for i in [0:k] do
    let z := z₀ + (i : ℤ)
    if ¬ same (V.ends z).val ((ts.filter fun t => decide (t.2.box.C₀ ≤ z ∧ z ≤ t.2.box.C₁)).map Prod.fst) then e := "ends" :: e
    if ¬ same (V.sites z).val ((ts.filter fun t => decide (t.2.box.X₀ ≤ z ∧ z ≤ t.2.box.X₁)).map Prod.fst) then e := "sites" :: e
    let (x₀, k') := window w I.d I.e (seed + 17)
    for i' in [0:k'] do
      let x := x₀ + (i' : ℤ)
      if x ≤ z ∧ (¬ cross ∨ x < G.mid ∧ G.mid ≤ z) then
        if (ts.filter fun t => decide (t.2.box.X₀ ≤ x ∧ x ≤ t.2.box.X₁ ∧ t.2.box.C₀ ≤ z ∧ z ≤ t.2.box.C₁)).length ≠ 1 then e := "partition" :: e
  if ¬ same V.marked.val ((ts.filter fun t => vs.any fun v => decide (t.2.box.X₀ < v ∧ v ≤ t.2.box.C₁)).map Prod.fst) then e := "marked" :: e
  let mut s := seed
  for (_, τ) in ts do
    s := next s
    let (r₀, R) := window w τ.box.X₀ τ.box.X₁ s
    let (c₀, C) := window w τ.box.C₀ τ.box.C₁ (next s)
    let T := transTab Ω now I.a I.b r₀ R c₀ C
    match τ.body with
    | .ord sd =>
      let q := checkSide sd r₀ c₀ (transTab Ω old I.a I.b r₀ R c₀ C) T fin s
      e := q.1.map ("ord-" ++ ·) ++ e
    | .high ls =>
      let mut miss := false
      let mut best : Tab := T.map fun r => r.map fun _ => -1
      for l in ls do
        let W := l.ps.size
        let (p₀, P) := window w 1 W (s + 5)
        let q := checkSide l.fst r₀ p₀ (firstTab Ω old I.a l.ps r₀ R p₀ P) (firstTab Ω now I.a l.ps r₀ R p₀ P) fin s
        let q' := checkSide l.snd p₀ c₀ (srcTab Ω old I.b l.ps 1 p₀ P c₀ C) (srcTab Ω now I.b l.ps 1 p₀ P c₀ C) fin s
        e := q.1.map ("fst-" ++ ·) ++ q'.1.map ("snd-" ++ ·) ++ e
        let F := firstTab Ω now I.a l.ps r₀ R 1 W
        let H := srcTab Ω now I.b l.ps 1 1 W c₀ C
        best := (Array.range R).map fun i : ℕ => (Array.range C).map fun j : ℕ => (List.range W).foldl (fun b p => max b (F.at i p + H.at p j)) (best.at i j)
      for i in [0:R] do
        for j in [0:C] do
          if best.at i j < T.at i j then miss := true
          if T.at i j < best.at i j then e := "layer-too-large" :: e
      notes := (if miss then "high-missed" else "high-hit") :: notes
  if ¬ G.src.isEmpty then
    let (r₀, R) := window w G.i₀ (G.i₀ + G.src.length - 1) s
    let (c₀, C) := window w I.d I.e (next s)
    let q := checkSide V.legs r₀ c₀ (srcTab Ω old I.b G.src.toArray G.i₀ r₀ R c₀ C) (srcTab Ω now I.b G.src.toArray G.i₀ r₀ R c₀ C) fin s
    e := q.1.map ("legs-" ++ ·) ++ e
  return (e.eraseDups, notes)

/-- The names after a command. -/
def checkNames (V V' : GView) (new : List ℕ) (a : List P2) : List String := Id.run do
  let mut e : List String := []
  let l := V.all.val
  let l' := V'.all.val
  if new.eraseDups.length ≠ new.length then e := "new-twice" :: e
  if ¬ new.all l'.contains then e := "new-lost" :: e
  if new.any l.contains then e := "new-was-there" :: e
  for j in l' do
    match (V'.term j).val with
    | none => e := "no-term" :: e
    | some τ' =>
      let rows := ((List.range (τ'.box.X₁ - τ'.box.X₀ + 1).toNat).map fun i : ℕ => τ'.box.X₀ + (i : ℤ)).filter fun x => x = τ'.box.X₁ ∨ a.any fun c => c.2 = x + 1
      if new.contains j then
        if τ'.rows ≠ rows then e := "rows" :: e
        if τ'.points < (a.filter fun c => decide (τ'.box.X₀ < c.2 ∧ c.2 ≤ τ'.box.C₁)).length then e := "few-points" :: e
      else
        match (V.term j).val with
        | none => e := "not-reported" :: e
        | some τ => if decide ((τ.box.X₀, τ.box.X₁, τ.box.C₀, τ.box.C₁) ≠ (τ'.box.X₀, τ'.box.X₁, τ'.box.C₀, τ'.box.C₁)) || τ.size ≠ τ'.size || bodyName τ.body ≠ bodyName τ'.body then e := "changed" :: e
  return e.eraseDups

end RangeLIS.Short.Whole
