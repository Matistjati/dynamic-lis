import RangeLIS.PaperText.FTimeSend

/-!
# `Save` and `LowQuery` as counted programs (a section of an earlier version of the text), and the rounds of `LowQuery`

`saveT`, `eventL`, `queryT` are the procedures of the text.  Here also: value and steps of the replay (`replayT_spec`).
-/

namespace RangeLIS.PaperText.Below
open Finset RangeLIS.Steps
open RangeLIS.BelowHalf.Route (Kit KitInv Wave Shelf Frame turned)
open DynLIS.CubeOuter (lg)
open RouteData (meets)

variable {ρ γ τ ν : Type}

/-- One event in the log: "the interval and the sign of the change of `q`, or that there was none, and the ticket of the forward route with the number of its piece". -/
structure TNote (γ τ : Type) where
  dq : Wave
  slot : ℤ
  tkts : List (TTick γ τ)

/-- Both routes, the saved states with their numbers, the log (the last event first), and the number of events in it. -/
structure TLow (ρ γ τ ν : Type) where
  fwd : TRoute ρ γ ν
  bwd : TRoute ρ γ ν
  saved : Array (ℤ × TState ρ γ ν)
  log : List (TNote γ τ)
  count : ℕ

/-- One round of `LowQuery` (three lines).  `turned` is the change of `ω_x` of Lemma `lem:input-change`. -/
def roundT (K : Kit ρ γ τ ν) (x₁ x : ℤ) (E : TNote γ τ) (s : TState ρ γ ν) : Steps (TState ρ γ ν) := do
  let s' ← waveT K (turned x₁ x E.dq) s
  pointT K E.slot E.tkts s'

/-- "for each event in the log, in the order of time": the recursion goes to the oldest event first. -/
def replayT (K : Kit ρ γ τ ν) (x₁ x : ℤ) : List (TNote γ τ) → TState ρ γ ν → Steps (TState ρ γ ν)
  | [], s => do tick; return s
  | E :: Es, s => do
    tick
    let s' ← replayT K x₁ x Es s
    roundT K x₁ x E s'

/-- Does the saved state number `i` have a number `> x`? -/
def later (A : Array (ℤ × TState ρ γ ν)) (x i : ℤ) : Bool :=
  match A[i.toNat]? with
  | some p => decide (x < p.1)
  | none => true

/-- **`LowQuery(x,z)`.**  "`Σ` := the state saved with the greatest number `≤ x`" by binary search; the rounds; "return the output of piece `g` in `Σ` at `z`". -/
def queryT (K : Kit ρ γ τ ν) (x₁ : ℤ) (L : TLow ρ γ τ ν) (x z : ℤ) : Steps ℤ := do
  let i ← DynLIS.CubeBlock.K3.first 0 ((L.saved.size : ℤ) - 1) fun i => return later L.saved x i
  match L.saved[(i - 1).toNat]? with
  | none => return 0
  | some p =>
    let s ← replayT K x₁ x L.log p.2
    K.rd s.out z

/-- "for each drop `x` of `q` in `(x₁,μ)`, in increasing order: send a wave of `-1` on `[x₁,x-1]` through the state; save the new state with the number `x`"; "The next drop is found by binary
search".  Now the number is `x₀`, the state is `s`, and `q(x₀) = v`. -/
def dropsT (K : Kit ρ γ τ ν) (q : ℤ → Steps ℤ) (x₁ μ : ℤ) : ℕ → ℤ → TState ρ γ ν → Steps (List (ℤ × TState ρ γ ν))
  | 0, _, _ => do tick; return []
  | v + 1, x₀, s => do
    tick
    let x ← DynLIS.CubeBlock.K3.first (x₀ + 1) (μ - 1) fun t => do let a ← q t; return decide (a ≤ v)
    if x < μ then
      let s' ← waveT K ⟨false, x₁, x - 1⟩ s
      let r ← dropsT K q x₁ μ v x s'
      return (x, s') :: r
    else return []

/-- "build every piece of the forward route again that has had at least `S/2` events since its birth". -/
def renewT (K : Kit ρ γ τ ν) (S : ℕ) (lo hi : ℤ) : List (TPiece γ) → List (TLine ρ γ ν) → Steps (List (TPiece γ) × List (TLine ρ γ ν))
  | [], ls => do tick; return ([], ls)
  | p :: ps, ls => do
    tick
    let r ← renewT K S lo hi ps ls
    if S ≤ 2 * p.age then
      let Z ← p.pts.list
      let q ← makeT K lo hi (p.a, p.b) (lookR p.b (p.a, p.b)) (putR p.b (p.a, p.b)) Z r.2
      return (q.1 :: r.1, q.2)
    else return (p :: r.1, r.2)

/-- **`Save`.**  `q(s)` is read from the profile of the backward route at its last cut. -/
def saveT (K : Kit ρ γ τ ν) (D : LowData) (L : TLow ρ γ τ ν) : Steps (TLow ρ γ τ ν) := do
  let f ← renewT K D.S D.x₁ D.z₂ L.fwd.pieces L.fwd.lines
  match f.2, L.bwd.lines with
  | F :: _, B :: _ =>
    let v ← K.rd B.out (D.n - D.x₁)
    let ss ← dropsT K (fun s => K.rd B.out (D.n - s)) D.x₁ D.μ v.toNat D.x₁ ⟨F.cells, F.out⟩
    let A ← toArrayL ((D.x₁, ⟨F.cells, F.out⟩) :: ss)
    return ⟨⟨f.1, f.2⟩, L.bwd, A, [], 0⟩
  | _, _ => return L

/-- The change of `q`: the turned interval of the change of the backward profile, "or that there was none". -/
def noteT (D : LowData) : List Wave → Wave
  | [] => .none
  | w :: _ => ⟨w.up, max D.x₁ (D.n - w.hi), min D.μ (D.n - w.lo)⟩

/-- An event.  "After each event in the span we first change both routes.  Then we write into the log …  After `G` events we save again."  "So in the forward route the last line of `Route` is
never needed": it is left out. -/
def eventL (K : Kit ρ γ τ ν) (D : LowData) (L : TLow ρ γ τ ν) (e : Ev) : Steps (TLow ρ γ τ ν) := do
  if D.x₁ < e.c.2 ∧ e.c.2 ≤ D.z₂ then
    let b ← eventT K D.S (D.n - D.μ) (D.n - D.x₁) L.bwd (turnPt D.X D.n e.c) e.ins
    let t ← ticketsT K e.c e.ins L.fwd.pieces
    let l ← passesT K e.c.1 t.2 L.fwd.lines
    let L' : TLow ρ γ τ ν := ⟨⟨t.1, l.1⟩, b.1, L.saved, ⟨noteT D b.2.1, e.c.1, t.2⟩ :: L.log, L.count + 1⟩
    if L.count + 1 = D.G then saveT K D L' else return L'
  else return L

/-- A sequence of events. -/
def runL (K : Kit ρ γ τ ν) (D : LowData) : TLow ρ γ τ ν → List Ev → Steps (TLow ρ γ τ ν)
  | L, [] => do tick; return L
  | L, e :: es => do
    tick
    let r ← eventL K D L e
    runL K D r es

/-! ### The rounds -/

variable {n κ : ℕ} {P P₀ : Finset Pt} {D : LowData} {V : KitInv ρ γ τ ν} {K : Kit ρ γ τ ν} {cov : Frame → List Pt → List Pt → Prop} {vs vs₀ : ℤ × ℤ → γ}

/-- The log leads from the points `P₀` and the versions `vs₀` of the pieces to the present ones.  `skip`: an event outside the span. -/
inductive LogSim (D : LowData) (V : KitInv ρ γ τ ν) (P₀ : Finset Pt) (vs₀ : ℤ × ℤ → γ) : List (TNote γ τ) → Finset Pt → (ℤ × ℤ → γ) → Prop
  | nil : LogSim D V P₀ vs₀ [] P₀ vs₀
  | skip {log : List (TNote γ τ)} {P P' : Finset Pt} {vs : ℤ × ℤ → γ} (h : LogSim D V P₀ vs₀ log P vs) (h1 : ∀ L, D.fwd.lst L P' = D.fwd.lst L P)
      (h2 : ∀ s, D.x₁ ≤ s → qf P' D.X D.μ s = qf P D.X D.μ s) : LogSim D V P₀ vs₀ log P' vs
  | add {log : List (TNote γ τ)} {P : Finset Pt} {vs vs' : ℤ × ℤ → γ} {e : Ev} {tk : ℤ × ℤ → τ} {dq : Wave} {Ms : List (ℤ × ℤ)} (h : LogSim D V P₀ vs₀ log P vs) (he : e.Ok P)
      (hs : 0 < e.c.1 ∧ e.c.1 ≤ D.X) (hM : ∀ L ∈ D.pathF.reverse, Moved D.fwd V P e vs vs' tk L ∧ (meets e L → L ∈ Ms)) (few : Ms.length ≤ D.pathF.length)
      (hq : ∀ s, D.x₁ ≤ s → s ≤ D.z₂ → qf (e.app P) D.X D.μ s = qf P D.X D.μ s + dq.at s) :
      LogSim D V P₀ vs₀ (⟨dq, e.c.1, Ms.map fun M => ⟨M.1, M.2, vs' M, tk M⟩⟩ :: log) (e.app P) vs'

/-- The price of one round: two waves through the `g` pieces, and one ticket. -/
def roundPrice (κ g : ℕ) : ℕ := 9 * κ * (g + 1)

/-- **The rounds.**  "We show that before each round `Σ` is the state for the input `ω_x` *of that date* and the points of that date." -/
theorem replayT_spec (hD : D.Ok) (G : K.Good V cov n D.S κ) (hκ : 3 ≤ κ) {x : ℤ} (h1 : D.x₁ ≤ x) (h2 : x < D.μ) {log : List (TNote γ τ)} (h : LogSim D V P₀ vs₀ log P vs)
    {s : TState ρ γ ν} (hs : StateSim D.fwd V P₀ vs₀ D.x₁ (art (qf P₀ D.X D.μ) x) D.pathF.reverse s) : let q := replayT K D.x₁ x log s
    StateSim D.fwd V P vs D.x₁ (art (qf P D.X D.μ) x) D.pathF.reverse q.val ∧ q.cost ≤ log.length * roundPrice κ D.pathF.length + 1 := by
  have hx2 : x ≤ D.z₂ := h2.le.trans hD.ends
  have hS : D.fwd.S = D.S := rfl
  induction h with
  | nil => exact ⟨hs, by simp [replayT]⟩
  | skip h a b ih =>
    obtain ⟨⟨o, i1, i2⟩, i3⟩ := ih
    refine ⟨⟨o, (i1.moved fun L _ => ⟨rfl, a L⟩).input fun j j1 _ => ?_, i2⟩, i3⟩
    unfold art; rw [b x h1, b j j1]
  | @add log P vs vs' e tk dq Ms h he hs' hM few hq ih =>
    obtain ⟨i1, i2⟩ := ih
    set q := replayT K D.x₁ x log s with hqq
    obtain ⟨a1, a2⟩ := waveT_spec G (turned D.x₁ x dq) i1 fun L hL => (hM L hL).1.old
    have a1' : StateSim D.fwd V P vs D.x₁ (art (qf (e.app P) D.X D.μ) x) D.pathF.reverse (waveT K (turned D.x₁ x dq) q.val).val := by
      obtain ⟨o, o1, o2⟩ := a1
      refine ⟨o, o1.input fun j j1 j2 => ?_, o2⟩
      exact BelowHalf.Route.level_turned (l := D.x₁) (b := D.z₂) (fun _ _ _ h _ => qf_anti h) (fun _ _ _ h _ => qf_anti h) hq h1 hx2 j1 j2
    obtain ⟨b1, b2⟩ := pointT_spec G he a1' (back_of_path hD.pathsF) hs'.1 hs'.2 hM
    rw [List.length_reverse] at a2 b2
    have ev : (replayT K D.x₁ x (⟨dq, e.c.1, Ms.map fun M => ⟨M.1, M.2, vs' M, tk M⟩⟩ :: log) s).val =
        (pointT K e.c.1 (Ms.map fun M => ⟨M.1, M.2, vs' M, tk M⟩) (waveT K (turned D.x₁ x dq) q.val).val).val := by
      simp only [replayT, roundT, val_bind, ← hqq]
    have ec : (replayT K D.x₁ x (⟨dq, e.c.1, Ms.map fun M => ⟨M.1, M.2, vs' M, tk M⟩⟩ :: log) s).cost =
        1 + (q.cost + ((waveT K (turned D.x₁ x dq) q.val).cost + (pointT K e.c.1 (Ms.map fun M => ⟨M.1, M.2, vs' M, tk M⟩) (waveT K (turned D.x₁ x dq) q.val).val).cost)) := by
      simp only [replayT, roundT, cost_bind, cost_tick, ← hqq]
    intro r
    refine ⟨by simp only [r]; rw [ev]; exact b1, ?_⟩
    simp only [r]
    rw [ec, List.length_cons, Nat.succ_mul]
    have : 1 + (((2 * κ + 1) * D.pathF.length + 1 + κ) + ((2 * κ + 1) * D.pathF.length + D.pathF.length + 1 + κ)) ≤ roundPrice κ D.pathF.length := by
      unfold roundPrice
      nlinarith [Nat.mul_le_mul_right D.pathF.length hκ]
    omega

end RangeLIS.PaperText.Below
