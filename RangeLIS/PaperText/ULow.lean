import RangeLIS.PaperText.UKit
import RangeLIS.PaperText.LLow

/-!
# A low rectangle of the outer partition, with free sizes

As `LLow.lean`, but `S` is the given number, `R = ⌈n/S²⌉`, the scale is `H = S R²`, and a state is saved after `G = min(⌊S/2⌋, R³)` events.
`lowU O`: the program.  `lowQ C en`: the low rectangle of the text for a low term.  `LowU`: the invariant; `lowU_event`: one event, in the span or not.  The contract is in `ULowGood.lean`.

What the sizes have to do: `2G ≤ S` (`lowQ_fits`), `E ≤ H` (`lowQ_max`), and `R ≥ 2` for the division (`lowQ_path`, from `Born.two`).
-/

namespace RangeLIS.PaperText.Below.Trade
open Finset RangeLIS.Steps RangeLIS.PaperText.Below.All
open RangeLIS.BelowHalf (Entry Kind)
open RangeLIS.BelowHalf.Piece (PieceOps PieceInv PieceGood)
open RangeLIS.BelowHalf.Frame (Env TermOps)
open RangeLIS.BelowHalf.Odds (gridN)
open DynLIS.CubeOuter (Price)

variable {a c : ℕ} {C : Run a c} {s t : ℕ} {en : Entry} {ι γ τ ν : Type} {O : PieceOps ι γ τ ν} {V : PieceInv ι γ τ ν} {Pr : Price} {φ : ℕ}

/-- **A low rectangle.**  "Use the forward route from `(0,x₁)`, with `O(R)` pieces of at most `S²` slots, and similarly the backward route from all ends at `μ`.  Save a persistent state after each `G` events": the program `lowT` of `lem:replay`, with the
numbers `R` and `G` that are computed from `n` and `S` (one step), and with the last slot `X`.  An event goes to both routes, to the log and to `Save` (`eventL`).  "Given a query, start at the last saved state and replay the at most `G` later events … only on the query's own copy": `queryT`. -/
def lowU (O : PieceOps ι γ τ ν) : TermOps where
  State := LowData × TLow Twin (VerO ι γ) (TktO ι γ τ) (NmO ν)
  build env e := do
    tick
    let R := sizeR env.n env.R
    let G := sizeG env.n env.R
    let Z ← mapL half e.pts
    lowT (kitU O env) (staticT (gridN env.n)) R env.R G (lastS env) ((2 * env.n : ℕ) : ℤ) e.term.l e.term.v e.term.w Z
  edit env s z up := do
    let L ← eventL (kitU O env) s.1 s.2 ⟨half z, up⟩
    return (s.1, L)
  ask env s x z := queryT (kitU O env) s.1.x₁ s.2 x z

/-- The low rectangle: starts from `x₁ = l` on, ends `μ = v, …, z₂ = w`, the sizes `S` and `G`, and the main pieces of `lem:tiling` for `R`. -/
def lowQ (C : Run a c) (en : Entry) : LowData :=
  let p := divide (sizeR C.n C.S) C.S (xP C.toCtx) {0} 0
  ⟨xP C.toCtx, nY C.toCtx, en.term.l, en.term.v, en.term.w, C.S, sizeG C.n C.S, p, p⟩

/-- `T(x₁,μ)` is below this in the whole epoch. -/
def maxU (n S : ℕ) : ℕ := 513 * sizeH n S

/-- "with `O(R)` pieces": both routes have at most `12R`. -/
theorem lowQ_path (C : Run a c) (en : Entry) (h2 : 2 ≤ sizeR C.n C.S) : (lowQ C en).pathF.length ≤ 12 * sizeR C.n C.S ∧ (lowQ C en).pathB.length ≤ 12 * sizeR C.n C.S := by
  have h := (lem_tiling_single (R := sizeR C.n C.S) (S := C.S) (X := xP C.toCtx) (n := sizeR C.n C.S * C.S ^ 2) h2 (S_one C) le_rfl (by positivity) (xP_free C)
    (lowQ C en).fwd rfl fun i => rfl).2.2.2.1
  have e : (lowQ C en).pathF.length ≤ 12 * sizeR C.n C.S := h
  have e' : (lowQ C en).pathB.length = (lowQ C en).pathF.length := rfl
  omega

/-- **All conditions of `lem_replay_time` hold.** -/
theorem lowQ_fits (h : Born C s en) (hk : en.term.kind = .low) : LowGiven (lowQ C en) (gridN C.n) (ptsP C.toCtx s) := by
  have hl : en.term.kind ≠ .leaf := by rw [hk]; exact Kind.noConfusion
  have b := h.ok.bounds
  have x := h.ok.cross hl
  have sl := h.slot hl
  have nl : ((nY C.toCtx : ℕ) : ℤ) ≤ gridN C.n := by exact_mod_cast nY_le C.toCtx
  have p : PathOk C.S (xP C.toCtx) 0 (divide (sizeR C.n C.S) C.S (xP C.toCtx) {0} 0) :=
    divide_path (S_one C) (by positivity) (fun t ht => by rw [mem_singleton] at ht; subst ht; exact ⟨le_rfl, by positivity⟩) (mem_singleton_self 0)
  rw [← nY_eq] at b
  exact {
    ok := ⟨⟨C.sized.G_one, C.sized.G_half⟩, by change en.term.l < en.term.v; omega, by change en.term.v ≤ en.term.w; omega, sl, p, p⟩
    low := b.1
    top := by change en.term.v ≤ (nY C.toCtx : ℕ); omega
    high := by change en.term.w ≤ _; omega
    high' := nl
    wide := by change ((xP C.toCtx : ℕ) : ℤ) ≤ _; exact_mod_cast xP_le C.toCtx
    size := S_grid C
    one := ptsP_one C.toCtx s
    slots := All.slots_in C.toCtx s }

/-- "Since the start of the epoch all high rectangles of the pieces of both routes were good." -/
theorem lowQ_all (h : Born C s en) (hk : en.term.kind = .low) (hs : s ≤ t) (ht : t ≤ C.zs.length) :
    (lowQ C en).AllGood (chiOf C.ws) ((lowQ C en).start (chiOf C.ws) (ptsP C.toCtx s)) (evsP C.toCtx s t) := by
  obtain ⟨-, -, g1, g2⟩ := sinceP C.toCtx hs ht
  have H := lowQ_fits h hk
  exact low_good H.ok rfl rfl H.low h.top g1 g2 (p := []) rfl

/-- "The birth length of the low rectangle is less than `512H`": so `T(x₁,μ) ≤ 512H + E ≤ 513H` at every date of the epoch. -/
theorem lowQ_max (h : Born C s en) (hk : en.term.kind = .low) (hs : s ≤ t) (hE : t ≤ s + sizeE C.n C.S) (ht : t ≤ C.zs.length) :
    tr (ptsP C.toCtx t) 0 (xP C.toCtx) en.term.l en.term.v ≤ maxU C.n C.S := by
  have b := h.ok.bounds
  have l := h.ok.low hk
  rw [show BelowHalf.strip (C.pts s) 0 (BelowHalf.wide C.f) en.term.l en.term.w = tr (ptsP C.toCtx s) 0 (xP C.toCtx) en.term.l en.term.w from scoreP C.toCtx s _ _] at l
  have m : tr (ptsP C.toCtx s) 0 (xP C.toCtx) en.term.l en.term.v ≤ tr (ptsP C.toCtx s) 0 (xP C.toCtx) en.term.l en.term.w := tr_mono_end b.2.2.1
  have r := tr_run (evsP C.toCtx s t) (ptsP C.toCtx s) 0 (xP C.toCtx) en.term.l en.term.v
  rw [(sinceP C.toCtx hs ht).1] at r
  have len := evsP_len C.toCtx (s := s) (t := t)
  have l' : tr (ptsP C.toCtx s) 0 (xP C.toCtx) en.term.l en.term.w < 2 * (256 * sizeH C.n C.S) := by exact_mod_cast l
  have eh := C.sized.E_le_H
  unfold maxU
  omega

/-- The state of the procedure after the events from `s` to `t`. -/
noncomputable def lowStU (C : Run a c) (s t : ℕ) (en : Entry) : LowSt := (lowQ C en).run (chiOf C.ws) ((lowQ C en).start (chiOf C.ws) (ptsP C.toCtx s)) (evsP C.toCtx s t)

/-- **A low rectangle at the date `t`**, born at the date `s`. -/
structure LowU (V : PieceInv ι γ τ ν) (Pr : Price) (C : Run a c) (s t : ℕ) (en : Entry) (x : LowData × TLow Twin (VerO ι γ) (TktO ι γ τ) (NmO ν)) (φ : ℕ) : Prop where
  born : Born C s en ∧ en.term.kind = .low
  dates : s ≤ t ∧ t ≤ s + sizeE C.n C.S ∧ t ≤ C.zs.length
  data : x.1 = lowQ C en
  sim : LowSim (lowQ C en) (chiOf C.ws) (invT V (gridN C.n) C.S (chiOf C.ws)) (gridN C.n) (lowStU C s t en) x.2
  pot : credit (lowQ C en) (kitPrice Pr (gridN C.n) C.ws.length) (gridN C.n) (maxU C.n C.S) (lowStU C s t en) ≤ φ

/-- **One event**, in the span or not. -/
theorem lowU_event (hV : PieceGood O V Pr) {x : LowData × TLow Twin (VerO ι γ) (TktO ι γ τ) (NmO ν)} (H : LowU V Pr C s t en x φ) (hE : t < s + sizeE C.n C.S) (ht : t < C.zs.length) :
    let q := eventL (kitU O C.par) x.1 x.2 ⟨half C.zs[t].head, C.zs[t].fill⟩
    ∃ φ', LowU V Pr C s (t + 1) en (x.1, q.val) φ' ∧ q.cost + φ' ≤ φ + if en.term.Sees C.zs[t].head.2 then lowPrice (lowQ C en) (kitPrice Pr (gridN C.n) C.ws.length) (gridN C.n) (maxU C.n C.S) else 0 := by
  intro q
  obtain ⟨⟨h, hk⟩, ⟨d1, d2, d3⟩, hd, sim, pot⟩ := H
  have F := lowQ_fits h hk
  have T := All.low_tools hV (chiOf C.ws) F
  have good := lowQ_all h hk (d1.trans (Nat.le_succ t)) ht
  rw [evsP_succ C.toCtx d1 ht] at good
  have eP : (lowStU C s t en).P = ptsP C.toCtx t := (LowData.run_P _ _).trans (sinceP C.toCtx d1 d3).1
  obtain ⟨n1, n2⟩ := ptsP_next C.toCtx ht
  have q1 := eventL_spec (W := maxU C.n C.S) F.toLowPlan T.good (Nat.le_add_left _ _) T.covF T.covB (e := evH C.zs[t]) sim (by rw [eP]; exact n1)
    (by have := All.head_slot C.toCtx ht; exact ⟨by omega, this.2⟩) (LowData.allGood_append good) (by rw [eP, n2]; exact lowQ_max h hk (d1.trans (Nat.le_succ t)) hE ht)
  have es : (lowQ C en).step (chiOf C.ws) (lowStU C s t en) (evH C.zs[t]) = lowStU C s (t + 1) en := by
    unfold lowStU; rw [evsP_succ C.toCtx d1 ht, LowData.run_succ]
  have eq : q = eventL (kitO O (gridN C.n) (lowQ C en).S (chiOf C.ws)) (lowQ C en) x.2 (evH C.zs[t]) := by simp only [q, hd, kitU_eq]; rfl
  rw [es, ← eq] at q1
  obtain ⟨a1, a2⟩ := q1
  exact ⟨_, ⟨⟨h, hk⟩, ⟨by omega, by omega, ht⟩, hd, a1, le_rfl⟩, a2.trans (Nat.add_le_add_right pot _)⟩

end RangeLIS.PaperText.Below.Trade
