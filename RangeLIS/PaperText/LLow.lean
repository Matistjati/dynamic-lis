import RangeLIS.PaperText.LHighGood

/-!
# A low rectangle in the whole algorithm, for any small piece and with the division of the text

As `FWholeLow.lean`, for `lowA O`: any small piece `O`, and slots in steps of one.  "For a single source in slot `0` there are only the at most `12R` main pieces."
`lowD C en`: the low rectangle of the text for a low term of the outer partition; `LowA`: the invariant; `lowA_event`: one event, in the span or not.  The contract is in `LLowGood.lean`.
-/

namespace RangeLIS.PaperText.Below.All
open Finset RangeLIS.Steps
open RangeLIS.BelowHalf (Entry)
open RangeLIS.BelowHalf.Piece (PieceOps PieceInv PieceGood)
open RangeLIS.BelowHalf.Frame (Ctx Born side_pos scale_le)
open RangeLIS.BelowHalf.Route (Kit KitInv Start)
open RangeLIS.BelowHalf.Odds (gridN)
open RangeLIS.BelowHalf.Scale (side)
open DynLIS.CubeOuter (Price lg)

variable {a c : ℕ} {C : Ctx a c} {s t : ℕ} {en : Entry} {ι γ τ ν : Type} {O : PieceOps ι γ τ ν} {V : PieceInv ι γ τ ν} {Pr : Price} {φ : ℕ}

/-- The low rectangle: starts from `x₁ = l` on, ends `μ = v, …, z₂ = w`, `S = R⁴`, `G = R³`, and the main pieces of `lem:tiling`. -/
def lowD (C : Ctx a c) (en : Entry) : LowData :=
  let p := divide (side C.n) (side C.n ^ 4) (xP C) {0} 0
  ⟨xP C, nY C, en.term.l, en.term.v, en.term.w, side C.n ^ 4, side C.n ^ 3, p, p⟩

theorem low_path (C : Ctx a c) (en : Entry) : (lowD C en).pathF.length ≤ 12 * side C.n ∧ (lowD C en).pathB.length ≤ 12 * side C.n := by
  have h := (lem_tiling_single (R := side C.n) (S := side C.n ^ 4) (X := xP C) (n := side C.n * (side C.n ^ 4) ^ 2) (BelowHalf.Scale.two_le_side C.n) (Nat.one_le_pow _ _ (side_pos _)) le_rfl (by positivity) (xP_scale C)
    (lowD C en).fwd rfl fun i => rfl).2.2.2.1
  have e : (lowD C en).pathF.length ≤ 12 * (side C.n) := h
  have e' : (lowD C en).pathB.length = (lowD C en).pathF.length := rfl
  omega

/-- **All conditions of `lem_replay_time` hold.** -/
theorem low_fits (h : Born C s en) (hk : en.term.kind = .low) : LowGiven (lowD C en) (gridN C.n) (ptsP C s) := by
  have R2 := BelowHalf.Scale.two_le_side C.n
  have b := h.ok.bounds
  have x := h.ok.cross (by rw [hk]; exact BelowHalf.Kind.noConfusion)
  have wp := h.wide_pos hk
  have nl : ((nY C : ℕ) : ℤ) ≤ gridN C.n := by exact_mod_cast nY_le C
  have S1 : 1 ≤ side C.n ^ 4 := Nat.one_le_pow _ _ (side_pos _)
  have p : PathOk (side C.n ^ 4) (xP C) 0 (divide (side C.n) (side C.n ^ 4) (xP C) {0} 0) :=
    divide_path S1 (by positivity) (fun t ht => by rw [mem_singleton] at ht; subst ht; exact ⟨le_rfl, by positivity⟩) (mem_singleton_self 0)
  rw [← nY_eq] at b
  exact {
    ok := ⟨⟨Nat.one_le_pow _ _ (side_pos _), by change 2 * side C.n ^ 3 ≤ side C.n ^ 4; rw [pow_succ' (side C.n) 3]; exact Nat.mul_le_mul_right _ R2⟩, by change en.term.l < en.term.v; omega, by change en.term.v ≤ en.term.w; omega,
      by change (0 : ℤ) < (xP C : ℕ); rw [← wX_eq, wX_two] at wp; push_cast at wp; omega, p, p⟩
    low := b.1
    top := by change en.term.v ≤ (nY C : ℕ); omega
    high := by change en.term.w ≤ _; omega
    high' := nl
    wide := by change ((xP C : ℕ) : ℤ) ≤ _; exact_mod_cast xP_le C
    size := scale_le C.pos
    one := ptsP_one C s
    slots := slots_in C s }

/-- "Since the start of the epoch all high rectangles of the pieces of both routes were good." -/
theorem low_all (h : Born C s en) (hk : en.term.kind = .low) (hs : s ≤ t) (ht : t ≤ C.zs.length) :
    (lowD C en).AllGood (chiOf C.ws) ((lowD C en).start (chiOf C.ws) (ptsP C s)) (evsP C s t) := by
  obtain ⟨-, -, g1, g2⟩ := sinceP C hs ht
  have H := low_fits h hk
  exact low_good H.ok rfl rfl H.low (by have := h.ok.bounds; rw [← nY_eq] at this; exact this.2.2.2.1) g1 g2 (p := []) rfl

/-- `T(x₁,μ)` at every date of the epoch. -/
theorem low_max (h : Born C s en) (hk : en.term.kind = .low) (hs : s ≤ t) (hE : t ≤ s + side C.n ^ 5) (ht : t ≤ C.zs.length) : tr (ptsP C t) 0 (xP C) en.term.l en.term.v ≤ lowMax C.n := by
  have b := h.ok.bounds
  have l := h.ok.low hk
  rw [show BelowHalf.strip (C.pts s) 0 (BelowHalf.wide C.f) en.term.l en.term.w = tr (ptsP C s) 0 (xP C) en.term.l en.term.w from scoreP C s _ _] at l
  have m : tr (ptsP C s) 0 (xP C) en.term.l en.term.v ≤ tr (ptsP C s) 0 (xP C) en.term.l en.term.w := tr_mono_end b.2.2.1
  have r := tr_run (evsP C s t) (ptsP C s) 0 (xP C) en.term.l en.term.v
  rw [(sinceP C hs ht).1] at r
  have len := evsP_len C (s := s) (t := t)
  have l' : tr (ptsP C s) 0 (xP C) en.term.l en.term.w < 2 * (256 * side C.n ^ 6) := by exact_mod_cast l
  have e56 : side C.n ^ 5 ≤ side C.n ^ 6 := Nat.pow_le_pow_right (side_pos _) (by norm_num)
  unfold lowMax
  omega

/-- What the library gives for both routes of a low rectangle. -/
structure LowTools (O : PieceOps ι γ τ ν) (D : LowData) (n κ : ℕ) {Q : ℕ} (χ : Fin Q → ℕ) (V : PieceInv ι γ τ ν) (P : Finset Pt) : Prop where
  good : (kitO O n D.S χ).Good (invT V n D.S χ) (covT n D.S χ) n D.S κ
  covF : Covers D.fwd χ D.pathF (covT n D.S χ)
  covB : Covers D.bwd χ D.pathB (covT n D.S χ)
  startF : Static (staticT n) D.fwd (invT V n D.S χ) P κ
  startB : Static (staticT n) D.bwd (invT V n D.S χ) (turn D.X D.n P) κ

theorem low_tools (hV : PieceGood O V Pr) {D : LowData} {n Q : ℕ} (χ : Fin Q → ℕ) {P : Finset Pt} (H : LowGiven D n P) : LowTools O D n (kitPrice Pr n Q) χ V P := by
  have hroot : rootPrice.1.unit n 0 + 2 ≤ kitPrice Pr n Q := by unfold kitPrice; omega
  exact {
    good := kitO_good hV (show 1 ≤ D.S from H.fwd.ok.size) H.size χ
    covF := covers H.fwd.ok (fun L hL => (H.fwd.pieces L).1 hL) χ
    covB := covers H.bwd.ok (fun L hL => (H.bwd.pieces L).1 hL) χ
    startF := staticT_good (κ := kitPrice Pr n Q) V D.S χ H.fwd.ok H.one H.fwd.low H.fwd.high
      ⟨fun c hc => ⟨by have := H.slots c hc; omega, (H.slots c hc).2.trans H.wide⟩, fun _ => le_rfl, H.wide, fun i i' h => absurd h (by rw [Subsingleton.elim i i']; exact lt_irrefl _)⟩ hroot
    startB := staticT_good (κ := kitPrice Pr n Q) (P := turn D.X D.n P) V D.S χ H.bwd.ok (turn_one H.one) H.bwd.low H.bwd.high
      ⟨fun c hc => by
          obtain ⟨d, hd, rfl⟩ := mem_image.1 hc
          have := H.slots d hd; have := H.wide
          change 0 ≤ D.X + 1 - d.1 ∧ D.X + 1 - d.1 ≤ n; omega, fun _ => by change 0 ≤ D.X - D.X; omega, H.wide, fun i i' h => absurd h (by rw [Subsingleton.elim i i']; exact lt_irrefl _)⟩ hroot }

/-- The state of the procedure after the events from `s` to `t`. -/
noncomputable def lowSt (C : Ctx a c) (s t : ℕ) (en : Entry) : LowSt := (lowD C en).run (chiOf C.ws) ((lowD C en).start (chiOf C.ws) (ptsP C s)) (evsP C s t)

/-- **A low rectangle at the date `t`**, born at the date `s`. -/
structure LowA (V : PieceInv ι γ τ ν) (Pr : Price) (C : Ctx a c) (s t : ℕ) (en : Entry) (x : LowData × TLow Twin (VerO ι γ) (TktO ι γ τ) (NmO ν)) (φ : ℕ) : Prop where
  born : Born C s en ∧ en.term.kind = .low
  dates : s ≤ t ∧ t ≤ s + side C.n ^ 5 ∧ t ≤ C.zs.length
  data : x.1 = lowD C en
  sim : LowSim (lowD C en) (chiOf C.ws) (invT V (gridN C.n) (side C.n ^ 4) (chiOf C.ws)) (gridN C.n) (lowSt C s t en) x.2
  pot : credit (lowD C en) (kitPrice Pr (gridN C.n) C.ws.length) (gridN C.n) (lowMax C.n) (lowSt C s t en) ≤ φ

/-- **One event**, in the span or not. -/
theorem lowA_event (hV : PieceGood O V Pr) {x : LowData × TLow Twin (VerO ι γ) (TktO ι γ τ) (NmO ν)} (H : LowA V Pr C s t en x φ) (hE : t < s + side C.n ^ 5) (ht : t < C.zs.length) :
    let q := eventL (kitE O C.env) x.1 x.2 ⟨half C.zs[t].head, C.zs[t].fill⟩
    ∃ φ', LowA V Pr C s (t + 1) en (x.1, q.val) φ' ∧ q.cost + φ' ≤ φ + if en.term.Sees C.zs[t].head.2 then lowPrice (lowD C en) (kitPrice Pr (gridN C.n) C.ws.length) (gridN C.n) (lowMax C.n) else 0 := by
  intro q
  obtain ⟨⟨h, hk⟩, ⟨d1, d2, d3⟩, hd, sim, pot⟩ := H
  have F := low_fits h hk
  have T := low_tools hV (chiOf C.ws) F
  have good := low_all h hk (d1.trans (Nat.le_succ t)) ht
  rw [evsP_succ C d1 ht] at good
  have eP : (lowSt C s t en).P = ptsP C t := (LowData.run_P _ _).trans (sinceP C d1 d3).1
  obtain ⟨n1, n2⟩ := ptsP_next C ht
  have q1 := eventL_spec (W := lowMax C.n) F.toLowPlan T.good (Nat.le_add_left _ _) T.covF T.covB (e := evH C.zs[t]) sim (by rw [eP]; exact n1)
    (by have := head_slot C ht; exact ⟨by omega, this.2⟩) (LowData.allGood_append good) (by rw [eP, n2]; exact low_max h hk (d1.trans (Nat.le_succ t)) hE ht)
  have es : (lowD C en).step (chiOf C.ws) (lowSt C s t en) (evH C.zs[t]) = lowSt C s (t + 1) en := by
    unfold lowSt; rw [evsP_succ C d1 ht, LowData.run_succ]
  have ek : kitE O C.env = kitO O (gridN C.n) (lowD C en).S (chiOf C.ws) := kitE_eq O C
  have eq : q = eventL (kitO O (gridN C.n) (lowD C en).S (chiOf C.ws)) (lowD C en) x.2 (evH C.zs[t]) := by simp only [q, hd, ek]; rfl
  rw [es, ← eq] at q1
  obtain ⟨a1, a2⟩ := q1
  exact ⟨_, ⟨⟨h, hk⟩, ⟨by omega, by omega, ht⟩, hd, a1, le_rfl⟩, a2.trans (Nat.add_le_add_right pot _)⟩

end RangeLIS.PaperText.Below.All
