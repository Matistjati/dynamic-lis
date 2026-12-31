import RangeLIS.PaperText.FWholeHighGood

/-!
# A low rectangle in the whole algorithm

`lowD C en`: the low rectangle of the text for a low term of the outer partition; `low_fits`: all conditions of `lem_replay_time` hold for it.
`LowW`: the invariant; `lowW_event`: one event, in the span or not.  The contract is in `FWholeLowGood.lean`.
-/

namespace RangeLIS.PaperText.Below
open Finset RangeLIS.Steps
open RangeLIS.BelowHalf (Entry)
open RangeLIS.BelowHalf.Piece (pieceOps innerK PieceGood)
open RangeLIS.BelowHalf.Frame (Ctx Born side_pos scale_le)
open RangeLIS.BelowHalf.Route (Kit KitInv Start)
open RangeLIS.BelowHalf.Odds (gridN)
open RangeLIS.BelowHalf.Scale (side)
open DynLIS.CubeOuter (Price lg)

variable {a c : ℕ} {C : Ctx a c} {s t : ℕ} {en : Entry} {V : PInv} {Pr : Price} {φ : ℕ}

/-- The low rectangle: starts from `x₁ = l` on, ends `μ = v, …, z₂ = w`, `S = R⁴`, `G = R³`, and the main pieces for `2R`. -/
def lowD (C : Ctx a c) (en : Entry) : LowData :=
  let p := divide (2 * side C.n) (side C.n ^ 4) (wX C) {0} 0
  ⟨wX C, nY C, en.term.l, en.term.v, en.term.w, side C.n ^ 4, side C.n ^ 3, p, p⟩

/-- `T(x₁,μ)` is below this in the whole epoch: "`q(x₁) ≤ 256H+E ≤ 257H`"; the rectangles are those of the text (`T(x₁,μ) < 256H` at birth), but the library's lemma about them, which is used here, gives `512`. -/
def lowMax (n : ℕ) : ℕ := 513 * side n ^ 6

theorem low_path (C : Ctx a c) (en : Entry) : (lowD C en).pathF.length ≤ 24 * side C.n ∧ (lowD C en).pathB.length ≤ 24 * side C.n := by
  have h := (lem_tiling_single (R := 2 * side C.n) (S := side C.n ^ 4) (X := wX C) (n := 2 * side C.n * (side C.n ^ 4) ^ 2) (by have := side_pos C.n; omega) (Nat.one_le_pow _ _ (side_pos _)) le_rfl (by positivity) (wX_scale C)
    (lowD C en).fwd rfl fun i => rfl).2.2.2.1
  have e : (lowD C en).pathF.length ≤ 12 * (2 * side C.n) := h
  have e' : (lowD C en).pathB.length = (lowD C en).pathF.length := rfl
  omega

/-- **All conditions of `lem_replay_time` hold.** -/
theorem low_fits (h : Born C s en) (hk : en.term.kind = .low) : LowGiven (lowD C en) (gridN C.n) (ptsF C s) := by
  have R2 := BelowHalf.Scale.two_le_side C.n
  have b := h.ok.bounds
  have x := h.ok.cross (by rw [hk]; exact BelowHalf.Kind.noConfusion)
  have wp := h.wide_pos hk
  have nl : ((nY C : ℕ) : ℤ) ≤ gridN C.n := by exact_mod_cast nY_le C
  have S1 : 1 ≤ side C.n ^ 4 := Nat.one_le_pow _ _ (side_pos _)
  have p : PathOk (side C.n ^ 4) (wX C) 0 (divide (2 * side C.n) (side C.n ^ 4) (wX C) {0} 0) :=
    divide_path S1 (by positivity) (fun t ht => by rw [mem_singleton] at ht; subst ht; exact ⟨le_rfl, by positivity⟩) (mem_singleton_self 0)
  rw [← nY_eq] at b
  exact {
    ok := ⟨⟨Nat.one_le_pow _ _ (side_pos _), by change 2 * side C.n ^ 3 ≤ side C.n ^ 4; rw [pow_succ' (side C.n) 3]; exact Nat.mul_le_mul_right _ R2⟩, by change en.term.l < en.term.v; omega, by change en.term.v ≤ en.term.w; omega,
      by change (0 : ℤ) < (wX C : ℕ); rw [wX_eq]; exact wp, p, p⟩
    low := b.1
    top := by change en.term.v ≤ (nY C : ℕ); omega
    high := by change en.term.w ≤ _; omega
    high' := nl
    wide := by change ((wX C : ℕ) : ℤ) ≤ _; exact_mod_cast wX_le C
    size := scale_le C.pos
    one := ptsF_one C s
    slots := slots_in C s }

/-- "Since the start of the epoch all high rectangles of the pieces of both routes were good." -/
theorem low_all (h : Born C s en) (hk : en.term.kind = .low) (hs : s ≤ t) (ht : t ≤ C.zs.length) :
    (lowD C en).AllGood (chiOf C.ws) ((lowD C en).start (chiOf C.ws) (ptsF C s)) (evsF C s t) := by
  obtain ⟨-, -, g1, g2⟩ := since C hs ht
  have H := low_fits h hk
  exact low_good H.ok rfl rfl H.low (by have := h.ok.bounds; rw [← nY_eq] at this; exact this.2.2.2.1) g1 g2 (p := []) rfl

theorem tr_run (es : List Ev) (P : Finset Pt) (a b x z : ℤ) : tr (runEv P es) a b x z ≤ tr P a b x z + es.length := by
  induction es generalizing P with
  | nil => exact le_rfl
  | cons e es ih => exact (ih (e.app P)).trans (by have := ch_app_le e P (a, x) (b, z); rw [List.length_cons]; unfold tr; omega)

/-- `T(x₁,μ)` at every date of the epoch. -/
theorem low_max (h : Born C s en) (hk : en.term.kind = .low) (hs : s ≤ t) (hE : t ≤ s + side C.n ^ 5) (ht : t ≤ C.zs.length) : tr (ptsF C t) 0 (wX C) en.term.l en.term.v ≤ lowMax C.n := by
  have b := h.ok.bounds
  have l := h.ok.low hk
  rw [show BelowHalf.strip (C.pts s) 0 (BelowHalf.wide C.f) en.term.l en.term.w = tr (ptsF C s) 0 (wX C) en.term.l en.term.w from score_tr C s _ _] at l
  have m : tr (ptsF C s) 0 (wX C) en.term.l en.term.v ≤ tr (ptsF C s) 0 (wX C) en.term.l en.term.w := tr_mono_end b.2.2.1
  have r := tr_run (evsF C s t) (ptsF C s) 0 (wX C) en.term.l en.term.v
  rw [(since C hs ht).1] at r
  have len := evsF_len C (s := s) (t := t)
  have l' : tr (ptsF C s) 0 (wX C) en.term.l en.term.w < 2 * (256 * side C.n ^ 6) := by exact_mod_cast l
  have e56 : side C.n ^ 5 ≤ side C.n ^ 6 := Nat.pow_le_pow_right (side_pos _) (by norm_num)
  unfold lowMax
  omega

theorem LowData.allGood_append {D : LowData} {Q : ℕ} {χ : Fin Q → ℕ} {fs : List Ev} : ∀ {es : List Ev} {st : LowSt}, D.AllGood χ st (es ++ fs) → D.AllGood χ (D.run χ st es) fs
  | [], _, h => h
  | _ :: es, _, h => allGood_append (es := es) h.2.2.2.2

theorem LowData.run_succ {D : LowData} {Q : ℕ} {χ : Fin Q → ℕ} (es : List Ev) (e : Ev) (st : LowSt) : D.run χ st (es ++ [e]) = D.step χ (D.run χ st es) e := by
  unfold LowData.run; rw [List.foldl_append]; rfl

/-- What the library gives for both routes of a low rectangle. -/
structure LowTools (D : LowData) (n κ : ℕ) {Q : ℕ} (χ : Fin Q → ℕ) (V : PInv) (P : Finset Pt) : Prop where
  good : (kitT n D.S χ).Good (invT V n D.S χ) (covT n D.S χ) n D.S κ
  covF : Covers D.fwd χ D.pathF (covT n D.S χ)
  covB : Covers D.bwd χ D.pathB (covT n D.S χ)
  startF : Static (staticT n) D.fwd (invT V n D.S χ) P κ
  startB : Static (staticT n) D.bwd (invT V n D.S χ) (turn D.X D.n P) κ

theorem low_tools (hV : PieceGood (pieceOps innerK) V Pr) {D : LowData} {n Q : ℕ} (χ : Fin Q → ℕ) {P : Finset Pt} (H : LowGiven D n P) : LowTools D n (kitPrice Pr n Q) χ V P := by
  have hroot : rootPrice.1.unit n 0 + 2 ≤ kitPrice Pr n Q := by unfold kitPrice; omega
  exact {
    good := kitT_good hV (show 1 ≤ D.S from H.fwd.ok.size) H.size χ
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
noncomputable def lowSt (C : Ctx a c) (s t : ℕ) (en : Entry) : LowSt := (lowD C en).run (chiOf C.ws) ((lowD C en).start (chiOf C.ws) (ptsF C s)) (evsF C s t)

/-- **A low rectangle at the date `t`**, born at the date `s`. -/
structure LowW (V : PInv) (Pr : Price) (C : Ctx a c) (s t : ℕ) (en : Entry) (x : LowData × TLow Twin VerT TktT NmT) (φ : ℕ) : Prop where
  born : Born C s en ∧ en.term.kind = .low
  dates : s ≤ t ∧ t ≤ s + side C.n ^ 5 ∧ t ≤ C.zs.length
  data : x.1 = lowD C en
  sim : LowSim (lowD C en) (chiOf C.ws) (invT V (gridN C.n) (side C.n ^ 4) (chiOf C.ws)) (gridN C.n) (lowSt C s t en) x.2
  pot : credit (lowD C en) (kitPrice Pr (gridN C.n) C.ws.length) (gridN C.n) (lowMax C.n) (lowSt C s t en) ≤ φ

/-- **One event**, in the span or not. -/
theorem lowW_event (hV : PieceGood (pieceOps innerK) V Pr) {x : LowData × TLow Twin VerT TktT NmT} (H : LowW V Pr C s t en x φ) (hE : t < s + side C.n ^ 5) (ht : t < C.zs.length) :
    let q := eventL (kitW C.env) x.1 x.2 ⟨C.zs[t].head, C.zs[t].fill⟩
    ∃ φ', LowW V Pr C s (t + 1) en (x.1, q.val) φ' ∧ q.cost + φ' ≤ φ + if en.term.Sees C.zs[t].head.2 then lowPrice (lowD C en) (kitPrice Pr (gridN C.n) C.ws.length) (gridN C.n) (lowMax C.n) else 0 := by
  intro q
  obtain ⟨⟨h, hk⟩, ⟨d1, d2, d3⟩, hd, sim, pot⟩ := H
  have F := low_fits h hk
  have T := low_tools hV (chiOf C.ws) F
  have good := low_all h hk (d1.trans (Nat.le_succ t)) ht
  rw [evsF_succ C d1 ht] at good
  have eP : (lowSt C s t en).P = ptsF C t := (LowData.run_P _ _).trans (since C d1 d3).1
  obtain ⟨n1, n2⟩ := ptsF_next C ht
  have q1 := eventL_spec (W := lowMax C.n) F.toLowPlan T.good (Nat.le_add_left _ _) T.covF T.covB (e := evOf C.zs[t]) sim (by rw [eP]; exact n1)
    (by have := head_slot C ht; exact ⟨by omega, this.2⟩) (LowData.allGood_append good) (by rw [eP, n2]; exact low_max h hk (d1.trans (Nat.le_succ t)) hE ht)
  have es : (lowD C en).step (chiOf C.ws) (lowSt C s t en) (evOf C.zs[t]) = lowSt C s (t + 1) en := by
    unfold lowSt; rw [evsF_succ C d1 ht, LowData.run_succ]
  have ek : kitW C.env = kitT (gridN C.n) (lowD C en).S (chiOf C.ws) := kitW_eq C
  have eq : q = eventL (kitT (gridN C.n) (lowD C en).S (chiOf C.ws)) (lowD C en) x.2 (evOf C.zs[t]) := by simp only [q, hd, ek]; rfl
  rw [es, ← eq] at q1
  obtain ⟨a1, a2⟩ := q1
  exact ⟨_, ⟨⟨h, hk⟩, ⟨by omega, by omega, ht⟩, hd, a1, le_rfl⟩, a2.trans (Nat.add_le_add_right pot _)⟩

end RangeLIS.PaperText.Below
