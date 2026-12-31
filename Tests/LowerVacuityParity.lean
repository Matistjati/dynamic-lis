module

public import RangeLIS.LowerWhole.Auto
public import Tests.LowerVacuityRandom
public meta import RangeLIS.LowerWhole.Auto
public meta import Tests.LowerVacuityRandom

/-!
# Vacuity checks for the parity version and for automatic reports

* `parityOnly`: reports only `0` or `1`, the parity of the length. `parityOnly_hyps`: it satisfies
  the hypotheses of `parity_reduction`. `parityOnly_not_correct`: it is not `CorrectW`.
* `autoFaulty`: answers after every assignment with the parity; one coin outcome of three makes all
  answers wrong. `autoFaulty_hyps`: it satisfies the structure hypotheses of `rauto_lower`.
* The `#guard`s run `parProg`: with `plain`, with `parityOnly`, and with 5 copies of `faulty` of
  which 2 are wrong. With `lenProg`, which compares lengths, `parityOnly` fails.
-/

@[expose] public section

namespace RangeLIS.Lower.Whole

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small RangeLIS.Lower.Final
open RangeLIS.Lower.Rand Finset

/-- Knows only the parity of the length. -/
def parityOnly : WLStruct where
  State := List ℤ
  build a := (a, a.length)
  assign s p y := (s.set p y, 1)
  report s := ((fast s % 2, s), 1)

theorem parityOnly_exec : ∀ (ops : List WOp) (s : List ℤ),
    (parityOnly.exec s ops).2.1 = (lengths s ops).map (· % 2) ∧
      (parityOnly.exec s ops).2.2 = nAssign ops + nReport ops
  | [], _ => ⟨rfl, rfl⟩
  | WOp.assign p y :: ops, s => by
    obtain ⟨h1, h2⟩ := parityOnly_exec ops (s.set p y)
    refine ⟨h1, ?_⟩
    change 1 + (parityOnly.exec (s.set p y) ops).2.2 = _
    rw [h2, nAssign, nReport]; omega
  | WOp.report :: ops, s => by
    obtain ⟨h1, h2⟩ := parityOnly_exec ops s
    refine ⟨?_, ?_⟩
    · change fast s % 2 :: (parityOnly.exec s ops).2.1 = _
      rw [h1, fast_eq]; rfl
    · change 1 + (parityOnly.exec s ops).2.2 = _
      rw [h2, nAssign, nReport]; omega

theorem parityOnly_hyps : parityOnly.CorrectUpTo (· % 2) ∧
    parityOnly.CostW 1 1 (fun _ => 1) (fun _ => 1) := by
  refine ⟨fun a ops _ _ _ => ?_, fun a ops _ _ _ => ?_⟩
  · change (parityOnly.exec a ops).2.1.map (· % 2) = _
    rw [(parityOnly_exec ops a).1, List.map_map]
    exact List.map_congr_left (fun x _ => Nat.mod_mod x 2)
  · change (a.length : ℝ) + ((parityOnly.exec a ops).2.2 : ℝ) ≤ _
    rw [(parityOnly_exec ops a).2, Real.rpow_one]
    push_cast
    linarith

theorem parityOnly_not_correct : ¬ parityOnly.CorrectW := by
  intro h
  have := h [1, 2] [WOp.report] (by simp)
    (by
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨le_rfl, by norm_num⟩
      · rw [List.mem_singleton.mp hy]; exact ⟨by norm_num, by norm_num⟩)
    (by intro p y hp; simp at hp)
  revert this
  decide

/-- The hypotheses of `parity_reduction` hold for `parityOnly`. -/
example (kb : ℕ) := parity_reduction kb parityOnly parityOnly_hyps.1 1 1 0 _ _
  parityOnly_hyps.2 rate_one rate_one le_rfl (by norm_num)

/-- After every assignment the parity of the length; with coin `0` the wrong one. -/
def autoFaulty : RAutoStruct where
  State := Fin 3 × List ℤ
  Coin _ := Fin 3
  coinFin _ := inferInstance
  coinNe _ := inferInstance
  build _ ω a := ((ω, a), a.length)
  assign s p y := (((if s.1 = 0 then fast (s.2.set p y) + 1 else fast (s.2.set p y)) % 2,
    (s.1, s.2.set p y)), 1)

theorem autoFaulty_exec (h : ℕ) (ω c : Fin 3) : ∀ (ws : Writes) (s : List ℤ),
    (autoFaulty.inst h ω).exec (c, s) ws =
      ((lengthsA s ws).map (fun x => (if c = 0 then x + 1 else x) % 2), ws.length)
  | [], _ => rfl
  | (p, y) :: ws, s => by
    have ih := autoFaulty_exec h ω c ws (s.set p y)
    change ((if c = 0 then fast (s.set p y) + 1 else fast (s.set p y)) % 2 ::
        ((autoFaulty.inst h ω).exec (c, s.set p y) ws).1,
      1 + ((autoFaulty.inst h ω).exec (c, s.set p y) ws).2) = _
    rw [ih, fast_eq, List.length_cons, Nat.add_comm ws.length 1]; rfl

theorem autoFaulty_hyps : autoFaulty.RCorrectUpTo (· % 2) ∧
    autoFaulty.RCostA 1 1 (fun _ => 1) := by
  refine ⟨?_, ?_⟩
  · intro h a ws _ _ _ _ _ j _
    classical
    rw [pr_eq]
    have hgood : ∀ c : Fin 3, c ≠ 0 →
        (((autoFaulty.inst h c).exec (autoFaulty.build h c a).1 ws).1[j]?).map (· % 2) =
          ((lengthsA a ws)[j]?).map (· % 2) := by
      intro c hc
      change (((autoFaulty.inst h c).exec (c, a) ws).1[j]?).map (· % 2) = _
      rw [autoFaulty_exec h c c ws a]
      simp only [hc, ite_false, List.getElem?_map, Option.map_map]
      congr 1
      funext x
      exact Nat.mod_mod x 2
    have hsub : ((({1, 2} : Finset (Fin 3))) : Finset (autoFaulty.Coin h)) ⊆
        univ.filter (fun ω : autoFaulty.Coin h =>
        (((autoFaulty.inst h ω).exec (autoFaulty.build h ω a).1 ws).1[j]?).map (· % 2) =
          ((lengthsA a ws)[j]?).map (· % 2)) := by
      intro ω hω
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hgood ω ?_⟩
      have hω' : @Membership.mem (Fin 3) (Finset (Fin 3)) _ ({1, 2} : Finset (Fin 3)) ω := hω
      intro e
      have e' : @Eq (Fin 3) ω 0 := e
      rw [e'] at hω'
      exact absurd hω' (by decide)
    have hc := card_le_card hsub
    have h2 : ({1, 2} : Finset (Fin 3)).card = 2 := by decide
    have hcard : Fintype.card (autoFaulty.Coin h) = 3 := Fintype.card_fin 3
    rw [hcard]
    have : (2 : ℝ) ≤ ((univ.filter (fun ω : autoFaulty.Coin h =>
        (((autoFaulty.inst h ω).exec (autoFaulty.build h ω a).1 ws).1[j]?).map (· % 2) =
          ((lengthsA a ws)[j]?).map (· % 2))).card : ℝ) := by exact_mod_cast h2 ▸ hc
    push_cast
    linarith
  · intro h a ws _ _ _ _ _
    have e : (fun ω : autoFaulty.Coin h => ((autoFaulty.build h ω a).2 : ℝ) +
        (((autoFaulty.inst h ω).exec (autoFaulty.build h ω a).1 ws).2 : ℝ)) =
        fun _ => (a.length : ℝ) + ((ws.length : ℕ) : ℝ) := by
      funext ω
      exact congrArg (fun k : ℕ => (a.length : ℝ) + (k : ℝ))
        (congrArg Prod.snd (autoFaulty_exec h ω ω ws a))
    rw [e, ex_const, Real.rpow_one]
    linarith

/-- The structure hypotheses of `rauto_lower` hold for `autoFaulty` at rate 0, so the conjecture
fails for every class that contains the algorithms made from it. -/
example (𝒜' : ROMvAlg → Prop)
    (hclass : ∀ (x y H cP' : ℕ) (KP' cU' a' : ℚ), TileExps x y H → 0 ≤ KP' → 0 ≤ cU' → 0 ≤ a' →
      𝒜' (rparityAlg 1 x y H autoFaulty.toRW cP' KP' cU' a')) : ¬ ROMvConj 𝒜' := by
  intro hC
  have := rauto_lower 𝒜' 1 autoFaulty hclass hC autoFaulty_hyps.1 1 1 0 _ autoFaulty_hyps.2
    rate_one le_rfl
  norm_num at this

/-- As `tileOk`, for another structure. -/
def tileOkW (D : WLStruct) (P : Prog) (c a₀ b k : ℕ) (vs : List ℕ)
    (h : 1 ≤ c ∧ 1 ≤ a₀ ∧ 1 ≤ b) : Bool :=
  let B := blockOf c a₀ b k h
  let T := detTile 1 P D
  (T.runFrom (T.pre B).1 (vs.map (vecOf b))).1 == vs.map (fun v => direct B (vecOf b v))

/-- `autoFaulty` with the coin `ω` and the size bound for `2 × 2` matrices in the guards. -/
def autoCoin (ω : Fin 3) : AutoStruct :=
  autoFaulty.inst (horizonW parProg (sizes 1 3 7 2) 2 + 1) ω

set_option linter.hashCommand false

-- one row, one list, two columns, three lines
#guard [1, 2, 3].all (fun k => tileOk parProg 1 1 2 k [0, 1, 2, 3] (by decide))
#guard [1, 2, 3].all (fun k => tileOkW parityOnly parProg 1 1 2 k [0, 1, 2, 3] (by decide))
-- two rows, one list, two columns, four lines
#guard [6, 9].all (fun k => tileOkW parityOnly parProg 2 1 2 k [1, 2] (by decide))
-- One row and two lists. Both hits of vector 6 lie on line 3.
#guard tileOkW parityOnly parProg 1 2 2 15 [15, 6] (by decide)
-- `parityAlg`: all `2 × 2` matrices, with `t = 1` (tiles `1 × 1`); automatic reports
#guard (List.range 16).all (fun k => squareOk (parityAlg 1 1 3 7 parityOnly) 2 k [1, 2])
#guard (List.range 16).all
  (fun k => squareOk (parityAlg 1 1 3 7 (autoCoin 1).toW) 2 k [1, 2])
-- with the wrong coin the output is wrong
#guard !squareOk (parityAlg 1 1 3 7 (autoCoin 0).toW) 2 9 [1, 2]
-- lengths are needed for `lenProg`
#guard !tileOkW parityOnly lenProg 1 1 2 3 [3] (by decide)
-- copies 0 and 3 of 5 are faulty; then copies 0, 3 and 4
#guard votesOk parProg 1 1 2 3 [0, 1, 2] ![0, 1, 2, 0, 1] (by decide)
#guard !votesOk parProg 1 1 2 3 [0, 1, 2] ![0, 1, 2, 0, 0] (by decide)

end RangeLIS.Lower.Whole
