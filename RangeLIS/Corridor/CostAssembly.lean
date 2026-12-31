module

public import RangeLIS.Corridor.CostArith
public import RangeLIS.Corridor.ValAssembly

/-!
# Deterministic range-LIS by corridors: the steps of every height (assembly of the files `Cost*.lean`)

Induction over the height, with the values (`ValAssembly.lean`) and the arithmetic (`CostArith.lean`). The parts are hypotheses here;
`Corridor/Good.lean` puts their proofs in.
-/

@[expose] public section

namespace RangeLIS.Corridor.Alg

variable {B C : Type} {n K M D : ℕ}

/-! ### The contracts pass to fewer blocks and to larger constants -/

theorem ScreenGood.mono {S S' : B → View → Prop} {scr} (h : ScreenGood n S scr) (hS : ∀ b v, S' b v → S b v) : ScreenGood n S' scr :=
  fun b v hb => h b v (hS b v hb)

theorem OpsGood.mono {S S' : B → View → Prop} {O : Ops B} (h : OpsGood n S O) (hS : ∀ b v, S' b v → S b v) : OpsGood n S' O :=
  ⟨fun b v hb => h.join b v (hS b v hb), h.screen.mono hS, fun b v hb => h.points b v (hS b v hb),
    fun b v hb => h.profiles b v (hS b v hb)⟩

theorem LvlGood.mono {S S' : Block C → View → Prop} {V : Lvl C} (h : LvlGood n S V) (hS : ∀ b v, S' b v → S b v) : LvlGood n S' V :=
  ⟨fun b v hb => h.frame b v (hS b v hb), fun b v hb => h.sweep b v (hS b v hb), fun b v hb => h.old b v (hS b v hb),
    fun b v hb => h.certs b v (hS b v hb)⟩

theorem OpsCost.mono {N U a F F' : ℕ} {S : B → View → Prop} {O : Ops B} (h : OpsCost n N U a F S O) (hF : F ≤ F') :
    OpsCost n N U a F' S O := by
  have k : ∀ d, F * d ≤ F' * d := fun d => Nat.mul_le_mul_right d hF
  refine ⟨h.join, fun b v hb rev qs hq => ?_, fun b v hb rev qs hq hq' => ?_, fun b v hb rev qs hq hq' => ?_⟩
  · have := h.screen b v hb rev qs hq
    exact ⟨this.1.trans (Nat.add_le_add_left (k _) _), this.2⟩
  · exact (h.points b v hb rev qs hq hq').trans (Nat.add_le_add_left (k _) _)
  · exact (h.profiles b v hb rev qs hq hq').trans (Nat.add_le_add_left (k _) _)

/-- What stands for a view with bounds does so without. -/
theorem IsF.is : ∀ (j : ℕ) (b : Blk j) (v : View), IsF n K M j b v → Is n j b v
  | 0, _, _, h => h.1
  | j + 1, b, v, h => by
    obtain ⟨⟨hf, us, h1, h2⟩, -⟩ := h
    exact ⟨hf, us, h1.imp fun {b u} hb => IsF.is j b u hb, h2⟩

theorem IsF.diff : ∀ (j : ℕ) (b : Blk j) (v : View), IsF n K M j b v → Diff v.d v.old v.new
  | 0, _, _, h => h.1.1.diff
  | _ + 1, _, _, h => h.1.1.diff

theorem opsF_good (h : OpsStmt) (j : ℕ) : OpsGood n (IsF n K M j) (ops n j) := (h n j).mono (IsF.is j)

/-! ### One height -/

theorem opsCostStmt_of (hL : LeafStmt) (hB : BisectStmt) (hS : SweepStmt) (hC : NodeCertsStmt) (hR : ScreenStmt) (hO : OpsStmt)
    (cL : LeafCostStmt) (cN : NodeCostStmt) (cB : BisectCostStmt) (cS : ScreenCostStmt) (cA : AnswerCostStmt) : OpsCostStmt := by
  intro n K M D hp j
  have hD := hp.D12
  induction j with
  | zero =>
    intro hM
    have hV : LvlGood n (LeafF n M) (lvlLeaf n) := (hL n).1.mono fun _ _ h => h.1
    have cV := cL n K M D hp
    have cP := cB _ n K M D _ _ _ _ hp hV cV.1
    refine (cA _ n K M D _ _ _ _ _ _ _ hp hM (fun _ _ h => h.2) (by simp [aC, aS]) hV (hB _ n _ _ hV) ((hL n).2.mono fun _ _ h => h.1)
      cV.1 cP cV.2).mono ?_
    exact leaf_step (unitU n D * K) hD
  | succ j ih =>
    intro hM
    have ih := ih (le_trans (Nat.mul_le_mul_right M (Nat.mul_le_mul_left 2 (by
      cases j with
      | zero => simp [aC, aS]
      | succ j => simp only [aC, aS]; omega))) hM)
    have hG : OpsGood n (IsF n K M j) (ops n j) := opsF_good hO j
    have hV : LvlGood n (NodeF n K M (IsF n K M j)) (lvlNode (ops n j) n) :=
      ⟨fun _ _ h => h.1.1, fun b v h => (hS _ n _ _ hG).1 b v h.1, fun b v h => (hS _ n _ _ hG).2 b v h.1,
        fun b v h => hC _ n _ _ hG.screen b v h.1⟩
    have hP := hB _ n _ _ hV
    have cV := cN _ n K M D _ _ _ _ hp (IsF.diff j) hG ih
    have cP := cB _ n K M D _ _ _ _ hp hV cV
    have hd : ∀ (b : Node (Blk j)) v, NodeF n K M (IsF n K M j) b v → v.d ≤ M := fun _ _ h => h.2.2
    have cR := cS _ n K M D _ _ _ _ hp hM hd hV hP cV cP
    refine (cA _ n K M D _ _ _ _ _ _ _ hp hM hd (by omega) hV hP (hR _ n _ _ hV hP) cV cP cR).mono ?_
    exact node_step (unitU n D * K) (fS D (unitU n D * K) j) (two_le_aS j) hD

/-- The paths at the root. -/
theorem rootPathsStmt_of (hB : BisectStmt) (hS : SweepStmt) (hC : NodeCertsStmt) (hO : OpsStmt) (cO : OpsCostStmt) (cN : NodeCostStmt)
    (cB : BisectCostStmt) : RootPathsStmt := by
  intro n K M D hp j hM
  have hG : OpsGood n (IsF n K M j) (ops n j) := opsF_good hO j
  have hV : LvlGood n (NodeF n K M (IsF n K M j)) (lvlNode (ops n j) n) :=
    ⟨fun _ _ h => h.1.1, fun b v h => (hS _ n _ _ hG).1 b v h.1, fun b v h => (hS _ n _ _ hG).2 b v h.1,
      fun b v h => hC _ n _ _ hG.screen b v h.1⟩
  exact cB _ n K M D _ _ _ _ hp hV (cN _ n K M D _ _ _ _ hp (IsF.diff j) hG (cO n K M D hp j hM))

end RangeLIS.Corridor.Alg
