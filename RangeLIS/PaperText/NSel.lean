import RangeLIS.CubeBlock.SelMain

/-! # The build of a selector with the array of the sources given (lem:strip-selector)

"The structure for strip `ν` can be built in `Õ(m_ν+1)` time." The library's build copies the list of the sources into an array for each strip, which costs `r` steps more. `makeT` is the same
build, and gets the array: one array serves all strips of a layer. The program for one node is `K5.bld`: "In a node `κ` we go through the possible values `t` of `θ_κ` in increasing order. At each
`t` we look for the first `i` for which `κ''` is at least as good as `κ'`", by binary search; "Those of them that had it not before get `θ_κ(i) = t`". The values `t` are the first column and the
`π(ξ)` for marked steps `ξ` inside `κ`, sorted once at the root and passed down.

`MakeGood`: the contract of such a build, for any selector. `makeGoodT`: `makeT` fulfils it with the invariant of the library's selector. -/

set_option linter.style.longLine false

namespace RangeLIS.PaperText.Cube.Layer

open RangeLIS RangeLIS.Steps WaveLIS DirectLIS DynLIS.CubeOuter DynLIS.CubeBlock DynLIS.CubeBlock.K3 DynLIS.CubeBlock.K5

/-- The build. `src`: the array of the sources; `cs`: the pairs `(ξ, π(ξ))` of the marked steps. -/
def makeT {μ : Type} (M : MapOps μ) (src : Array Point) (X Y : ℤ) (o : Eyes) (cs : Cells) : Steps (Sel μ) := do
  tick
  let g : Base := ⟨X, Y, max (X + Y).toNat src.size, src⟩
  if src.size = 0 then return ⟨g, .flat⟩
  else
    let cs ← byCol cs
    let T ← bld M o g cs (-X) Y
    return ⟨g, T⟩

/-- A build in `Õ(m+1)` steps, `m` the number of the marked steps, that gives the invariant `inv`. -/
def MakeGood {σ : Type} (mk : Array Point → ℤ → ℤ → Eyes → Cells → Steps σ) (inv : σ → Shelf → Prop) (P : Price) : Prop :=
  ∀ (n κ : ℕ) (S : Shelf) (o : Eyes), S.Good n → S.See o κ → ∀ cs, S.Coherent → S.Z = S.Z₀ → IsCells S.X S.Y S.P S.Q S.Z cs →
    inv (mk S.src.toArray S.X S.Y o cs).val S ∧ (mk S.src.toArray S.X S.Y o cs).cost ≤ P.unit n κ * (cs.length + 1)

variable {μ : Type} {S : Shelf} {n κ : ℕ} {o : Eyes} {M : MapOps μ} {invM : ℕ → μ → (ℤ → ℤ) → Prop} {PM : Price}

theorem makeT_does (hM : MapGood M invM PM) (hK : CornerStmt) (hL : LaterStmt) (hE : EventStmt) (h1 : UnitStmt) (hB : LabelStmt) (hS : S.Good n)
    (ho : S.See o κ) {cs : Cells} (hC : S.Coherent) (hZ : S.Z = S.Z₀) (hcs : IsCells S.X S.Y S.P S.Q S.Z cs) :
    Does (makeT M S.src.toArray S.X S.Y o cs) (buildC PM (max (S.X + S.Y).toNat S.src.length) κ * (cs.length + 1)) fun s => selInv invM s S := by
  have hf : Fits ⟨S.X, S.Y, max (S.X + S.Y).toNat S.src.toArray.size, S.src.toArray⟩ S := ⟨rfl, rfl, by simp, rfl⟩
  have hU : Use S n κ o _ := ⟨hS, ho, hf⟩
  generalize hg : (⟨S.X, S.Y, max (S.X + S.Y).toNat S.src.toArray.size, S.src.toArray⟩ : Base) = g at hf hU
  have hsz : S.src.toArray.size = S.src.length := by simp
  unfold makeT
  dsimp only
  rw [hg]
  apply Does.le
  · refine Does.tick (Does.ite (c := 0) (d := (cs.length + 1) * (8 * lg g.N + 2) + (lg g.N * cs.length * forkC PM g.N κ + 1)) (fun h => ?_) fun h => ?_)
    · exact Does.ret ⟨hf, fun hk => by omega⟩
    · have hk : 0 < S.src.length := by omega
      refine Does.bind (byCol_does (few hU hcs.1 fun e c h => ⟨((hcs.2 e c).1 h).1, ((hcs.2 e c).1 h).2.1⟩)) fun cs' ⟨c1, c2, c3⟩ => ?_
      have hb := bld_does hU hM hK hL hE h1 hB hC hZ hk (lg g.N) cs' (-S.X) S.Y ⟨c1, fun e c => (c2 _).trans (hcs.2 e c)⟩ le_rfl
        (rows hS hk) le_rfl (short hU le_rfl le_rfl)
      rw [c3] at hb
      exact Does.out (hb.imp fun T hT => ⟨hf, fun _ => hT⟩)
  · rw [← hf.N, Nat.zero_max, buildC]
    generalize forkC PM g.N κ = G
    generalize lg g.N = L
    have t1 : (L * G + 8 * L + 4) * (cs.length + 1) = L * cs.length * G + L * G + (8 * L + 4) * (cs.length + 1) := by ring
    have t3 : (8 * L + 4) * (cs.length + 1) = (cs.length + 1) * (8 * L + 2) + 2 * (cs.length + 1) := by ring
    omega

/-- **The build of the selector of a strip**, in `Õ(m_ν+1)` steps. -/
def makeGoodT (hM : MapGood M invM PM) (hK : CornerStmt) (hL : LaterStmt) (hE : EventStmt) (h1 : UnitStmt) (hB : LabelStmt) :
    {P // MakeGood (makeT M) (selInv invM) P} := by
  have env : Cheap (envC PM) := by unfold envC; cheap
  have two : Cheap fun n κ => turn PM n (2 * envC PM n κ) := by unfold turn; cheap
  have frame : Cheap frameC := by unfold frameC; cheap
  have fork : Cheap (forkC PM) := by unfold forkC; cheap
  have c1 : Cheap (buildC PM) := by unfold buildC; cheap
  obtain ⟨P, hP⟩ := c1
  refine ⟨P, fun n κ S o hS ho cs hC hZ hcs => ?_⟩
  have hN : max (S.X + S.Y).toNat S.src.length ≤ n := by have := hS.size; omega
  have := makeT_does hM hK hL hE h1 hB hS ho hC hZ hcs
  exact ⟨this.1, this.2.trans (Nat.mul_le_mul_right _ ((hP _ κ).trans (unit_mono_left P κ hN)))⟩

end RangeLIS.PaperText.Cube.Layer
