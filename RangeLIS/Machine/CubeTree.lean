import RangeLIS.Machine.Blocks

/-!
# The trees over the entry points, and where their entries may be asked

An operation of `treeOps` gets the entry function `e v j` of its tree. This function asks the profile at `v - 1` (`O3.firstE`, `O4.entryE`). If `e` had to be right at all numbers of at most half a word, and the
profile too, then the profile would be asked at `-2 ^ (L / 2) - 1`, where nothing is said about it: the condition for a new layer or a new short part would be false on every machine (`entry_never` in `CubeNever.lean`). So the
translator is told here (rule `treeOpsRule`) that entries are asked at rows that are at most half a word also after one step down (`Setting.Inner`), and at columns of at most half a word.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option Elab.async false

auto DynLIS.CubeOuter.treeOps

namespace RangeLIS.Machine

open C.DynLIS.CubeOuter

variable {σ : Setting}

/-- At most half a word, also after one step down. -/
def Setting.Inner (σ : Setting) (z : ℤ) : Prop := σ.Half z ∧ σ.Half (z - 1)

/-- Where an entry may be asked: the row `v`, the column `j`. Only the row is stepped down. A domain that is smaller in `j` is wrong as well: `O5.search` asks the trees at every column of at most half a word
(`search_never` in `CubeSafeNever.lean`: with `σ.Inner j` here, the condition of an assignment is false on a machine). -/
def Setting.At (σ : Setting) (v j : ℤ) : Prop := σ.Inner v ∧ σ.Half j

@[cert] theorem treeOpsRule (slow : σ.Slow 1) {gk gK K n : ℕ} {ρ : V} (h : treeOps.req ≤ K) (h1 : treeOps.req_1 ≤ gk) (h2 : treeOps.req_2 ≤ gK) :
    Cert σ n K ρ DynLIS.CubeOuter.treeOps (seq (quote (V.int 0)) treeOps.code)
      (TreeOps.ty σ (RowTree.ty σ) gk gK 231 (max (max (max 0 (O1.build.req (e_fk := gk) (e_fK := gK))) (O1.ask.req (e_fk := gk) (e_fK := gK))) (O1.repair.req (e_fk := gk) (e_fK := gK)))
        σ.At (fun e cs rows => O1.build.Safe σ e cs rows σ.At) σ.At (fun e tie t j => O1.ask.Safe σ e tie t j σ.At)
        σ.At fun e cs ms t => O1.repair.Safe σ e cs ms t σ.At) (1 + treeOps.k + 2) := by
  have := treeOps.cert (n := n) (ρ := ρ) slow (dom_0 := σ.At) (dom_1 := σ.At) (dom_2 := σ.At) h h1 h2
  simpa only [forall_true_left] using this

end RangeLIS.Machine
