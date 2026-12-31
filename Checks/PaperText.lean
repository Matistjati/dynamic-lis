import RangeLIS.PaperText.All
import Lean.Util.CollectAxioms

/-! The numbered statements of the paper, as Lean theorems (`RangeLIS/PaperText/`). `scripts/check_paper.sh` compares the output with `Checks/paper.ref`. For each theorem `lem_…`, `thm_…`, `cor_…` of the namespace
`RangeLIS.PaperText`: its statement. Then the definitions of this project on which these statements rest, directly or through other definitions, each with a hash of its body: if one of them changes, the meaning of a statement may have
changed. A theorem with an axiom that is not one of the three standard ones is an error. -/

open Lean Meta Elab Command

namespace RangeLIS.Checks

def ours (env : Environment) (c : Name) : Bool := match env.getModuleIdxFor? c with
  | some i => let r := (env.header.moduleNames[i.toNat]!).getRoot; r == `RangeLIS || r == `DynLIS || r == `WaveLIS
  | none => false

/-- Theorems on the algorithms of the text as a whole, without a label of their own. -/
def whole : List String := ["text_answers", "text_wrong", "text_answers_coins", "text_answers_mixture", "all_occur", "below_right",
  "layer_routes_time", "low_rectangle_time", "high_query_time", "layer_given", "turned_given", "low_given", "space_any", "all_outcomes", "epoch_paragraphs", "scores_ok",
  "cube_stored_small", "cube_stored_bits", "cube_stored_events", "cell0", "cubeW_stored_all", "cubeW_stored_small", "text_stored_small", "text_stored_small_events", "small_exponent",
  "epoch_paragraphs_text", "text_stored_small_all", "text_stored_small_events_all", "cubeT_stored_small", "cubeT_stored_bits", "cubeT_stored_events", "cubeTW_stored_all", "cubeTW_stored_small", "vote_endsT", "vote_rightT",
  -- free `S`: the whole program, its sizes, the three kinds of outer terms, and what the paper names besides
  "trade_all", "trade_half", "trade_sized", "tradeText_small", "leafText_good", "lowText_good", "highText_good", "leafText_sharp", "lowText_sharp", "highText_sharp", "leafText_sized", "lowText_sized", "highText_sized",
  "sizes_are", "single_text", "pairV_birth", "pairV_event", "best_pivotV", "indexQ_cheap", "indexQ_right",
  -- insertions, deletions, empty places, lists of any length
  "lis_front", "list_trade", "list_powers", "list_line", "list_sized", "grow_trade", "grow_ranges", "grow_ranges_uniform", "grow_all", "grow_mem", "grow_good", "cube_empty_stored_events", "space_empty_stored", "space_list_stored", "cube_stored_uniform", "cubeA_stored_uniform"]

/-- `lem_…`, `thm_…` or `cor_…`, one of `whole`, or anything in `PaperText.The`, in the namespace of the paper or in one below it. -/
def labelled : Name → Bool
  | .str p s => (`RangeLIS.PaperText).isPrefixOf p && !p.isInternal && !(Name.mkSimple s).isInternal && (p == `RangeLIS.PaperText.The || s.startsWith "lem_" || s.startsWith "thm_" || s.startsWith "cor_" || whole.contains s)
  | _ => false

/-- The definitions of this project that the constants `todo` need. The proofs of theorems are not entered. -/
partial def closure (env : Environment) (todo : List Name) (seen : NameSet) : NameSet := match todo with
  | [] => seen
  | c :: todo => if seen.contains c || !ours env c then closure env todo seen else match env.find? c with
    | some i =>
      let v := match i with | .defnInfo d => d.value.getUsedConstants.toList | .opaqueInfo d => d.value.getUsedConstants.toList | .inductInfo d => d.ctors | _ => []
      closure env (i.type.getUsedConstants.toList ++ v ++ todo) (seen.insert c)
    | none => closure env todo seen

run_cmd do
  let env ← getEnv
  let all := env.constants.fold (fun l c i => if labelled c && i matches .thmInfo _ then c :: l else l) [] |>.toArray.qsort (·.toString < ·.toString)
  if all.size < 10 then throwError "only {all.size} theorems"
  for c in all do
    let i ← getConstInfo c
    let t ← liftTermElabM (ppExpr i.type)
    logInfo m!"{(c.replacePrefix `RangeLIS.PaperText .anonymous)} :\n{t}"
    let ax ← liftCoreM (collectAxioms c)
    for a in ax do unless [``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "{c} uses the axiom {a}"
  let start := all.toList.flatMap fun c => ((env.find? c).map (·.type.getUsedConstants.toList)).getD []
  let ds := (closure env start {}).toArray.filter (fun c => (env.find? c).any (fun i => i matches .defnInfo _ || i matches .inductInfo _ || i matches .opaqueInfo _)) |>.qsort (·.toString < ·.toString)
  let h : Name → UInt64 := fun c => match env.find? c with
    | some (.defnInfo d) => mixHash d.type.hash d.value.hash
    | some i => i.type.hash
    | none => 0
  logInfo m!"definitions behind the statements: {ds.size}\n{"\n".intercalate (ds.toList.map fun c => s!"{c} {h c}")}"
  logInfo m!"{all.size} theorems use no axioms but propext, Classical.choice, Quot.sound"

end RangeLIS.Checks
