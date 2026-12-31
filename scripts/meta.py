#!/usr/bin/env python3
"""Looks for meta code in the two libraries: code that runs while Lean checks a file could put declarations into Lean's environment that the other
checks do not see through. The lines in KNOWN were read: they are macros for tactics, options and the like, and make no declarations.
RangeLIS/Machine/ is not scanned: the translator there is meta code that makes thousands of declarations. The main library must not import it
(scripts/check_machine.sh), and the theorems there are checked again by `lake comparator`, which only takes the finished declarations."""
import pathlib, re, sys

KNOWN = {
    ('RangeLIS.BelowHalf.LeafTermGood', 'local notation "leafSetup[" C ", " en ", " r "]" => Piece.Setup.mk (leafSpot (Ctx.env C) (Entry.term en)) (Ctx.own C en r) (noInk (leafSpot (Ctx.env C) (Entry.term en))) 0'),
    ('RangeLIS.BelowHalf.ScaleNat', 'scoped notation "D⟮" R "⟯" => R ^ eD'),
    ('RangeLIS.BelowHalf.ScaleNat', 'scoped notation "E⟮" R "⟯" => R ^ eE'),
    ('RangeLIS.BelowHalf.ScaleNat', 'scoped notation "M⟮" R "⟯" => R ^ eM'),
    ('RangeLIS.BelowHalf.ScaleNat', 'scoped notation "N⟮" R "⟯" => R ^ eN'),
    ('RangeLIS.BelowHalf.ScaleNat', 'scoped notation "T⟮" R "⟯" => R ^ eT'),
    ('RangeLIS.BelowHalf.ScaleNat', 'scoped notation "W⟮" R "⟯" => R ^ eW'),
    ('RangeLIS.BelowHalf.ScaleNat', 'scoped notation "eD" => 3'),
    ('RangeLIS.BelowHalf.ScaleNat', 'scoped notation "eE" => 5'),
    ('RangeLIS.BelowHalf.ScaleNat', 'scoped notation "eM" => 3'),
    ('RangeLIS.BelowHalf.ScaleNat', 'scoped notation "eN" => 9'),
    ('RangeLIS.BelowHalf.ScaleNat', 'scoped notation "eT" => 4'),
    ('RangeLIS.BelowHalf.ScaleNat', 'scoped notation "eW" => 6'),
    ('RangeLIS.CubeBlock.SelRun', 'macro "step " h:term " with " p:(ppSpace colGt rintroPat)+ : tactic => `(tactic| (apply Does.bind $h; rintro $p*))'),
    ('RangeLIS.CubeBlock.StorePrice', 'macro "cheap" : tactic => `(tactic| repeat with_reducible first'),
    ('RangeLIS.Curve.TMild', 'macro "mild" : tactic => `(tactic| repeat with_reducible first'),
    ('RangeLIS.PaperText.ADefsPlane', '@[inherit_doc] infix:50 " ≪ " => SLt'),
    ('RangeLIS.PaperText.CSmallBackWords', 'set_option warningAsError true'),
    ('RangeLIS.PaperText.CSmallWords', 'set_option warningAsError true'),
    ('RangeLIS.PaperText.DDefs', '@[inherit_doc] infix:50 " ≺ " => Slt'),
    ('RangeLIS.PaperText.FDefs', '@[inherit_doc] infix:50 " ≺ " => Slt'),
    ('RangeLIS.PaperText.FSmallWords', 'set_option warningAsError true'),
    ('RangeLIS.PaperText.FTimeLowMain', 'scoped notation:max "startReal " n:max χ:max D:max Z:max => startT (kitT n (LowData.S D) χ) (staticT n) D Z'),
    ('RangeLIS.PaperText.FTimeMain', 'scoped notation:max "birthT " n:max χ:max D:max Ps:max on:max Z:max =>'),
    ('RangeLIS.PaperText.FTimeReal', 'scoped notation:max "kitT " n:max S:max χ:max => kitL n S (List.ofFn χ)'),
    ('RangeLIS.PaperText.HRouteSum', 'scoped notation:max "birthO " O:max n:max χ:max D:max Ps:max on:max Z:max =>'),
    ('RangeLIS.PaperText.KSizeWords', 'set_option warningAsError true'),
    ('RangeLIS.PaperText.LRow', 'scoped notation:max "kitO " O:max n:max S:max χ:max => kitG O n S (List.ofFn χ)'),
    ('RangeLIS.PaperText.LSmallWords', 'set_option warningAsError true'),
    ('RangeLIS.PaperText.MSizeWords', 'set_option warningAsError true'),
    ('RangeLIS.Short.CalcBack', 'local notation "EE" => envOf T n C W K X u D dep'),
    ('RangeLIS.Short.CalcBox', 'local notation "EE" => envOf T n C W K X u D dep'),
    ('RangeLIS.Short.CalcBoxes', 'local notation "EE" => envOf T n C W K X u D dep'),
    ('RangeLIS.Short.CalcFwd', 'local notation "EE" => envOf T n C W K X u D dep'),
    ('RangeLIS.Short.CalcItem', 'local notation "EE" => envOf T n C W K X u D dep'),
    ('RangeLIS.Short.CalcMid', 'local notation "EE" => envOf T n C W K X u D dep'),
    ('RangeLIS.Short.CalcPass', 'local notation "EE" => envOf T n C W K X u D dep'),
    ('RangeLIS.Short.CalcRound', 'local notation "EE" => envOf T n C W K X u D dep'),
    ('RangeLIS.Short.CalcSlow', 'local notation "EE" => envOf T n C W K X u D dep'),
    ('RangeLIS.Short.CalcTree', 'local notation "EE" => envOf T n C W K X u D dep'),
    ('RangeLIS.Short.CalcTurn', 'local notation "EE" => envOf T n C W K X u D dep'),
}
WORD = re.compile(r"""(?<![\w.])(?:run_meta|run_cmd|run_elab|run_tac|by_elab|\#eval|(?:builtin_)?initialize|macro(?:_rules)?|elab(?:_rules)?
    |syntax|declare_\w+|notation3?|infix[lr]?|prefix|postfix|d?simproc\w*|unsafe|implemented_by|extern|csimp|open\s+Lean|Lean\.\w+
    |set_option\s+(?!linter\.|autoImplicit|relaxedAutoImplicit|maxHeartbeats|maxRecDepth|synthInstance\.)[\w.]+)(?!\w)
    |\w*(?:[mM]odifyEnv|[sS]etEnv|withEnv|addDecl|addAndCompile|markAuxRecursor|markNoConfusion|markMatcher|addMatcherInfo)\w*""", re.X)
PLAIN = re.compile(r"""[^-/"'\w]+|\w[\w']*|'(?:\\.|[^\\'\n])'|"(?:\\.|[^"\\])*"|--[^\n]*|.""", re.S)


def code(text):
    """The source without comments. These are nested, and quotes mean nothing in them."""
    out, i = [], 0
    while i < len(text):
        if text.startswith("/-", i):
            depth = 0
            for m in re.compile("/-|-/").finditer(text, i):
                depth += 1 if m.group(0) == "/-" else -1
                if depth == 0:
                    break
            i = m.end()
            out.append(" ")
        else:
            m = PLAIN.match(text, i)
            i = m.end()
            if not m.group(0).startswith("--"):
                out.append(m.group(0))
    return "".join(out)


def scan(root):
    """{(module, line)} for all files of the two libraries except RangeLIS/Machine/, and the number of files."""
    found, n = set(), 0
    for lib in ("RangeLIS", "DynLIS"):
        for f in sorted((root / lib).rglob("*.lean")):
            if f.parent == root / "RangeLIS/Machine":
                continue
            m, n = ".".join(f.relative_to(root).with_suffix("").parts), n + 1
            text = code(f.read_text())
            for x in re.findall(r"^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(\S+)", text, re.M):
                if x.split(".")[0] not in ("RangeLIS", "DynLIS", "Mathlib"):
                    found.add((m, "import " + x))
            found |= {(m, line.strip()) for line in text.split("\n") if WORD.search(line)}
    return found, n


if __name__ == "__main__":
    found, n = scan(pathlib.Path(__file__).resolve().parents[1])
    for m, line in sorted(found - KNOWN):
        print("not on the list:", m, "|", line)
    for m, line in sorted(KNOWN - found):
        print("on the list, but gone:", m, "|", line)
    print("ok: no unknown meta code in" if found == KNOWN else "FAILED: meta code,", n, "files")
    sys.exit(found != KNOWN)
