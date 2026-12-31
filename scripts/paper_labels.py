#!/usr/bin/env python3
"""paper_labels.py OUTPUT: the list of labels and the Lean theorems of RangeLIS/PaperText fit together (scripts/check_paper.sh runs this).

OUTPUT is the output of Checks/PaperText.lean. Checks/paper_labels.txt has a line for each numbered statement: its label in the source of the text, and its Lean theorems. `lem:cut-split` belongs to
`lem_cut_split` and `lem_cut_split_…`; a `T` at the end is the same for the program of the text. RangeLIS/PaperText/LABELS.md has the same list with the numbers in the two papers. The part on the lower bound is left out: it has theorems of its own, in RangeLIS/Headline."""
import pathlib, re, sys

theorems = {}
for l in (pathlib.Path(__file__).resolve().parents[1] / "Checks/paper_labels.txt").read_text().splitlines():
    label, *names = l.split()
    theorems[label] = set(names)
found = set(re.findall(r"^(?:.*info: )?((?:\w+\.)*(?:lem|thm|cor)_\w+) :$", pathlib.Path(sys.argv[1]).read_text(), re.M)) - {"Below.lem_layer"}   # the only theorem whose name is not that of its label: it is about the selector of a layer (`lem:pick`)
listed = set().union(*theorems.values())
bad = [f"no Lean theorem {x}" for x in sorted(listed - found)] + [f"{x} belongs to no label" for x in sorted(found - listed)]
bad += [f"{x} does not belong to {l}" for l, xs in theorems.items() for x in xs if not (x.split(".")[-1].removesuffix("T") + "_").startswith(re.sub("[:-]", "_", l) + "_")]
for b in bad:
    print("PAPER:", b)
print(f"{len(theorems)} labels, {len(found)} theorems")
sys.exit(bool(bad))
