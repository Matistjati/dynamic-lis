"""The checker of Checks/Curve/curve_charges.py for the programs of the short proof (RangeLIS/Short).  Run in the root of the project, after the build:
   python3 Checks/Short/short_charges.py checker OUT GROUP/SHARD/SHARDS [TESTFILE]
It changes the text of curve_charges.py in the places below (folder, list of modules, more accepted things) and runs it.  A place that is not found exactly as often as expected stops it."""
import os, sys
here = os.path.dirname(os.path.abspath(__file__))
P = 'Checks/Curve/curve_charges.py'
t = open(P).read()
def rep(a, b, n):
    global t
    assert t.count(a) == n, (t.count(a), a); t = t.replace(a, b)
rep('(`RangeLIS.Curve).isPrefixOf', '(`RangeLIS.Short).isPrefixOf', 3)
rep("'.lake/curve_groups'", "'.lake/short_groups'", 1)
rep('.lake/curve.edges.', '.lake/short.edges.', 1)
rep("exec(open(os.path.join(here, 'curve_accepted.py')).read())", "exec(open('Checks/Curve/curve_accepted.py').read()); exec(open(%r).read())" % os.path.join(here, 'short_accepted.py'), 1)
rep("replace('GRP', str(grp)).replace('HAVE', ', '.join('`' + m for m in have) if grp else '')", "replace('GRP', '1').replace('HAVE', ', '.join('`' + m for m in have))", 1)   # roots: only the modules of the list, no toys that they import
rep('have, miss = modules()', 'miss = []', 1)
rep("here = os.path.dirname(os.path.abspath(__file__))", "here = 'Checks/Curve'", 1)
exec(compile(t, P, 'exec'))
