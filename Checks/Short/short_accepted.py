# read by short_charges.py after curve_accepted.py: what is allowed in the programs of the short proof only; each line with its reason
D = 'RangeLIS.Short.'
def accS(ds, fs, why):
    for d in ds.split():
        for f in (fs if isinstance(fs, list) else [fs]): ACCEPTED.append((D + d, f, why))
# types that only statements use
SPECTYPES += [D + x for x in 'Life Calc'.split()]
