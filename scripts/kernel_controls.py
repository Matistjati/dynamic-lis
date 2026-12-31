#!/usr/bin/env python3
"""Changed copies of a lean4export file, for the controls of scripts/kernels.sh. Every kernel must refuse each of them.

    kernel_controls.py swap IN OUT NAME1 NAME2    of the two theorems, the one that comes later in the file gets the type of the other one; its proof stays.
                                                  (The other way round the type would not be defined yet, and a kernel would refuse the file for that.)
    kernel_controls.py false IN OUT               an axiom `KernelControl.bad : False` is added at the end

The file is read twice and never held in memory (the export of all final theorems has 16 million lines). Only the records that are changed
or added are parsed as JSON; every other line is copied byte for byte.
"""
import json, sys

mode, src, dst = sys.argv[1:4]


def names_of(path):
    """id -> dotted name, from the name records `{"in":ID,"str":{"pre":P,"str":S}}` and `{"in":ID,"num":{"pre":P,"i":K}}`."""
    parts, last = {0: None}, 0
    with open(path) as f:
        for line in f:
            if line.startswith('{"in":'):
                r = json.loads(line)
                k = 'str' if 'str' in r else 'num'
                parts[r['in']] = (r[k]['pre'], str(r[k]['str' if k == 'str' else 'i']))
                last = max(last, r['in'])
    full = {}
    def name(i):
        if i == 0: return ''
        if i not in full:
            pre, s = parts[i]
            full[i] = (name(pre) + '.' if pre else '') + s
        return full[i]
    sys.setrecursionlimit(100000)
    return {name(i): i for i in parts if i}, last


compact = dict(separators=(',', ':'))
if mode == 'swap':
    one, two = sys.argv[4:6]
    ids, _ = names_of(src)
    a, b = ids[one], ids[two]
    types = {}                                      # in the order of the file
    with open(src) as f:
        for line in f:
            if line.startswith('{"thm":'):
                r = json.loads(line)['thm']
                if r['name'] in (a, b): types[r['name']] = r['type']
    assert set(types) == {a, b}, f'not both theorems found: {one}, {two}'
    first, later = types
    assert types[first] != types[later], 'the two theorems have the same type'
    if later == b: one, two = two, one
    done = 0
    with open(src) as f, open(dst, 'w') as g:
        for line in f:
            if line.startswith('{"thm":') and f'"name":{later},' in line:
                r = json.loads(line)
                if r['thm']['name'] == later:
                    r['thm']['type'] = types[first]; line = json.dumps(r, **compact) + '\n'; done += 1
            g.write(line)
    assert done == 1, done
    print(f'swap: {one} now has the type of {two}')
elif mode == 'false':
    ids, last = names_of(src)
    false = ids['False']
    head = '{"const":{"name":%d,"us":[]},"ie":' % false
    expr = None
    with open(src) as f, open(dst, 'w') as g:
        for line in f:
            if expr is None and line.startswith(head): expr = json.loads(line)['ie']
            g.write(line)
        assert expr is not None, 'no expression for False'
        top, bad = last + 1, last + 2
        g.write(json.dumps({'in': top, 'str': {'pre': 0, 'str': 'KernelControl'}}, **compact) + '\n')
        g.write(json.dumps({'in': bad, 'str': {'pre': top, 'str': 'bad'}}, **compact) + '\n')
        g.write(json.dumps({'axiom': {'isUnsafe': False, 'levelParams': [], 'name': bad, 'type': expr}}, **compact) + '\n')
    print('false: added the axiom KernelControl.bad : False')
else:
    sys.exit(__doc__)
