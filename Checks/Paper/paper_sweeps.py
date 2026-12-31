#!/usr/bin/env python3
"""paper_sweeps.py: the programs of lem:sweeps (RangeLIS/PaperText/Sweep*.lean) run by Lean and compared with brute force and with a second program.  Run in the root of the project after `lake build RangeLIS.PaperText.SweepText`.

1. Checks/Paper/PaperSweepsTree.lean: `build`, `ins`, `sub`, `pos` with small constants against a plain list, the array and the records after every few operations.  At the end the contents of all pages, as a hash, must be those of `Model` below, a
   python program for the same scheme that was written before the Lean programs, by another AI system.  Two planted errors (too few moves for an insertion) must give wrong answers.
2. Checks/Paper/PaperSweepsList.lean: `startW`, `editT`, `rangeW` with their own constants against a plain list, with empty places, a full list and operations that change nothing.  Two planted errors must be noticed.
A test, not a proof; the theorems are lem_sweeps, cor_single, thm_cube_single, thm_space_single."""
import re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor

MOD = 2305843009213693951
TREE = ((6, 2, 193, 72, 40, 1, 0, 300), (6, 2, 193, 72, 40, 2, 1, 300), (6, 2, 193, 72, 70, 3, 2, 300), (6, 2, 193, 72, 1, 4, 3, 300), (6, 2, 193, 72, 72, 5, 0, 300), (6, 3, 289, 648, 600, 6, 0, 120), (6, 3, 289, 648, 300, 7, 2, 120))


class Node:
    def __init__(s, i, par):
        s.i, s.par, s.ch, s.rec, s.cnt, s.open, s.dir, s.m, s.got = i, par, {}, [], 0, False, 0, None, 0


class Model:
    """Every node has k+2 slots for children; an open node sweeps to and fro."""
    def __init__(s, k, H, r):
        s.k, s.H, s.r, s.K = k, H, r, k + 2
        s.F = [k ** i * (2 * H - i) for i in range(H + 1)]
        s.root, s.page = Node(H, None), {}
        s.root.open = True

    def begin(s, x, j):
        y = x.ch.get(j)
        assert (y is None or y.cnt == 0) and 0 <= j < s.K, 'a target is not empty, or there is no slot left'
        y = x.ch[j] = Node(x.i - 1, x)
        x.m, x.got = j, 0
        return y

    def put(s, x, z, dr):
        y = x.ch.get(x.m) if x.m is not None else s.begin(x, 0 if dr > 0 else s.K - 1)
        if x.got == s.F[y.i]: y = s.begin(x, x.m + dr)
        x.got += 1
        if y.i == 0:
            y.rec.insert(len(y.rec) if dr > 0 else 0, z)
            s.page[z] = y
        else:
            y.dir = dr
            s.put(y, z, dr)
        y.cnt += 1
        if x.got == s.F[y.i]: s.close(y)

    def close(s, y):
        while y is not None and not y.open:
            z = y.ch.get(y.m) if y.i and y.m is not None else None
            y.open, y.m = True, None
            y = z

    def take(s, x, dr):
        for j in range(x.m + 1, s.K) if dr > 0 else range(x.m - 1, -1, -1):
            y = x.ch.get(j)
            if y is None or not y.cnt: continue
            while y.i: y = next(y.ch[j] for j in (range(s.K) if dr > 0 else range(s.K - 1, -1, -1)) if j in y.ch and y.ch[j].cnt)
            z = y.rec.pop(0 if dr > 0 else -1)
            while y is not x: y.cnt -= 1; y = y.par
            return z

    def sweep(s, x):
        if x.m is None:
            x.dir = -x.dir or 1
            s.begin(x, 0 if x.dir > 0 else s.K - 1)
        for _ in range(s.r):
            z = s.take(x, x.dir)
            if z is None:
                s.close(x.ch[x.m])
                x.m = None
                return
            s.put(x, z, x.dir)

    def build(s, recs):
        x = s.root
        x.dir = -1
        for z in reversed(recs): s.put(x, z, -1); x.cnt += 1
        if x.m is not None: s.close(x.ch[x.m]); x.m = None

    def insert(s, pred, z):
        y = p = s.page[pred]
        p.rec.insert(p.rec.index(pred) + 1, z)
        s.page[z] = p
        path = []
        while y is not None: y.cnt += 1; path.append(y); y = y.par
        for y in path:
            if y.i and y.open: s.sweep(y)

    def delete(s, z):
        y = s.page.pop(z)
        y.rec.remove(z)
        while y is not None: y.cnt -= 1; y = y.par


def pages(x, i, K):
    if x is None: return [[]] * K ** i
    return [x.rec] if i == 0 else [q for j in range(K) for q in pages(x.ch.get(j), i - 1, K)]


def model(k, H, r, n, n0, sd, mode, steps):
    """The same operations as `run` in PaperSweepsTree.lean; the hash of all pages."""
    lcg = lambda x: (x * 1103515245 + 12345) % 2 ** 31
    f, ref, z, q = Model(k, H, r), list(range(n0)), n0, n0 // 2
    f.build(ref)
    for u in range(steps):
        s1 = lcg(sd)
        sd = lcg(s1)
        v, w, l = s1 // 65536, sd // 65536, len(ref)
        if l > n or (l > 1 and mode == 2 and v % 100 < 45):
            j = 1 + w % (l - 1) if mode == 2 else l - 1 if q + 1 < l // 2 else 1
            f.delete(ref.pop(j))
            if 0 < q >= j: q -= 1
        else:
            j = q if mode in (0, 3) else (q if u % 2 == 0 else l - 1) if mode == 1 else w % l
            f.insert(ref[j], z)
            ref.insert(j + 1, z)
            z += 1
            if mode == 3: q = j + 1
    h = 1
    p = pages(f.root, H, k + 2)
    if [z for x in p for z in x] != ref: sys.exit('PAPER SWEEPS FAILED: the model itself is wrong')
    for x in p:
        for z in x: h = (h * 1000003 + z + 1) % MOD
        h = (h * 31 + 7) % MOD
    return h


def lean(f):
    r = subprocess.run(['lake', 'env', 'lean', f'Checks/Paper/{f}.lean'], capture_output=True, text=True)
    if r.returncode: sys.exit(f'PAPER SWEEPS FAILED: {f}\n{(r.stdout + r.stderr)[:3000]}')
    return [l for l in r.stdout.split('\n') if 'bad=' in l]


def main():
    with ThreadPoolExecutor(3) as ex: tree, lists, once = ex.map(lean, ('PaperSweepsTree', 'PaperSweepsList', 'PaperSweepsOnce'))
    bad = lambda l: int(re.search(r'bad=(\d+)', l)[1])
    err = [] if [len(tree), len(lists), len(once)] == [9, 6, 9] else [f'{len(tree)}, {len(lists)}, {len(once)} runs']
    if any('with doubles 0,' in l or 'of editW 0;' in l and 'n=1 ' not in l for l in once): err.append('no position came twice: the test of `onceS` is empty')
    lists = [l for l in lists + once if 'plant=0' in l] + [l for l in lists + once if 'plant=0' not in l]
    for l, a in zip(tree, TREE):
        k, H, r, n, n0, _, mode, steps = a
        if not l.startswith(f'k={k} h={H} r={r} n={n} n0={n0} mode={mode} steps={steps}:'): err.append('another run: ' + l)
        if bad(l) or int(re.search(r'HASH (\d+)', l)[1]) != model(*a): err.append(l)
    err += [l for l in lists if 'plant=0' in l and bad(l)]
    planted = tree[7:] + [l for l in lists if 'plant=0' not in l]
    err += ['planted and not found: ' + l for l in planted if not bad(l)]
    if err: sys.exit('PAPER SWEEPS FAILED:\n' + '\n'.join(err))
    ops = sum(int(x) for l in tree[:7] + lists[:10] for x in re.findall(r'steps=(\d+)', l))
    print(f'PAPER SWEEPS OK: {len(tree) - 2 + 10} runs, {ops} operations, {len(TREE)} equal to the model; {len(planted)} planted errors found')


main()
