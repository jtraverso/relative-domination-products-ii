"""Replay the finite witnesses with Python 3.10+ and no third-party packages."""
import argparse
import ast
from collections import Counter
from functools import reduce
from itertools import combinations, product
import json
from operator import or_
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
FULL = (1 << 11) - 1


def require(ok, what):
    if not ok:
        raise ValueError(what)


def union(masks):
    return reduce(or_, masks, 0)


def short(bag):
    # Every call includes the base. Pad any shorter cover to four distinct masks.
    return next((c for c in combinations(sorted(set(bag)), 4)
                 if union(c) == FULL), None)


def dominates(base, library, entry):
    return all(any(x & y == x for y in base + library) for x in entry)


def lean_data(root):
    """Read literal lists only, never evaluate a Lean program."""
    def literal(module, name):
        src = (root / 'Relative' / (module + '.lean')).read_text(encoding='utf-8')
        match = re.search(r'^def ' + name + r'\b[^\n]*?:=\s*(\[)', src, re.M)
        start = match.start(1)
        depth = 0
        for end in range(start, len(src)):
            depth += (src[end] == '[') - (src[end] == ']')
            if depth == 0:
                return ast.literal_eval(src[start:end + 1])
        raise ValueError(name)

    rows = json.loads((root / 'certificates.json').read_text(encoding='utf-8'))
    entries = literal('Input', 'entries')
    require(entries == [row['add'] for row in rows], 'Lean/JSON rows')
    bags = {}
    for path in (root / 'Relative').glob('Compact[0-9]*.lean'):
        for name in re.findall(r'^def (bag\d+) ', path.read_text(encoding='utf-8'), re.M):
            bags[name] = literal(path.stem, name)
    family = (root / 'Relative/CompactUpper.lean').read_text(encoding='utf-8')
    order = re.search(r'^def family := (.*)$', family, re.M).group(1)
    require(re.findall(r'bag\d+', order) == [f'bag{i}' for i in range(36)], 'bag order')
    data = dict(base=literal('Frontier', 'baseList'), original=literal('Models', 'original'),
                assignment=literal('Models', 'indices'), six=literal('Models', 'anchor'),
                alphabet=literal('Alphabet', 'alphabet'), entries=entries,
                libraries=[bags[f'bag{i}'] for i in range(36)],
                anchors=[entries.index(a) for a in literal('CompactLower', 'anchors')])
    return data, literal('Alphabet', 'blocks'), literal('Models', 'short'), literal('CompactLower', 'witnesses')


def witness(pool, w):
    return len(w) <= 4 and set(w) <= set(pool) and union(w) == FULL


def census(base, alphabet, top):
    # Exhaust every subset. A set containing an edge fails. Every independent
    # set lies in an independent maximal set, each checked directly for rank.
    require(all(not short(base + [x]) for x in alphabet), 'singleton ranks')
    edges = [(a, b) for a, b in combinations(alphabet, 2) if short(base + [a, b])]
    require(len(edges) == 43, 'edge count')
    bit = {a: 1 << i for i, a in enumerate(alphabet)}
    forbidden = [bit[a] | bit[b] for a, b in edges]
    good = {s for s in range(1 << len(alphabet)) if all(s & e != e for e in forbidden)}
    maximal = {s for s in good if all(s & b or s | b not in good for b in bit.values())}
    require((len(good), len(maximal)) == (1210, 17), 'census')
    require(maximal == {union(bit[a] for a in row) for row in top}, 'maximal sets')
    require(all(not short(base + row) for row in top), 'higher-order conflicts')
    return edges


def packing(base, inputs, libs, anchors):
    require(len(libs) == len(anchors) == len(set(anchors)), 'packing size')
    require(all(not short(base + lib) for lib in libs), 'library rank')
    incidence = [[i for i, lib in enumerate(libs) if dominates(base, lib, row)]
                 for row in inputs]
    require(all(incidence), 'uncovered entry')
    clashes = []
    for i, j in combinations(anchors, 2):
        w = short(base + inputs[i] + inputs[j])
        require(w, f'compatible anchors {i}, {j}')
        clashes.append([i, j, list(w)])
    require(sorted(i for j in anchors for i in incidence[j]) == list(range(len(libs))),
            'dual loads')
    return dict(incidence=incidence, incompatible=clashes)


def pair_domain(base, libraries, catalog):
    # For each possible union of at most k base masks, mark all its subsets.
    reachable = {0}
    levels = []
    for _ in range(3):
        reachable |= {a | b for a in reachable for b in base}
        covered = [i in reachable for i in range(FULL + 1)]
        for i in range(FULL, -1, -1):
            if covered[i]:
                for j in range(11):
                    covered[i & ~(1 << j)] = True
        levels.append(covered)
    fits = [sum(1 << j for j, lib in enumerate(libraries) if dominates(base, lib, [i]))
            for i in range(FULL + 1)]
    for a in range(FULL + 1):
        if levels[2][FULL ^ a]:
            continue
        for b in range(a, FULL + 1):
            if not levels[2][FULL ^ b] and not levels[1][FULL ^ (a | b)]:
                require(fits[a] & fits[b], (a, b))
    print('PASS all pairs of 11-bit masks, including repetitions')

    # Reconstruct both lists using the full mask space, without the alphabet.
    eligible = {a for a in range(FULL + 1)
                if not levels[0][a] and not levels[2][FULL ^ a]}
    larger = {a: [a | (1 << j) for j in range(11)
                  if not (a >> j & 1) and (a | (1 << j)) in eligible]
              for a in eligible}
    singles = {(a,) for a in eligible if not larger[a]}
    pairs = set()
    for a, b in combinations(sorted(eligible), 2):
        if (a & b) in (a, b) or levels[1][FULL ^ (a | b)]:
            continue
        if all(levels[1][FULL ^ (x | b)] for x in larger[a]) and all(
                levels[1][FULL ^ (a | y)] for y in larger[b]):
            pairs.add((a, b))
    require(len(singles) == 17 and len(pairs) == 210 and
            (singles | pairs) == set(map(tuple, catalog)), 'full-space catalog')
    print('PASS reconstructed 17 singletons and 210 pairs')


def check_text(data):
    text = (HERE / 'README.md').read_text(encoding='utf-8')
    rows = re.findall(r'^\| (\d+) \| ([\d, ]+) \| (.*) \|$', text, re.M)
    require([int(r[0]) for r in rows] == sorted(set(data['assignment'])), 'entry IDs')
    actual, selected = {}, []
    for i, masks, group in rows:
        require(masks == ', '.join(map(str, data['entries'][int(i)])), 'printed library')
        for mark, a, b in re.findall(r'(\*\*)?\((\d+), (\d+)\)', group):
            pair = (int(a), int(b))
            require(pair not in actual, 'repeated table pair')
            actual[pair] = int(i)
            if mark:
                selected.append(pair)
    require(actual == dict(zip(map(tuple, data['original']), data['assignment'], strict=True))
            and sorted(selected) == sorted(map(tuple, data['six'])), 'printed assignment')
    for masks in [data['base'][:11], data['base'][11:], data['alphabet']]:
        require(','.join(map(str, masks)) in text.replace(' ', ''), 'printed profiles')
    lines = [s for s in text.splitlines() if s.startswith('| $')]
    require(len(lines) == 2, 'triple table')
    for row, z, value in zip(lines, [552, 680], ['Yes', 'No'], strict=True):
        labels = ','.join(str(i) for i in range(11) if z >> i & 1)
        require(row == '| $' + str(z) + r'=\{' + labels + r'\}$ | Yes | ' + value + ' | No |',
                'printed triple')
    require([23, 1036] in data['entries'][17:] and
            not {23, 1036}.intersection(data['alphabet']) and '$(23,1036)$' in text,
            'pair outside alphabet')
    require(234 in data['entries'][0] and 453 in data['entries'][2] and
            {512, 1040} <= set(data['base']) and union([234, 453, 512, 1040]) == FULL,
            'entry and base suppliers')
    require(r'$\{18,69,680,1280\}$' in text, 'printed final cover')
    print('PASS printed tables, alphabet, selected requests and examples')


def replay(data, lean=None):
    base, orig, alphabet = (data[k] for k in ('base', 'original', 'alphabet'))
    e, libs, anchors = (data[k] for k in ('entries', 'libraries', 'anchors'))
    require(all(type(x) is int and 0 <= x <= FULL for row in [base] + e + libs + orig
                for x in row), 'mask bounds')
    require(len(base) == 17 and not short(base) and
            {15, 39, 384, 1040, 576} <= set(base) and
            union([15, 39, 384, 1040, 576]) == FULL, 'base rank')
    require(len(orig) == len(set(map(tuple, orig))) == 13 and all(len(t) == 2 for t in orig),
            'original pairs')
    require(sorted(set().union(*orig)) == alphabet and len(alphabet) == 17, 'alphabet')
    require(len(set(map(tuple, e))) == len(e) == 244 and
            Counter(map(len, e[17:])) == {1: 17, 2: 210}, 'inventory')
    require(all(not short(base + t) for t in e), 'entry ranks')
    edges = census(base, alphabet, e[:17])
    print('PASS 43 conflicts, 1210 admissible subsets, 17 maximal')
    ids = sorted(set(data['assignment']))
    require(ids == [1, 3, 6, 8, 12, 15] and all(dominates(base, e[i], row)
            for i, row in zip(data['assignment'], orig, strict=True)), 'grouping')
    six = [orig.index(t) for t in data['six']]
    small = packing(base, orig, [e[i] for i in ids], six)
    require(len(anchors) == 36 and all(0 <= i < 244 for i in anchors), 'anchor IDs')
    large = packing(base, e, libs, anchors)
    print('PASS 13 / 6 and 244 / 36, all 15 + 630 separations, unit dual loads')
    x, y = [18, 69, 552], [18, 69, 680]
    require(not short(base + x) and not any(dominates(base, lib, x) for lib in libs),
            'missed triple')
    require(all(not short(base + list(t)) for t in product(y, repeat=2)) and
            witness(base + y, y + [1280]) and y[2] == x[2] | (1 << 7), 'failed pair test')
    require(all(not short(base + list(t)) for t in product(x, repeat=2)) and
            not any(dominates(base, lib, y) for lib in libs), 'triple table')
    print('PASS both triples')
    pair_domain(base, libs, e[17:])
    check_text(data)
    if lean:
        source, blocks, shorts, triangle = lean_data(lean)
        require(source == data, 'snapshot differs from Lean')
        require(sorted(tuple(sorted(t)) for t, _ in blocks) == edges and
                all(witness(base + t, w) for t, w in blocks), 'Lean conflicts')
        require(all(any(witness(base + orig[i] + orig[j], w) for w in shorts)
                    for i, j in combinations(six, 2)), 'Lean six')
        require(all(len(set(triangle[i][j])) == 4 and
                    witness(base + e[anchors[i]] + e[anchors[j]], triangle[i][j])
                    for i, j in combinations(range(36), 2)), 'Lean 36')
        print('PASS frozen Lean lists, certificates.json and all supplied witnesses')
    return dict(conflicts=edges, thirteen=small, frontier=large)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean', type=Path, help='path to the released lean directory')
    parser.add_argument('--export', type=Path, help='write a new JSON file of incidences and clashes')
    args = parser.parse_args()
    report = replay(json.loads((HERE / 'data.json').read_text(encoding='utf-8')), args.lean)
    if args.export:
        with args.export.open('x', encoding='utf-8') as out:
            json.dump(report, out)
            out.write('\n')
