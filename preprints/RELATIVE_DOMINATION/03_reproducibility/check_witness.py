"""Independent finite replay for the unrestricted eleven-row theorem (stdlib only)."""
from itertools import combinations
from functools import reduce, cache
from operator import or_
from pathlib import Path
import json

REAL = (15,39,7,25,24,98,96,384,384,512,1024)
BASE = REAL + (640,1280,1040,576,193,316)


def check(ok, where):
    if not ok:
        raise ValueError(where)

def join(xs):
    return reduce(or_,xs,0)

def bits(n):
    return [1<<j for j in range(n.bit_length()) if n>>j & 1]

@cache
def distances(P):
    # Breadth-first enumeration of unions, then minimize over supersets.
    u = join(P)
    d = [u+1]*(u+1)
    d[0] = 0
    queue = [0]
    for mask in queue:
        for h in P:
            if d[mask|h] > d[mask]+1:
                d[mask|h] = d[mask]+1
                queue.append(mask|h)
    for bit in bits(u):
        for i in range(u+1):
            d[i] = min(d[i],d[i|bit])
    return d


U = 2047
blocks = (7, 24, 96, 640, 1280)
rank = distances(BASE)
colors = [sum(1 << c for c,b in enumerate(blocks) if b & m) for m in range(U+1)]
horizontal = [join(REAL[x] for x in range(11) if r >> x & 1) for r in range(U+1)]


def shapes():
    count = 0
    for e in range(5):
        # Requiring only the aggregate rank condition enlarges the search space.
        for z in range(U+1 if e else 1):
            if rank[U^z] < 5-e:
                continue
            for r in range(512):
                w = r.bit_count() + e
                if w >= 5:
                    continue
                need = colors[U ^ (horizontal[r] | z)]
                occ = colors[r]
                free = 31 ^ (occ | need)
                if (occ | free).bit_count() <= w:
                    continue
                count += 1
                check((occ | free).bit_count() == w+1 and w >= 3 and e >= 1, (z,r,e))
                check((r&128 and need&8 and free&16) or
                      (r&256 and need&16 and free&8), ('twin',z,r,e))
                if w == 3 and e == 1:
                    check(free == {129:18,258:12,257:10,288:9}.get(r), ('tight',z,r))
    print('PASS exceptional encodings',count)


def guards(q,t,h):
    d = q&18 or t&8
    e = q&12 or t&16
    ok = (q&1 or not h&4 or (d and e) or (d and not h&1) or (e and not h&2))
    twin = (q&24 or ((not h&512 or q.bit_count()>=2) and
            (not h&1024 or (q.bit_count()>=2 and (q&2 or t&1) and (q&1 or t&4)))))
    return ok and twin


def receivers():
    count = 0
    for z in range(U+1):
        if rank[U^z] < 4:
            continue
        for r in [0]+[1<<x for x in range(9)]:
            h = horizontal[r] | z
            o = colors[r]
            for t in (0,1,2,4,8,16):
                if t & (o | colors[U^h]):
                    continue
                count += 1
                check(any(guards(q,t,h) and (q.bit_count()<2 or q&24 or
                      not q&1 or (o|t)&1) for q in range(32) if
                      q.bit_count()==1+r.bit_count() and not (o|t)&~q), (z,r,t))
    print('PASS small receivers',count)


def reception():
    tests = [7]*3+[9]*2+[24,34,44,50,69,80,96,96,104,129,136,192,224,278,278,
        290,388,400,448]+[512]*4+[536,640,768]+[1024]*6+[1304,1536]
    dual = [[7],[10],[10],[1,9],[5,11,16],[9,15,16],[0,5,7,13],[0,5,11,12],
            [0,7,13,14],[0,12,14,16],[1,4,7,14],[1,4,12,14],[1,4,12,15]]

    def receives(a,t):
        return bool(t & sum(1<<i for i in a)) or not t & ~join(BASE[i] for i in a)

    check(sum(map(len,dual))==len(tests)==39 and min(tests)>0, 'objective')
    for k in range(5):
        for a in combinations(range(17),k):
            check(sum(receives(a,t) for t in tests) <= 8*k, ('primal',a))
    for t in range(1,U+1):
        check(sum(receives(a,t) for a in dual)>=8, ('dual',t))
    print('PASS relative fractional fair reception = 39/8')


if __name__ == '__main__':
    shapes()
    receivers()
    reception()

def literal_checks():
    check(rank[U] == 5 and join(BASE[i] for i in (0,1,7,13,14)) == U, "rank five")
    check(U ^ join(BASE[i] for i in (1,7,13,14)) == 1<<3,"hole on the base")
    from masks import check_masks
    nine = check_masks()
    check(nine[8] == 256 and [i for i,n in enumerate(nine) if n & 256] == [8], "forced singleton")
    other = nine[:8] + nine[9:]
    check(all(0 <= n < 256 and n.bit_count() <= 4 for n in other), "four-row limit")
    check(all(x+y != 255 for x in nine for y in nine), "no complementary masks")
    check(all(x|y != 255 for x in other for y in other), "two profiles cannot cover eight rows")
    check(join(nine[i] for i in (2,3,5,8)) == 511, "four real rows suffice")
    print("PASS forced singleton, size bound, no complementary pair, and four-row cover")
    check(distances(nine)[511] == 4 and 511 ^ join(nine[i] for i in (2,3,5)) == 256,"rank four and hole")
    check(all(((nine[i]>>j) & 1) == ((nine[j]>>i) & 1) for i in range(9) for j in range(9)), "symmetry")
    eligible = [z for z in range(U+1) if rank[U^z]>=4]
    check([z for z in eligible if not any(z != x and z & x == z for x in eligible)] ==
          [15,46,206,234,237,286,311,315,316,469,470,549,553,556,680,853,1044,1068,1320], "maxima")
    for n in range(4):
        for a in combinations(range(17), n):
            occ = sum(1<<i for i in a if i < 11)
            hor = join(BASE[i] for i in a)
            check(sum(bool(occ & t) or not t & ~hor for t in (1,48,1408,512)) <= n, a)
    print("PASS both ranks, both sharp stocks, 19 maximal masks, and four integral blocks")

if __name__ == '__main__':
    literal_checks()
