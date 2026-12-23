"""Search a graph for a Desargues figure with all incidences but one, where the last one is forbidden.
Finding one shows that the graph fits in no plane over any field."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from itertools import combinations, permutations
from fit import A50, sub, cut, PIECES
def broken(A):
    N = cut(A); n = len(A)
    def m(x, y):
        if x == y: return None
        r = A[x] & A[y]; return next(iter(r)) if r else None
    count = 0; ex = None
    for c in range(n):
        for a, b, d in combinations(sorted(A[c]), 3):
            for u1, u2 in combinations(sorted(A[a]-{c}), 2):
                for v1, v2 in permutations(sorted(A[b]-{c}), 2):
                    x1, y1 = m(u1, v1), m(u2, v2)
                    if x1 is None or y1 is None or x1 == y1: continue
                    z1 = m(x1, y1)
                    if z1 is None: continue
                    for w1, w2 in permutations(sorted(A[d]-{c}), 2):
                        x2, y2, x3, y3 = m(u1, w1), m(u2, w2), m(v1, w1), m(v2, w2)
                        if None in (x2, y2, x3, y3) or x2 == y2 or x3 == y3: continue
                        z2, z3 = m(x2, y2), m(x3, y3)
                        if None in (z2, z3): continue
                        P = [(z1, z2, z3), (z2, z1, z3), (z3, z1, z2)]
                        for q, r, t in P:
                            s = m(r, t)
                            if s is not None and (q, s) in N:
                                return dict(centre=c, lines=(a, b, d), T1=(u1, v1, w1), T2=(u2, v2, w2), z=(z1, z2, z3), point=q, axis=s)
    return None
if __name__ == '__main__':
    S = dict(PIECES); S['50'] = set(range(50))
    # maximum independent set of 15: greedy exact search
    import random; random.seed(2)
    while True:
        I = set(); C = set(range(50))
        while C: v = random.choice(sorted(C)); I.add(v); C -= A50[v] | {v}
        if len(I) == 15: break
    S['35: minus 15 strangers'] = set(range(50)) - I
    v = next(iter(I)); S['28: Coxeter'] = S['35: minus 15 strangers'] - A50[v]
    for k, H in S.items():
        A = sub(H); print(k, len(A), sorted({len(x) for x in A}), broken(A), flush=True)
