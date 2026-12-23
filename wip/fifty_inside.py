"""Is the perfect 50 inside one of the formula's networks?

Results (23 December 2026): it is not inside the 57, 73, 91, 133 or 183
(8, 9, 10, 12 and 14 friends). For 17, 18 and 20 friends it is not known: each
search was stopped after 140 seconds. The first four were confirmed with a
separate solver (OR-Tools); the 183 only has this script's answer.
The search also found the 50 in 20 out of 20 made-up networks that hid it.

    python checks/fifty_inside.py            tries q = 7, 8, 9 and 11
    python checks/fifty_inside.py 11 13      tries the q you ask for (friends = q + 1)
    python checks/fifty_inside.py 11 --limit 3600      stops each search after an hour

Why it is enough to look for an exact copy (same friends, same strangers):
in the 50, two strangers are always opposite corners of some pentagon, so an
extra line between them would close a square with the other three lines.
The formula's networks have no squares, so no extra line can be there.
"""
import sys
import time
from itertools import combinations


# ---------- numbers: a field with q elements ----------
def field(q):
    """Addition and multiplication tables. Elements are 0..q-1, written in base p."""
    p = next(i for i in range(2, q + 1) if q % i == 0)
    n, r = 0, q
    while r % p == 0:
        r //= p
        n += 1
    if r != 1:
        raise ValueError(f'{q} is not a prime or a power of a prime')

    def digits(x):
        return [x // p ** i % p for i in range(n)]

    def number(ds):
        return sum(d * p ** i for i, d in enumerate(ds))

    def times(a, b, low):
        """Multiply polynomials, using x^n = -(low) to bring it back down."""
        out = [0] * (2 * n - 1)
        for i, u in enumerate(digits(a)):
            for j, v in enumerate(digits(b)):
                out[i + j] += u * v
        for i in range(2 * n - 2, n - 1, -1):
            for j in range(n):
                out[i - n + j] -= out[i] * low[j]
        return number([c % p for c in out[:n]])

    add = [[number([(u + v) % p for u, v in zip(digits(a), digits(b))])
            for b in range(q)] for a in range(q)]
    for code in range(q):
        low = digits(code)
        mul = [[times(a, b, low) for b in range(q)] for a in range(q)]
        if all(mul[a][b] for a in range(1, q) for b in range(1, q)):
            return add, mul
    raise ValueError(f'no field found for {q}')


# ---------- networks, as lists of sets of friends ----------
def join(A, u, v):
    if u != v:
        A[u].add(v)
        A[v].add(u)


def formula(q):
    """Brown's network: q^2 + q + 1 people, at most q + 1 friends."""
    add, mul = field(q)
    P = [(1, a, b) for a in range(q) for b in range(q)] + [(0, 1, a) for a in range(q)] + [(0, 0, 1)]
    A = [set() for _ in P]
    for i, x in enumerate(P):
        for j in range(i):
            y = P[j]
            if add[add[mul[x[0]][y[0]]][mul[x[1]][y[1]]]][mul[x[2]][y[2]]] == 0:
                join(A, i, j)
    return A


def fifty():
    """The perfect 50: 5 pentagons and 5 stars."""
    A = [set() for _ in range(50)]
    for h in range(5):
        for j in range(5):
            join(A, 5 * h + j, 5 * h + (j + 1) % 5)
            join(A, 25 + 5 * h + j, 25 + 5 * h + (j + 2) % 5)
            for i in range(5):
                join(A, 5 * h + j, 25 + 5 * i + (h * i + j) % 5)
    return A


def ten():
    """The perfect 10, to test the search."""
    A = [set() for _ in range(10)]
    for j in range(5):
        join(A, j, (j + 1) % 5)
        join(A, j, j + 5)
        join(A, j + 5, (j + 2) % 5 + 5)
    return A


def check(A, people, friends):
    assert len(A) == people
    assert max(map(len, A)) == friends
    for u in range(people):
        assert len({u} | A[u] | {w for v in A[u] for w in A[v]}) == people, 'more than 2 steps'
        for v in range(u):
            assert len(A[u] & A[v]) <= 1, 'a square'


# ---------- quick test: who could be one of the 50? ----------
def strangers(A, group):
    """The most people in the group with no two of them friends.

    In a network without squares, each person in the group knows at most
    one other person in it, so it is one per pair plus the people left alone.
    """
    pairs = sum(len(A[v] & group) for v in group) // 2
    return len(group) - pairs


def possible(A, need):
    """Remove people who can't have `need` friends who are strangers, until nothing changes."""
    left = set(range(len(A)))
    while True:
        bad = {v for v in left if strangers(A, A[v] & left) < need}
        if not bad:
            return left
        left -= bad


# ---------- the full search ----------
class OutOfTime(Exception):
    pass


def bits(s):
    return sum(1 << v for v in s)


def ones(m):
    while m:
        low = m & -m
        yield low.bit_length() - 1
        m ^= low


def find(small, big, shuffle, limit=None):
    """Look for an exact copy of `small` inside `big`. Gives the places, or None.

    `shuffle` says that all people in `small` are equal and that the friends of
    any one of them can be put in any order (true for the 10 and the 50), so
    the first person's friends are tried only once, not in every order.
    """
    need = min(map(len, small))
    left = possible(big, need)
    if len(left) < len(small):
        return None
    everyone = bits(left)
    F = [bits(A) & everyone for A in big]
    S = [sorted(A) for A in small]
    n = len(small)
    end = time.time() + limit if limit else None
    count = 0

    def go(place, cand):
        """cand[v]: the places still open for each person v who has none yet."""
        nonlocal count
        count += 1
        if end and count % 1000 == 0 and time.time() > end:
            raise OutOfTime
        if not cand:
            return place
        v = min(cand, key=lambda w: cand[w].bit_count())
        for x in ones(cand[v]):
            new = put(v, x, cand)
            if new is not None:
                found = go({**place, v: x}, new)
                if found:
                    return found
        return None

    def put(v, x, cand):
        out = {}
        for w, c in cand.items():
            if w == v:
                continue
            c &= F[x] if w in small[v] else ~F[x] & ~(1 << x)
            if not c:
                return None
            out[w] = c
        return out

    start = {v: everyone for v in range(n)}
    if not shuffle:
        return go({}, start)

    for x in sorted(left):
        first = put(0, x, start)
        if first is None:
            continue
        for group in combinations(ones(F[x]), len(S[0])):
            if any(F[a] >> b & 1 for a, b in combinations(group, 2)):
                continue
            place, cand = {0: x}, first
            for v, y in zip(S[0], group):
                cand = put(v, y, cand)
                if cand is None:
                    break
                place[v] = y
            if cand is not None:
                found = go(place, cand)
                if found:
                    return found
    return None


def confirm(small, big, place):
    assert len(set(place.values())) == len(small)
    for u in range(len(small)):
        for v in range(u):
            assert (v in small[u]) == (place[v] in big[place[u]])


# ---------- run ----------
def main():
    args = sys.argv[1:]
    limit = None
    if '--limit' in args:
        i = args.index('--limit')
        limit = float(args[i + 1])
        del args[i:i + 2]
    qs = [int(a) for a in args] or [7, 8, 9, 11]

    small = fifty()
    check(small, 50, 7)
    check(ten(), 10, 3)

    # The search has to find what we already know is there
    thirteen = formula(3)
    check(thirteen, 13, 4)
    place = find(ten(), thirteen, True)
    assert place, 'the search missed the 10 inside the 13'
    confirm(ten(), thirteen, place)
    turned = [set() for _ in range(50)]
    for u in range(50):
        for v in small[u]:
            join(turned, (u * 7 + 3) % 50, (v * 7 + 3) % 50)
    place = find(small, turned, True)
    assert place, 'the search missed the 50 inside itself'
    confirm(small, turned, place)
    print('tests passed: finds the 10 in the 13, and the 50 in a shuffled 50')

    for q in qs:
        big = formula(q)
        check(big, q * q + q + 1, q + 1)
        left = possible(big, 7)
        print(f'{q + 1} friends, {len(big)} people: {len(left)} could be one of the 50', flush=True)
        if len(left) < 50:
            print('   NO: not enough people')
            continue
        t = time.time()
        try:
            place = find(small, big, True, limit)
        except OutOfTime:
            print(f'   NOT KNOWN: stopped after {limit:.0f} seconds')
            continue
        if place:
            confirm(small, big, place)
            print(f'   YES, in {time.time() - t:.0f} seconds:', [place[v] for v in range(50)])
        else:
            print(f'   NO: searched everything in {time.time() - t:.0f} seconds')


if __name__ == '__main__':
    main()
