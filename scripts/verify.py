#!/usr/bin/env python3
"""Check all estimates and insertion scores for the single-child argument.

Python 3.10 or later. No third-party modules. Every mathematical comparison
in this file uses integers or fractions. The C++ program checks the sums
over exterior orders, using the integer rows emitted here.
"""
from collections import Counter
from fractions import Fraction as Q
import hashlib
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1] / "data"
SCALE = 3_000_000
DIGEST = "71021ecc76fca4d10b2bf15e70b7cec405fa326b1d3c1534784cba46387b0cc1"
D, a, b = map(Q, ("1.688", ".44", ".0938"))
ONE_THIRD = Q(1, 3)


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def L(m):
    require(m >= 0, "Negative span")
    return max(Q(".6666")*m, Q(".70")*m-Q(".072"))


def C(p):
    require(0 <= p <= ONE_THIRD, "Exceptional probability")
    return (1-3*p)/(4-3*p)


def gap(h, M):
    return h+a+b*(h-M)


def small_mean():
    t = Q(7, 100)
    M = (8+2*t)/3
    B = 2*t/(3+3*t)
    for j in range(19, 30):
        A = j-1-D
        h = A+ONE_THIRD+C(B)*(A-M)
        require(A >= M and gap(h, M) > j+1+D, "Small mean exclusion")
    low = (2-t)/3*(1/(16+D)+1/(17+D))
    require(low > t, "Small mean comparison")
    require((1+D-a)/b < 24 and 24+Q(10, 3)+D < 30, "Label bound")
    require(t/(3+3*t) > Q(65, 3000), "First exterior mark")
    print("Small mean excluded. Lower bound in the last comparison:", low)


def survival():
    # Retain only the weakest surviving lower bound at each last label.
    endpoints = [7, 15, 23, 30, 40, 55, 100]
    expected = [(9,11,389), (9,12,256), (10,10,1009),
                (10,12,356), (10,12,192), (10,13,145)]
    trials = 0
    for (p, q), ref in zip(zip(endpoints, endpoints[1:]), expected):
        lo, hi = Q(p, 100), Q(q, 100)
        e = lo/(1+lo)
        M = (8+2*hi)/3
        H = sum(5+r-(2-e)*(1-e)**r+L(5-r) for r in range(1, 6))/5
        prev = {8: H}
        sizes = []
        for step in (1, 2, 3):
            new, excess = {}, []
            B = Q(0) if step == 1 else 2*hi/(3+3*hi)
            for i, h in prev.items():
                for j in range(i+1, 30):
                    trials += 1
                    x = j-1
                    A = max(x-D, h+L(x-i))
                    if 8 < i < x:
                        A = max(A, gap(h, M)+L(x-i-1))
                    require(A >= M, "Sign in the delayed rank bound")
                    y = max(j-D, (A+a-b*M)/(1-b), A+ONE_THIRD+C(B)*(A-M))
                    diff = gap(y, M)-(j+1+D)
                    excess.append(diff)
                    if diff <= 0:
                        new[j] = min(new.get(j, y), y)
            prev = new
            sizes.append(len(prev))
        require(not prev and excess and min(excess) > 0, "A triple remains")
        row = (*sizes[:2], (1000*min(excess))//1)
        require(row == ref, "Survival table differs")
        print(f"100t in [{p},{q}]: states {sizes}, last excess >= {row[2]}/1000")
    print("Transitions in the six intervals:", trials)


def delayed():
    # Values of (4 - 3B) times the excess at the five endpoints per mask.
    for mask, M, K, j, ref in [
        (3, Q(8,3), Q("3.41"), 17, [57, 290, 278, 97, 1325]),
        (5, Q(10,3), Q("3.62"), 18, [54, 780, 529, 335, 1356])]:
        mid = (Q(".30")*j - K + Q(".072") - D)/12
        limit = (3+D-K)/12
        require(0 < mid < limit < ONE_THIRD, "Breakpoints")
        end = (K-Q(".072")+D+12*limit)/Q(".30")
        require(j-1 < end-40*limit < j, "Nearest integers")
        require(Q(".70")*(1+b)*(1+C(Q(0))) < 1, "Left slope")
        require((1+b)*(1+C(limit)) > 1, "Right slope")
        data = []
        for B, x in [(Q(0),j-1), (Q(0),j), (mid,j-1), (mid,j), (limit,end)]:
            A = max(x-D, Q(".7")*x+K-Q(".072")+12*B)
            h = A+ONE_THIRD+C(B)*(A-M)
            G = (4-3*B)*(gap(h, M)-x-2-D)
            require(G > 0, "Delayed rank, mask "+str(mask))
            data.append((1000*G)//1)
        require(data == ref, "Delayed rank table differs")
        print(f"Mask {mask}: positive lower bounds in thousandths {data}")


def ideal(d, m):
    return all(not (m >> i & 1) or (m & s) == s for i, s in enumerate(d))


def coverage(records):
    lookup = set(records)
    shared = 0
    def visit(d):
        nonlocal shared
        if len(d) == 8 and 3 not in d and 5 not in d:
            shared += 1
            return
        if d in lookup:
            lookup.remove(d)
            return
        require(len(d) < 10, f"Uncovered prefix {d}")
        for m in range(3, 1 << len(d)):
            if ideal(d, m):
                visit(d+(m,))
    visit((0,0,1))
    require(not lookup and shared == 144, "Coverage or unused scores")
    counts = Counter(map(len, records))
    require(counts == {6:56, 7:378, 8:835, 9:1322, 10:282}, "Prefix counts")
    print("Scored prefixes by length:", dict(sorted(counts.items())))
    print("Other prefixes excluded at eight:", shared)


def caps(d):
    # All bounds in thousandths. Each step rounds upwards, if needed.
    upper = [1334, 2334, 3334] + [1000*j+1688 for j in range(4, len(d)+1)]
    last = {0:0, 1:1334, 3:2667, 5:3334, 7:4000}
    for j in range(len(d)-1, 0, -1):
        upper[j-1] = min(upper[j-1], upper[j]-666)
        for i in range(j):
            if d[j] >> i & 1:
                upper[i] = min(upper[i], upper[j]-1000)
                if d[i] in last:
                    upper[i] = min(upper[i], (upper[j]+last[d[i]]+1)//2)
    return upper


def tail_limit(h, s):
    # h is the bound on 1000*(h_i-|D_i|). The result is in millionths.
    require(h >= 1000, "Mean below the first possible rank")
    if s <= 0 or h >= 1000*(s+1):
        return 10**6
    den = 10**4
    def enough(z):
        return 1000*sum(z**k*den**(s-k) for k in range(s+1)) >= h*den**s
    left, right = 0, den
    while right-left > 1:
        mid = (left+right)//2
        if enough(mid):
            right = mid
        else:
            left = mid
    require(enough(right) and (right == 1 or not enough(right-1)), "Geometric cap")
    return (10**6*right**s+den**s-1)//den**s


def compile_row(line, data, counts):
    n, q, horizon, *items = data
    require(6 <= n <= 10 and 1 <= horizon <= 31, "Header")
    d = tuple(items[:n])
    require(len(d) == n and d[:3] == (0,0,1), "First labels")
    for j, m in enumerate(d):
        require(0 <= m < 2**j and ideal(d[:j], m), "Not a predecessor ideal")
        if j >= 3:
            require((m & 1) and (m & 6), "Invalid opening")
    require(q in (0,3,4,5), "Score type")
    if q == 4:
        require(3 not in d, "Mask 3 must be absent")
    if q in (3,5):
        require(n >= 7 and (q not in d or
                (d.count(q) == 1 and 8-q in d and d.index(8-q) < d.index(q))),
                "No guaranteed later label")
    weights = iter(items[n:])
    def read(kind):
        z = next(weights, None)
        require(z is not None and z >= 0, f"Coefficient in row {line}")
        counts[kind] += int(z != 0)
        return z

    bound = caps(d)
    rank = [0]*n
    inv = [[0]*n for _ in d]
    tail = [[0]*n for _ in d]
    constant = fee = mark = 0
    for i, cap in enumerate(bound):
        v = read("rank")
        rank[i] += SCALE*v
        constant -= 3000*cap*v
    for j in range(n):
        for i in range(j):
            if not (d[j] >> i & 1):
                v = read("inversion")
                inv[i][j] += SCALE*v
                constant -= 10**6*v
    for i in (0,1):
        v = read("reverse")
        inv[i][i+1] -= SCALE*v
        constant += 10**6*v
    if q == 4:
        mark = 4
        v = read("mark")
        fee -= SCALE*v
        constant += 130000*v
    if q in (3,5):
        p = 1 if q == 3 else 2
        mark = 1 << p
        for i in range(6,n):
            v = read("mark")
            rank[i] += SCALE*v
            constant -= 30000*(70*(i+1)+(341 if q == 3 else 362))*v
            inv[p][n-1] -= 12*SCALE*v
            fee -= 12*SCALE*v
    for i in range(n):
        r = d[i].bit_count()
        for m in range(n):
            v = read("tail")
            if v:
                limit = tail_limit(bound[i]-1000*r, horizon+1+m-r)
                tail[i][m] += SCALE*v
                constant -= 3*limit*v
    require(next(weights, None) is None, "Trailing weights")
    fields = [line,n,horizon,mark,constant,fee,*d,*rank,
              *(x for row in inv for x in row), *(x for row in tail for x in row)]
    require(all(-(2**63) <= x < 2**63 for x in fields), "Coefficient range")
    return d, " ".join(map(str, fields))


def integer_rows():
    raw = (ROOT/"scores.txt").read_bytes()
    require(hashlib.sha256(raw).hexdigest() == DIGEST, "Score file digest")
    prefixes, rows, counts = set(), [], Counter()
    for line, text in enumerate(raw.decode("ascii").splitlines(), 1):
        d, row = compile_row(line, list(map(int, text.split())), counts)
        require(d not in prefixes, "Repeated prefix")
        prefixes.add(d)
        rows.append(row)
    coverage(prefixes)
    require(counts == dict(rank=9346, inversion=8028, reverse=1217, mark=196, tail=932),
            "Wrong number of nonzero coefficients")
    print("Nonzero weights:", sum(counts.values()), dict(counts), flush=True)
    return ("\n".join(rows)+"\n").encode("ascii")


def main():
    small_mean()
    survival()
    delayed()
    rows = integer_rows()
    require(len(sys.argv) == 2, "Pass the file of integer rows to compare.")
    require(rows == Path(sys.argv[1]).read_bytes(), "The two expansions differ")
    print("Both expansions of the score data agree.")


if __name__ == "__main__":
    main()
