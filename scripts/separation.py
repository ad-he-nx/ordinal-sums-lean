"""Exact checks for the mean-rank bounds and examples in Sections 9–12.

Run with Python 3.10 or later. These finite checks complement the proofs
of the bounds and the limiting constructions in the paper.
"""
from collections import Counter
from fractions import Fraction as R
from itertools import combinations
from math import comb

if not __debug__:
    raise RuntimeError("Run without -O so that all checks are active.")

Q = R(36487, 100000)

def root_bounds(q, coeff):
    # The positive root of (1-q)t^2 - coeff*q*t - 2q = 0.
    def poly(t):
        return (1-q)*t*t - coeff*q*t - 2*q
    lo, hi = R(1), R(3)
    assert poly(lo) < 0 < poly(hi)
    for _ in range(72):
        mid = (lo+hi)/2
        if poly(mid) < 0:
            lo = mid
        else:
            hi = mid
    return lo, hi

def endpoint(q, side):
    b = root_bounds(q, 2)[side]
    s = root_bounds(q, 3)[side]
    return 3/(b*s) + (b+s)/(b*b*s*s) - 1

def cubic(q):
    return q**3-q**2+3*q-1

def transitions():
    assert cubic(R("0.3611030805")) < 0 < cubic(R("0.3611030806"))
    # The expression is decreasing in each of b and s.
    assert endpoint(R("0.3648628465"), 1) > 0
    assert endpoint(R("0.3648628466"), 0) < 0
    assert 2*Q/(1-Q) < R("1.16")
    assert R("1.61") < root_bounds(R(1,3), 2)[0]
    b = root_bounds(Q, 2)[1]
    assert b < R("1.8") and root_bounds(Q, 3)[1] < R("2.24")
    assert 3-Q*b*(1+1/b)**3 < R("0.527")
    q = R(167,500)
    assert 1-(1+q)**2/(4*(1-q)) == R(221111,666000)
    print("Both transition intervals and the rational tolerance agree.")

def table():
    # Endpoints are in hundredths. The first moving endpoint is handled
    # by the identity H_3(s) = D_3(s) in the paper.
    entries = [
        ("H", 3, 272, 528),
        ("D", 4, 272, 527, 328, 530),
        ("H", 4, 328, 530, 370, 531),
        ("D", 5, 370, 535, 428, 537),
        ("H", 5, 428, 535, 470, 537),
        ("D", 6, 470, 543, 530, 544),
        ("H", 6, 530, 543, 565, 545),
        ("D", 7, 565, 549, 665, 530),
        ("D", 8, 665, 558, 765, 541),
        ("D", 9, 765, 566, 865, 551),
        ("D", 10, 865, 575, 1000, 536),
    ]
    for kind, k, *row in entries:
        for x, target in zip(row[::2], row[1::2]):
            t = R(x,100)
            r = 1+1/t
            cost = k-Q*t*r**k
            if kind == "H":
                cost += (1-Q*r**(k-2)*(1+2/t))/2
            assert (1000*cost)//1 == target, (kind, k, t)
    c = R(1,2)-R(1,33)
    assert Q*R("2.719") < 1
    assert 11-Q*11*R("2.719")/(1+c/11) > R("0.533")
    print("All 21 fixed table entries and the large-t estimate agree.")

def examples(m, n, second):
    N = m+n+3
    hist = Counter()
    ranks = [0]*N
    for A in combinations(range(N), m+2):
        B = [i for i in range(N) if i not in A]
        x, z, y = A[m], A[m+1], B[n]
        if second:
            if B[n-1] > z or (n >= 2 and B[n-2] > x):
                continue
        elif B[n-1] > x:
            continue
        hist[y-x] += 1
        for i,j in enumerate((*A,*B)):
            ranks[i] += j
    T = comb(m+n,m)
    U = comb(m+n-1,m) if second else 0
    exact = Counter({1:T, 2:T+U})
    if U:
        exact[3] = U
    for j in range(m+1):
        exact[-j-1] = comb(m+n-j,n)
    assert hist == exact, (m,n,second)
    t, v, c = 1+R(m,n+1), 1+R(m,n+2), R(U,T)
    den = t + 2 + 2*c
    assert R(sum(k for j,k in hist.items() if j < 0),hist.total()) == t/den
    assert R(sum(j*k for j,k in hist.items()),hist.total()) == (3+5*c-t*v)/den
    # The claim about the order of the means is made for p <= q_*.
    if t/den <= R("0.3648628465"):
        assert ranks[-2] < ranks[m] < ranks[-1] < ranks[m+1]

if __name__ == "__main__":
    transitions()
    table()
    for m in range(1,7):
        for n in range(1,7):
            for second in (False,True):
                examples(m,n,second)
    print("Both extension histograms and both moment formulas agree for 1 <= m,n <= 6.")
