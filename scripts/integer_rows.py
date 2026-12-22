#!/usr/bin/env python3
"""Generate the integer rows of Section 6 from the supplied score weights."""
from collections import Counter
import hashlib
from pathlib import Path
import sys
import cap_paths
import tails

UNIT = 3_000_000
source = Path(__file__).resolve().parents[1] / "data" / "scores.txt"

def require(b, msg):
    if not b:
        raise SystemExit(msg)

def produce():
    require(hashlib.sha256(source.read_bytes()).hexdigest() == tails.DIGEST, "Input digest")
    limits = {(j,i,k):(w,p) for j,i,k,w,_,_,_,p in tails.extract(source)}
    sizes, counts = Counter(), Counter()
    for row,text in enumerate(source.read_text().splitlines(),1):
        n,q,h,*v = map(int,text.split())
        pred = v[:n]
        sizes[n]+=1
        require(4<=n<=10 and q in (0,2,3,4,5) and 1<=h<=31, "Row type")
        require(min(v[n:]) >= 0, "Negative coefficient")
        it = iter(v[n:])
        def read(k):
            w = next(it)
            counts[k] += int(w>0)
            return w
        rank = [0]*n
        inv = [[0]*n for _ in range(n)]
        tail = [[0]*n for _ in range(n)]
        z, mark = 0,0
        for i,(cap,_) in enumerate(cap_paths.paths(pred)):
            weight = read("rank")
            rank[i] += weight*UNIT
            z -= weight*cap*(UNIT//1000)
        for j in range(n):
            for i in range(j):
                if not (pred[j]>>i)&1:
                    weight = read("inversion")
                    inv[i][j] += weight*UNIT
                    z -= weight*(UNIT//3)
        for i in (0,1):
            weight = read("reverse")
            inv[i][i+1] -= weight*UNIT
            z += weight*(UNIT//3)
        p = 1 if q in (2,3) else 2
        if q in (2,4):
            weight = read("mark")
            z += weight*(65 if q==2 else 130)*(UNIT//3000)
            mark -= weight*UNIT
        elif q in (3,5):
            for i in range(6,n):
                weight = read("mark")
                rank[i] += weight*UNIT
                z -= weight*(70*(i+1)+(341 if q==3 else 362))*(UNIT//100)
                inv[p][n-1] -= 12*weight*UNIT
                mark -= 12*weight*UNIT
        for i in range(n):
            for m in range(n):
                weight = read("tail")
                if weight:
                    check,limit = limits.pop((row,i+1,m))
                    require(weight==check, "Wrong tail coefficient")
                    z -= weight*limit*(UNIT//1_000_000)
                    tail[i][m] = weight*UNIT
        require(next(it,None) is None, "Trailing input")
        print(row,n,h,0 if not q else (1<<p),z,mark,*pred,*rank,
              *(x for r in inv for x in r),*(x for r in tail for x in r))
    require(not limits, "Unused tail caps")
    require(sizes==Counter({6:56,7:378,8:835,9:1322,10:282}), "Prefix counts")
    require(counts==Counter(rank=9346,inversion=8028,reverse=1217,mark=196,tail=932),"Term counts")
    print(f"{sum(sizes.values())} rows and {sum(counts.values())} coefficients.",file=sys.stderr)

if __name__=="__main__":
    produce()
