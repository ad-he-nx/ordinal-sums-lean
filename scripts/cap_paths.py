#!/usr/bin/env python3
"""Propose checkable cap derivations for all nonzero rank-tail terms."""
import argparse
from pathlib import Path
import tails

OUT = tails.ROOT / "ApplyData.lean"


def paths(d):
    # A pointer to j is encoded as 3*j plus a rule number.
    n = len(d)
    caps = [1334, 2334, 3334] + [1000*j + 1688 for j in range(4, n+1)]
    costs = {0: 0, 1: 1334, 3: 2667, 5: 3334, 7: 4000}
    steps = [[] for _ in d]

    def offer(i, j, rule, value):
        if value < caps[i]:
            steps[i] = [3*j + rule] + steps[j]
            caps[i] = value

    for j in reversed(range(1, n)):
        offer(j-1, j, 0, caps[j] - 666)
        for i in range(j):
            if d[j] >> i & 1:
                offer(i, j, 1, caps[j] - 1000)
                if d[i] in costs:
                    offer(i, j, 2, (caps[j] + costs[d[i]] + 1)//2)
    return list(zip(caps, steps))


def array(xs):
    return "[" + ",".join(map(str, xs)) + "]"


def generate(source):
    table = source.read_text().splitlines()
    certs = []
    for row, label, col, weight, h, s, w, p in tails.extract(source):
        n, q, horizon, *data = map(int, table[row-1].split())
        d = data[:n]
        cap, chain = paths(d)[label-1]
        if cap != h + 1000*d[label-1].bit_count():
            raise SystemExit(f"Wrong cap at row {row}")
        certs.append(f"⟨{array(d)},{horizon},{array(chain)}⟩")
    if len(certs) != 932:
        raise SystemExit("Incorrect number of certificates")
    return """module

public import ApplyTailProof

@[expose] public section

/-! Generated from scores.txt by scripts/cap_paths.py. Each test is
paired with its actual prefix, horizon and a derivation of the bound.
The rank caps and shifts are checked separately from rank log-concavity. -/
namespace Aigner.Runs
open Tails
open scoped Classical

def witnesses : List Witness := [
  """ + ",\n  ".join(certs) + """]

set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

theorem lengths : witnesses.length = tests.length := by decide +kernel

theorem passed : (tests.zip witnesses).all (fun p => p.2.check p.1) = true := by
  decide +kernel

theorem actual_tails {P : Type} [Fintype P] [PartialOrder P] {x y z : P}
    {idx : P → ℕ} (lc : RankLC P) (a : Early x y z idx) (o : Opening x y z)
    {t : Test} {w : Witness} (member : (t,w) ∈ tests.zip witnesses)
    (hd : Realizes idx w.d) {u : P} (label : idx u = t.label) :
    (((extensions P).filter (fun f => rank u f > w.horizon + 1 + t.column)).card:ℚ) /
      (extensions P).card ≤ (t.p:ℚ)/1000000 :=
  w.sound lc a o (List.of_mem_zip member).1 (List.all_eq_true.mp passed (t,w) member) hd label

end Aigner.Runs
"""


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("scores", type=Path)
    ap.add_argument("--check", action="store_true")
    args = ap.parse_args()
    text = generate(args.scores)
    if args.check:
        if OUT.read_text() != text:
            raise SystemExit("Generated file mismatch")
    else:
        OUT.write_text(text)
