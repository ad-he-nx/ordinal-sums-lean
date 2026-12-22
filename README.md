# Ordinal sums and the equality case of the 1/3–2/3 conjecture

Adam Henriksson · [v3](https://zenodo.org/records/25510771) · 22 December 2026

[Paper](Ordinal-Sums.pdf) · [LaTeX source](Ordinal-Sums.tex) · [Statements](Challenge.lean) · [Proofs](Solution.lean) · [Attribution and licences](NOTICE.md)

In a uniform random linear extension of a finite poset, the balance of a pair is the probability of its less likely order. The balance constant is the maximum over distinct pairs, taken to be zero for fewer than two points. Write *F* for a two-point chain together with an isolated point. The three extensions of *F* explain both the value one third and the three starts counted in the proof.

The insertion argument counts how the three points of *F* can be restored to an extension of the remaining order. It gives a direct proof of the equality case under the antichain hypothesis of Theorem 2, which holds in width at most two. This approach is independent of Aguilera’s gap theorem and uses none of its Lean code. Sections 7–8 determine which comparisons suffice and show that Ye’s sharp width-two bound holds for consecutive entries in mean-rank order.

## Formal results in v3

[Comparator](comparator.json) checks 20 theorems. The first 13 concern the insertion argument, the rank estimates and Theorem 2. Four treat consecutive comparisons in width at most two, including the sharp bound of Theorem 4. The last three give the criterion and sharp count of required comparisons in Theorem 3 for arbitrary width.

**The unrestricted classification in Theorem 1 has a separate [conditional reduction](FullReduction.lean) in Lean.** None of the 20 selected proofs uses the [three premises of that reduction](#the-unrestricted-reduction-and-the-integer-checks). Section 13 of the paper gives the full scope of the formal proofs.

## Reproducing the proofs

Run the commands from the directory containing this file. Use a 64-bit Linux system with Git, elan, Bash, Python 3.10 or later, GNU g++ with C++17, OpenMP, signed 128-bit integers and the undefined-behaviour sanitizer, and the standard `cmp` utility. Keep Python assertions enabled. Use a directory in which temporary executables can run.

The [toolchain](lean-toolchain) selects Lean 4.36.0. The [manifest](lake-manifest.json) pins Mathlib and its dependencies. The first command requires network access to obtain the dependencies and compiled cache.

```sh
lake exe cache get
JOBS=3 bash verify.sh
```

The script compiles the local modules in a fresh temporary directory, checks the axioms of every selected result, displays the premises of the separate reduction, exports the integer rows and runs the arithmetic checks. Use `JOBS=1` to reduce concurrent work. The build products of this script are temporary.

For the usual Lake build and a separate comparison, use a Linux system with Bubblewrap and the Lean Comparator tools available. The [Palomar workflow](.github/workflows/preflight.yml) runs the paper checks and the full registry preflight for the selected commit when the authorship declaration is confirmed.

```sh
lake build Challenge Solution FullReduction
lake comparator --paranoid
```

[Challenge.lean](Challenge.lean) imports only Mathlib. Its 20 deliberate `by sorry` placeholders specify the statements that Comparator must match. [Solution.lean](Solution.lean) defines the same objects and proves the corresponding statements without importing the challenge. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The two modules are checked separately.

To reproduce the arithmetic on its own, without Lean or a network connection, run

```sh
JOBS=3 bash verify.sh --paper
```

This last command omits the comparison with the Lean export. Neither arithmetic run fetches or checks the external calculation cited in Appendix A.

## The insertion argument

All names in this section have prefix `Insertion.`. The probabilities are rational. Ranks in `meanRank` start at one. A final ordinal summand is a set whose points are all above every point outside it. The set may be the whole poset.

- **`classification`, `width_conclusion`, `width_two`.** Suppose that in each final summand every member of a three-point antichain has at least two distinct strict predecessors in that summand. For a finite nonchain the weak bound of one third, equality and decomposition as an ordinal sum of singletons and copies of *F* are equivalent. At equality the width is two. The hypothesis holds automatically in width at most two, giving Aigner's theorem.
- **`incomparable_third`.** In such an ordinal sum each incomparable pair has balance one third. This direction needs no antichain hypothesis. Chains have no such pairs.
- **`majority_order`, `opening_labels`, `one_child`.** Under the weak bound, all pairwise majorities agree with one linear extension. An opening as defined below occupies positions one through three in that order. If the first two labels are the only minima and at most one point has the first as its sole predecessor, there is exactly one such point and it gives the opening.
- **`upper_rank`.** If each point of an upper set has at least *k* strict predecessors in the original order, restriction to the upper set lowers each mean rank by at least *k*. Both expectations are taken under the uniform laws of the respective posets.

For the local theorems, an **opening** consists of distinct points *x, y, z*. The points *x, y* are minimal, *x < z*, every point outside the triple has a strict predecessor different from *x*, and the probabilities of *y* before *x* and of *z* before *y* are each at most one third. Delete the triple. In a uniform extension of the remainder let *U* and *V* count the entries before the first successor of *z* and *y*, respectively. If there is no such successor, count the whole list.

- **`insertion_count`.** There are exactly $3+2U+V$ insertions for each fixed remaining extension. The two run totals agree. Thus the original extension count is three times the sum of the remaining extension count and the total of *U*.
- **`rank_bounds`, `rank_drop`.** The common run mean *t* is at most one. The mean rank of *x* is 4/3. Those of *y* and *z* are at most $2+t/3$ and $8/3+2t/3$. Each remaining point loses at least two in mean rank.
- **`zero_split`, `three_minima`.** At zero mean the triple is an initial summand. Under the weak balance bound a positive mean forces three distinct minima in the remainder. Two miss the same member of the pair *y, z* and the third misses the other. The first two and the point they miss contradict the hypothesis of Theorem 2. [Independent/Narrow.lean](Independent/Narrow.lean) iterates this argument after removing each first summand.

## Which pairs suffice?

All names here have prefix `Consecutive.`. Ranks of list entries start at zero. This shift leaves every difference unchanged. The exceptional orders are the same ordinal sums as above, here described by consecutive cuts. A cut is an initial ordinal summand. Between consecutive cuts there is either one point or a copy of *F*.

- **`sharp`.** In width at most two outside the exceptional class, both orders of some consecutive pair have probability strictly greater than *d* for every eligible poset and list if and only if

  $$d\leq \frac{10999528681-3105\sqrt{433}}{31531330288}.$$

  This holds both for sorting by increasing mean rank with arbitrary tie breaking (`true`) and for any listing in which every downward step in mean rank is strictly less than 1/100 (`false`). The proof combines [Ye's sharp all-pairs theorem](https://doi.org/10.5281/zenodo.25435625) and examples with the transfer argument in [Neighbor/Sharp.lean](Neighbor/Sharp.lean).
- **`third`, `transfer`, `maximizers`.** For either kind of list in width at most two, every nonchain admits consecutive entries with balance at least one third. For 0 ≤ *d* ≤ 7/20, a balance greater than *d* exists if and only if a consecutive one does. If the best consecutive balance of a nonchain is at most 7/20, every maximizing pair is consecutive. The larger finite-size threshold for exact sorting in Section 8 uses a separate geometric proof in the paper.
- **`minimal`.** In arbitrary width fix a linear extension, a threshold 0 < *q* < 1/2 and a set of comparisons in advance. Allow all distributions giving positive weight to every extension and strict majority to every pair in the given order. Their exact comparison probabilities decide whether all balances are at most *q* precisely when the set contains each incomparable pair whose intervening points are incomparable with both ends. The proof constructs two laws indistinguishable on all other comparisons.
- **`size_bound`, `attains`.** For an order of size *n* and width at most *k* + 1, with labels from 0 to *n* − 1, the largest number of required comparisons is the sum of min(*i*, *k*) over 0 ≤ *i* < *n*. This includes the empty order and width bounds exceeding *n*. The example makes *i* strictly below *j* exactly when *i* + *k* < *j*.

[Neighbor/Envelope.lean](Neighbor/Envelope.lean) proves the first scalar minimization of Theorem 5 assuming the two probabilistic inequalities. The derivation of those inequalities, the second branch and the limiting examples are in the paper. These are outside the 20 statements.

## The unrestricted reduction and the integer checks

[FullReduction.lean](FullReduction.lean) proves `Aigner.Runs.classification_from_integer_tests`. Its three premises are displayed by [Verify.lean](Verify.lean).

1. `Aigner.Runs.PrefixInput` supplies the displacement, separation, adjacent gap and delayed-point estimates of Section 2 for orders at the weak bound with at least ten points, a greatest point and no least point. When there are minima *x, y* with the probability of *x* preceding *y* at least two thirds and *y* in a three-point antichain, the first two majority labels must be the only minima and at most one point may have the first as its sole predecessor. See [Independent/Start.lean](Independent/Start.lean) and Appendix A.
2. `Aigner.Tails.RankLC` for every finite poset is [Stanley's log-concavity of rank counts](https://math.mit.edu/~rstan/pubs/pubfiles/48.pdf).
3. `Aigner.Runs.Scores.IntegerTests` asserts that each score passes its finite traversal. This premise is tested separately by integer arithmetic. The program output is not a Lean proof of the premise.

The [multipliers](data/scores.txt) from 16 December have SHA-256 digest `71021ecc76fca4d10b2bf15e70b7cec405fa326b1d3c1534784cba46387b0cc1`. The 2,873 rows contain 19,719 nonzero multipliers. There are 56, 378, 835, 1,322 and 282 scored prefixes of lengths six through ten. Another 144 close by the eight-label estimate.

[The Python checks](scripts/verify.py) reconstruct the prefixes, the 1,775 transitions in six intervals, the ten endpoint comparisons and the integer scores. The full run compares two Python expansions and the [Lean export](ExportRows.lean) byte for byte. [The C++ checker](checks/score_rows.cpp) evaluates the stopping test of Section 6.5. Its expected result is

```text
All 2873 rows passed. Nonempty histories 140999344, maximum depth 30.
```

[The separation checks](scripts/separation.py) evaluate the rational bounds and transition intervals in Sections 9–12 and compare sample extension counts with the formulas in Section 11.

For the **several-child case**, Appendix A uses the [early-prefix argument](https://hexagonmath.org/2612.02085v2) and the separate main calculation in [Heilman's repository at revision 1293408](https://github.com/sheilman77/one_third_two_thirds/tree/1293408be93a48a2bbf2244220941763e57795d4). The cited 18,453 rows are external. Neither they nor the one-child arithmetic are inputs to the 20 compared statements.

## The paper and sources

Run pdfLaTeX on `Ordinal-Sums.tex` twice, or until references stabilize. The bibliography is included. The source uses Latin Modern, the AMS packages, mathtools, geometry, booktabs, array, microtype, titlesec and hyperref.

[NOTICE.md](NOTICE.md) identifies the material released under CC BY 4.0, the MIT-licensed files from Zi Ye and the Apache-2.0 PaperLib module. [formalization.yaml](formalization.yaml) records the mathematical sources and scope, AI assistance and review status. The results have not been independently reviewed.

## Versions

[v1](https://zenodo.org/records/25293208) · 16 Dec 2026  |  [v2](https://zenodo.org/records/25505788) · 21 Dec 2026  |  [v3](https://zenodo.org/records/25510771) · 22 Dec 2026
