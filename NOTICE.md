# Attribution and licences

Adam Henriksson, *Ordinal sums and the equality case of the 1/3–2/3 conjecture*, [v3](https://zenodo.org/records/25510771), 22 December 2026.

The manuscript, original proof code, programs and certificate data are distributed under [Creative Commons Attribution 4.0 International](LICENSE) (CC-BY-4.0). Version 3 develops the insertion argument and uses the integer multipliers of [v1](https://zenodo.org/records/25293208). It replaces the derivation of the general equality case in [v2](https://zenodo.org/records/25505788) and adds the results on consecutive comparisons and separation of means.

The following files carry their own licences.

## Width two

The 50 Lean files under `Balance/` are adapted from Zi Ye, *The sharp balance gap for width-two posets*, [source at 8f84d6b](https://github.com/yeezy888/width-two-balance/tree/8f84d6bd1d0b8eebba8ca98316ee72be08e8c36d/lean/Balance), [paper and formalization](https://doi.org/10.5281/zenodo.25435625).

Copyright (c) 2026 Zi Ye. The [MIT licence and permission notice](Balance/LICENSE) accompany the files. The adaptations use Lean's module system, expose the imported declarations and update conditional simplification lemmas in `Corners.lean`, `Crossing.lean` and `Ranks.lean`. The upstream statement module is omitted. The argument transferring the bound to consecutive entries is in `Neighbor/`.

## Linear extensions

`PreprintProofs/PaperLib/LinearExtension.lean` is an unchanged copy of [PaperLib/Order/Extension/LinearExtension.lean](https://github.com/google-deepmind/formal-papers/blob/7b664f60433b2251dcf2a08c1247a30110d89a99/PaperLib/Order/Extension/LinearExtension.lean) from Google DeepMind's *formal-papers* project. The upstream references are retained in the file. The [Apache License, Version 2.0](PreprintProofs/PaperLib/LICENSE) accompanies it.

## Other references

Lean, Mathlib and their dependencies are obtained separately using the toolchain and Lake manifest. The cited works and external calculations in the bibliography remain with their respective authors. No part of Aguilera's Lean supplement or of Heilman's external calculation is distributed here.

