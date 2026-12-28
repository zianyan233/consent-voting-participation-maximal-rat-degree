# Participation and maximal RAT-degree in single-winner voting

[Zenodo DOI](https://doi.org/10.5281/zenodo.25707183)

**Independent AI-assisted preprint · 2026-12-28** · [Yuanhongde Wang](https://orcid.org/0009-0002-0915-1481) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex)

A consent rule satisfies participation and attains RAT-degree n-1 with at least three candidates and two voters. It is Pareto efficient and non-dictatorial. Three candidates also allow an anonymous version. Both rules distinguish a default candidate and use strict rankings.

**Problem source:** [Eden Hartman, Erel Segal-Halevi and Biaoshuai Tao, ACM EC 2025, extended version arXiv 2502.18805v3, Open Question 7.1 on page 22](https://arxiv.org/pdf/2502.18805v3). This is follow-up work, not a publication at the source venue.

## Verification

Lean checks the chair incentive bound, veto implication, entry with an existing electorate, isolation of a ballot, conditional reversal of a gain and the threshold arithmetic. Python exhausts profiles for both rules with three candidates and two to six voters and for the chair rule with four candidates and two to four voters. It checks participation and tests deviations with one hidden ballot up to symmetry. Profile assembly, exact degree, anonymous rule and maximality for onto non-dictatorial rules rely on paper proofs.

Not peer reviewed or formalized end to end. [Lean output](lean/axioms.log) · [Finite checks](verification/verify.log).

~~~sh
shasum -a 256 -c SHA256SUMS
./lean/verify.sh
python3 -I -B verification/verify.py
(cd paper && tectonic main.tex)
~~~

Copyright © 2026 Yuanhongde Wang (zianyan233). [All rights reserved; see terms](LICENSE).
