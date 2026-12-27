# Twelve finite lower bounds for six-term progression-free sets

Javi Lopez · 27 December 2026 · [Erdős problem 142](https://erdosproblemaday.com/problem/142)

Let $r_6(N)$ be the largest size of a subset of $\{1,\ldots,N\}$ that contains no nonconstant six-term arithmetic progression. The following twelve files are explicit certificates. Each row is a lower bound. Optimality and the asymptotic questions in [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/46eee3e1f196a93e6e39056e7ca5157b0280baca/FormalConjectures/ErdosProblems/142.lean) remain open in this work.

| Endpoint $N$ | Size attained | Earlier size in [jh0zs1](https://erdosproblemaday.com/submission/jh0zs1) | Progressions checked | Lean theorem |
|---:|---:|---:|---:|---|
| 166 | [104](witness166.txt) | — | 2,673 | `SixAP.N166.bound` |
| 171 | [106](witness171.txt) | — | 2,839 | `SixAP.N171.bound` |
| 176 | [109](witness176.txt) | — | 3,010 | `SixAP.N176.bound` |
| 178 | [110](witness178.txt) | — | 3,080 | `SixAP.N178.bound` |
| 185 | [114](witness185.txt) | 113 | 3,330 | `SixAP.N185.bound` |
| 188 | [115](witness188.txt) | — | 3,441 | `SixAP.N188.bound` |
| 195 | [119](witness195.txt) | 118 | 3,705 | `SixAP.N195.bound` |
| 199 | [121](witness199.txt) | — | 3,861 | `SixAP.N199.bound` |
| 201 | [122](witness201.txt) | — | 3,940 | `SixAP.N201.bound` |
| 206 | [126](witness206.txt) | — | 4,141 | `SixAP.N206.bound` |
| 209 | [127](witness209.txt) | — | 4,264 | `SixAP.N209.bound` |
| 210 | [127](witness210.txt) | — | 4,305 | `SixAP.N210.bound` |

The two direct comparisons each improve the cited table by one. A dash means that the table has no entry at this endpoint. Sizes at different endpoints need not be independent gains. For instance, a set of size 127 in $[1,209]$ also works at 210. We keep the original separate witness there. The table gives no assertion of novelty for intermediate endpoints that might follow by truncating other constructions.

## Direct verification

Read a progression in increasing order. Its first term $a$ and common difference $d$ satisfy $1\le d\le\lfloor(N-1)/5\rfloor$ and $1\le a\le N-5d$. These conditions also suffice to place all six terms in the interval. This is the entire check for one row, illustrated at 185.

```python
from pathlib import Path
N, m = 185, 114
S = set(map(int, Path(f"witness{N}.txt").read_text().split()))
assert len(S) == m and S <= set(range(1, N+1))
for d in range(1, (N-1)//5 + 1):
    for a in range(1, N-5*d + 1):
        assert any(a+i*d not in S for i in range(6))
```

Run `python3 -IBu check.py` from the repository root. This checks all 42,589 progressions and independently tries every pair of selected endpoints. It reconstructs the Lean bit masks from the twelve files and rejects changes to size, mask and progression-freeness.

## Lean certificate

[SixAP.lean](SixAP.lean) proves each bound with the exact [maximum function](FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean#L219-L220) used by Formal Conjectures. Bit $i$ denotes the integer $i$. For a fixed $d$ the bitwise intersection of the mask with its right shifts by $d,2d,3d,4d,5d$ marks precisely the possible starts. Lean reduces each finite list of intersections to zero in the kernel. From an alleged progression it recovers a positive difference and a start bit, a contradiction. It then supplies the checked set to the supremum defining the maximum.

The [workflow](.github/workflows/verify.yml) runs the direct checks and recompiles the upstream definitions and certificates from source. To reproduce the Lean run, take a Mathlib checkout at [fc4f59e5](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) with its cache and Lean 4.36.0 available. From that checkout run

```sh
lake env python3 -IBu /path/to/erdos-142-six-term-bounds/replay.py
```

The script audits the axioms of all twelve theorems, requires type errors on changes to the size, interval endpoint and length in each statement, and runs `leanchecker --fresh` on the interface. A type mismatch tests the interface, without drawing a conclusion about the truth of a stronger bound.

## Context and credit

[Iban Ameztoy](https://erdosproblemaday.com/submission/jh0zs1) supplied the comparison table, including 111 at 180. [David Balsa](https://erdosproblemaday.com/submission/4dudx3) had previously given 110 at 180. See also the earlier examples of Reid Ryo Kawane in the [submission list](https://erdosproblemaday.com/problem/142), [OEIS A003005](https://oeis.org/A003005) and [the compilation credited to Cariboni](https://oeis.org/A003005/a003005.txt). We make no general priority claim.

Javi Lopez directed the project. OpenAI Codex (Astra and parallel agents, GPT-6) developed and ran the search, wrote the proofs, verification code and text, and carried out the internal checks. No independent human review is claimed. The search used local swaps at a fixed cardinality, penalizing surviving progressions and discouraging immediate reversal. The certificates can be checked without the search.

The [upstream Basic.lean](https://github.com/google-deepmind/formal-conjectures/blob/46eee3e1f196a93e6e39056e7ca5157b0280baca/FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean) is reproduced unchanged from the Formal Conjectures Authors under the [Apache 2.0 license](LICENSE).
