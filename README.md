# Fifteen finite lower bounds for six-term progression-free sets

Javi Lopez · 28 December 2026 · [Erdős problem 142](https://erdosproblemaday.com/problem/142)

[Progression-free supports modulo prime squares](primesquares/README.md) studies length $p+1$ for nonzero steps, allowing repeated terms. The maximum is $(p-1)^2$ for every prime $5\le p<10^{11}$ by a Bernoulli criterion combined with the published prime search of Booker, Hathi, Mossinghoff and Trudgian. For universal constructions with at least fourteen independently variable columns modulo 25 and any fixed supplement, every resulting set has size at most 227 on 419 sites and 228 on 420 sites. The proof and finite checks are separate from the Lean certificate.

**New bound, 28 December 2026.** A [97-element set](witness152.txt) gives $r_6(152)\ge97$. The [SpareTokens frontier](https://sparetokens.ai/data/frontier.csv) listed 96 for this row when checked on 28 December. This is a comparison with that table. The construction uses four independently selected 23-element patterns on at most 31 sites in residue classes 2, 3, 4 and 0 modulo 5. Add 1, 51, 131, 136, 141, 146 and 151. Of these 99 integers, 142 and 147 together meet all 25 six-term progressions. Delete both. The certificate checks all 2,235 possible progressions and all 4,656 pairs of selected endpoints. The Lean theorem is `SixAP.N152.bound`.

**Earlier on 28 December 2026.** A [234-element set](witness420.txt) gives $r_6(420)\ge234$, up from our earlier 233. The [Lean proof](SixAP.lean) gives `SixAP.N420.bound` at 420 and `SixAP.N420.after` for all larger endpoints. [Verify the witness](#direct-verification). This is a finite lower bound for [Erdős #142](https://erdosproblemaday.com/problem/142). The asymptotic question remains open.

**Earlier on 28 December 2026.** A [233-element set](witness419.txt) in $[1,419]$ contains no six-term arithmetic progression with positive difference. Thus $r_6(420)\ge233$ as well. The [SpareTokens frontier](https://sparetokens.ai/data/frontier.csv) listed 232 as its best known value at 420 (row for problem 142 and $k=6$, 21 November 2026, checked on 27 December UTC). That entry was a CPU baseline. The present certificate increases this lower bound by one using one fewer site. These are two consequences of one construction. We make no claim of an exact maximum or of worldwide priority.

The [separate appendix](columns25/README.md) computes the optimum for universal templates with exactly sixteen independent columns modulo 25 for every $N\ge102$, in terms of the two shorter interval maxima. It gives 224 at 419 and 225 at 420 for that restricted family. The proof uses a finite enumeration in Python and C++ and is separate from Lean.

Let $r_6(N)$ be the largest size of a subset of $\{1,\ldots,N\}$ that contains no nonconstant six-term arithmetic progression. The following fifteen files are explicit certificates. Each row is a lower bound. Optimality and the asymptotic questions in [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/46eee3e1f196a93e6e39056e7ca5157b0280baca/FormalConjectures/ErdosProblems/142.lean) remain open in this work.

| Endpoint $N$ | Size attained | Earlier size in [jh0zs1](https://erdosproblemaday.com/submission/jh0zs1) | Progressions checked | Lean theorem |
|---:|---:|---:|---:|---|
| 152 | [97](witness152.txt) | — | 2,235 | `SixAP.N152.bound` |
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
| 419 | [233](witness419.txt) | — | 17,347 | `SixAP.N419.bound` |
| 420 | [234](witness420.txt) | — | 17,430 | `SixAP.N420.bound` |

The two direct comparisons each improve the cited table by one. A dash means that the table has no entry at this endpoint. Sizes at different endpoints need not be independent gains. For instance, a set of size 127 in $[1,209]$ also works at 210. We keep the original separate witness there. The table gives no assertion of novelty for intermediate endpoints that might follow by truncating other constructions.

## A benchmark modulo 5

The [EPAD review of the 419 witness](https://erdosproblemaday.com/submission/hz6evd) points out a useful comparison. Group the sites by $j=(x-1)\bmod 5$ and write $x-1=5i+j$. The five column lengths are $84,84,84,84,83$ at 419 and all 84 at 420. Leave any one column empty and choose a six-term-progression-free set of indices $i$ independently in each other column. A step divisible by 5 stays in a single column. Every other step visits all five residues, so the progression meets the empty column.

[OEIS A003005, rows 83 and 84](https://oeis.org/A003005/b003005.txt) gives $r_6(83)=r_6(84)=57$. [Cariboni's list of examples](https://oeis.org/A003005/a003005.txt) credits these values to [Shao, Deng, Liang and Xu (2012)](https://doi.org/10.1016/j.jcss.2011.09.003). Thus **228 is the maximum with a missing residue modulo 5** at either endpoint. The upper bound uses the tabulated maxima. Both files below give direct examples of size $4\cdot57=228$ after simple edits.

In particular, a six-term-progression-free set of size $228+t$ with $t>0$ must put at least $t$ points in **each** column, since the other four hold at most 228. The 419 witness attains this minimum in column 2.

| Witness | Column sizes in order $0,1,2,3,4$ | Gain over 228 |
| --- | --- | ---: |
| [233 at 419](witness419.txt) | 57, 57, 5, 57, 57 | 5 |
| [234 at 420](witness420.txt) | 7, 57, 57, 56, 57 | 6 |

To recover the 228-point examples, remove column 2 at 419. At 420 remove column 0 and restore site 414 in column 3. The second construction thus gains seven points at the cost of one. At 420 the two witnesses improve the cited [SpareTokens](https://sparetokens.ai/data/frontier.csv) value of 232 by one and two, respectively.

The [modulo 25 templates](columns25/README.md) require independent choices in the finer residue classes. A progression of step 5 stays inside one column modulo 5 but visits all five of its subcolumns modulo 25. Avoiding such progressions already couples the subcolumns here.

## Construction at 420

In zero-based coordinates, split the interval into the five columns $5i+j$, with $0\le i<84$ and $0\le j<5$. Start with indices $0,76,79,80,81,82,83$ in column 0. Choose four sets of 57 indices for columns 1 through 4. In addition to choosing these sets jointly, allow one deletion in any of the four columns. The search uses a separate variable for this deletion. A progression with step coprime to five must either be missed already or contain the deletion. The selected columns came from a pool of 2,918 sets of 57 on 84 sites obtained by randomized local search with penalties for surviving progressions. The pool is not claimed to be complete.

The following short certificate describes the last step without requiring the search. Use the one-based coordinates of the file. Put 414 back into the set. The resulting 235 points contain exactly three six-term progressions.

| First term | Step | Progression |
| ---: | ---: | --- |
| 409 | 1 | 409, 410, 411, 412, 413, 414 |
| 410 | 2 | 410, 412, 414, 416, 418, 420 |
| 398 | 4 | 398, 402, 406, 410, 414, 418 |

Deleting 414 removes all three. This removes index 82 from column 3 and leaves column sizes $7+57+57+56+57=234$. The check below reconstructs the three rows and tests the final set directly. By the [prime-square appendix](primesquares/README.md), no output of the universal templates considered there with at least fourteen free columns modulo 25 can exceed 228 at this endpoint.

The [witness at 420](witness420.txt) and its Lean encoding are available under [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/). The search at 420 used its own randomized pool. The earlier discovery of a useful column structure at 419 used OEIS examples, credited below.

## Search for the witness at 152

The search used the same [OEIS example file](https://oeis.org/A003005/a003005.txt) as below. The file credits [S. S. Wagstaff, 1972](https://doi.org/10.1090/S0025-5718-1972-0325500-5) for lengths 7 through 52, and Shao, Deng, Liang and Xu for 53 through 141. Starting patterns for this search used lengths 29, 30, 31, 32, 33, 35, 36, 37, 40, 41 and 68. Shifts, truncations and reflections gave 32 starting masks of size 23. After exchanges we had 889 masks on 31 sites. As a cross-check, scanning all 7,888,725 choices of eight omitted positions gave the same 889 masks.

For a reproducible description of the final choice, add 142 and 147 back to the witness. For each of the four nonzero residues of $x-1$ modulo 5, read off the 23 indices $\lfloor(x-1)/5\rfloor$. The remaining residue contributes seven entries. Allowing two deletions during the search made it possible to use those four large patterns. The [witness at 152](witness152.txt) and its Lean encoding are available under [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/).

## Search for the witness at 419

The search used [entry A003005 of The Online Encyclopedia of Integer Sequences](https://oeis.org/A003005), OEIS Foundation Inc., and specifically [Fausto A. C. Cariboni's list of example sets](https://oeis.org/A003005/a003005.txt) dated 20 May 2018. The file credits the values for lengths 53 through 141 to [Z. Shao, F. Deng, M. Liang and X. Xu (2012)](https://doi.org/10.1016/j.jcss.2011.09.003). The [OEIS terms](https://oeis.org/wiki/The_OEIS_End-User_License_Agreement) specify [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/).

Shifts, truncations and reflections of the examples for lengths 83, 84, 85, 86, 87, 89 and 114 gave 20 distinct starting sets of size 57 on 84 sites. Exchanging one, two and then three points at a time, keeping only sets free of six-term progressions, increased the catalogue to 2,764 sets. None of the four selected columns is one of the 20 starting sets.

Using coordinates 0 through 418, the construction chooses one such set of indices for each residue 0, 1, 3 and 4 modulo 5. An index $i$ in residue $j$ selects $5i+j$. In residue 2 it uses precisely the indices 0, 2, 5, 82 and 83. The four choices were made jointly so that every six-term progression misses a point. Adding one to every position gives the 233-element witness on 1 through 419. Verification uses only the final witness.

For a step divisible by 5 all six positions fall in the same column, which is progression-free. For any other step a progression visits every residue, repeating its initial residue at the end. For each such progression whose residue-2 points all survive, require at least one of the four other columns to omit an assigned point. Restrict a column's domain whenever it is the only one that can meet a requirement, and branch when several can. The last column also excludes index 83 to stay in the interval. This gives $57+57+5+57+57=233$ points. The verification below checks the result directly, independently of the search.

The new witness data in [witness419.txt](witness419.txt), including the same data encoded as a Lean numeral, are made available under [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/). The original seed catalogue is not redistributed.

## Direct verification

Read a progression in increasing order. Its first term $a$ and common difference $d$ satisfy $1\le d\le\lfloor(N-1)/5\rfloor$ and $1\le a\le N-5d$. These conditions also suffice to place all six terms in the interval. This is the entire check for one row, illustrated at 420.

```python
from pathlib import Path
N, m = 420, 234
S = set(map(int, Path(f"witness{N}.txt").read_text().split()))
assert len(S) == m and S <= set(range(1, N+1))
for d in range(1, (N-1)//5 + 1):
    for a in range(1, N-5*d + 1):
        assert any(a+i*d not in S for i in range(6))
```

Run `python3 -IBu check.py` from the repository root. This checks all 79,601 progressions and independently tries every pair of selected endpoints. It reconstructs the Lean bit masks from the fifteen files and rejects changes to size, mask and progression-freeness.

## Lean certificate

[SixAP.lean](SixAP.lean) proves each bound with the exact [maximum function](FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean#L219-L220) used by Formal Conjectures. Bit $i$ denotes the integer $i$. For a fixed $d$ the bitwise intersection of the mask with its right shifts by $d,2d,3d,4d,5d$ marks precisely the possible starts. Lean reduces each finite list of intersections to zero in the kernel. From an alleged progression it recovers a positive difference and a start bit, a contradiction. It then supplies the checked set to the supremum defining the maximum.

The [workflow](.github/workflows/verify.yml) runs the direct checks and recompiles the upstream definitions and certificates from source. To reproduce the Lean run, take a Mathlib checkout at [fc4f59e5](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) with its cache and Lean 4.36.0 available. From that checkout run

```sh
lake env python3 -IBu /path/to/erdos-142-six-term-bounds/replay.py
```

The script audits the axioms of the fifteen bounds and three corollaries for the last two witnesses, requires type errors on changes to the size, interval endpoint and length in each of the fifteen bounds, and runs `leanchecker --fresh` on the interface. A type mismatch tests the interface, without drawing a conclusion about the truth of a stronger bound.

## Context and credit

[Iban Ameztoy](https://erdosproblemaday.com/submission/jh0zs1) supplied the comparison table, including 111 at 180. [David Balsa](https://erdosproblemaday.com/submission/4dudx3) had previously given 110 at 180. See also the earlier examples of Reid Ryo Kawane in the [submission list](https://erdosproblemaday.com/problem/142), [OEIS A003005](https://oeis.org/A003005) and [the compilation credited to Cariboni](https://oeis.org/A003005/a003005.txt). We make no general priority claim.

Javi Lopez directed the project. OpenAI Codex (Astra and parallel agents, GPT-6) developed and ran the search, wrote the proofs, verification code and text, and carried out the internal checks. No independent human review is claimed. The original search at endpoints 166 through 210 used local swaps at a fixed cardinality, penalizing surviving progressions and discouraging immediate reversal. The certificates can be checked without the search.

The [upstream Basic.lean](https://github.com/google-deepmind/formal-conjectures/blob/46eee3e1f196a93e6e39056e7ca5157b0280baca/FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean) is reproduced unchanged from the Formal Conjectures Authors under the [Apache 2.0 license](LICENSE).
