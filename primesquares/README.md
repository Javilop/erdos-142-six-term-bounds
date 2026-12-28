# Progression-free supports modulo prime squares

[Read the seven-page note](squares.pdf) · [LaTeX source](squares.tex) · [Earlier calculation for sixteen columns](../columns25/README.md)

## Two results

For a prime $p\ge5$, let $M_p$ be the largest size of a subset of $\mathbb Z/p^2\mathbb Z$ containing no sequence $a,a+D,\ldots,a+pD$ with $D\ne0$. Steps of order $p$ count even though they repeat the initial point. This follows the convention of [Halbeisen and Halbeisen](https://doi.org/10.4171/EM/16), who treated length $p$ in Theorem 2.5. At length $p+1$ we get

$$ (p-1)^2\le M_p\le (p-1)^2+1. $$

The lower bound is exact if $B_{p-3}$ is nonzero modulo $p$ or if $p\ge7$ and $B_{p-5}$ is nonzero modulo $p$. In particular **$M_p=(p-1)^2$ for every prime $5\le p<10^{11}$**. The proof leaves open the case in which both residues vanish.

For the interval application, choose at least fourteen residue classes modulo 25 as columns. Fix any set of extra sites outside these columns. Require that **every** independent choice of a six-term-progression-free subset inside each column gives a progression-free union with those fixed sites. Every set obtained this way has at most **227 points on 419 sites** and **228 on 420 sites**. The bounds apply to the number of selected points. The union of the full columns and the extra sites may be larger.

The [233-point example](../witness419.txt) lies outside this family. The calculation does not bound the unrestricted interval maximum. The earlier exact maxima of 224 and 225 [for sixteen columns](../columns25/README.md) remain sharper in that subcase.

## What the checks cover

- [moments.py](moments.py) uses integer modular exponentiation to sum $C_3$ and, for $p\ge7$, $C_5$ over all $1\le j<p$. For $p=5,7,11$ it compares the sums with the rational Bernoulli recurrence. It also checks the two exceptional primes by trial division and direct summation. The [expected output](moments.csv) records a dash for the index outside the range of Lemma 3.
- The range up to $10^{11}$ uses [Booker, Hathi, Mossinghoff and Trudgian, *Wolstenholme and Vandiver primes*, Ramanujan J. 58 (2022), 913–941](https://doi.org/10.1007/s11139-021-00438-3). See [equation (1.2) and the following paragraph](https://arxiv.org/pdf/2101.11157v2#page=2) and [Theorem 1.1](https://arxiv.org/pdf/2101.11157v2#page=4). The published computation supplies the exhaustive list for $B_{p-3}\equiv0\pmod p$. This repository recomputes the two exceptional cases, obtaining $C_5=9662$ and $531754$, respectively.
- [columns.cpp](columns.cpp) generates the modular supports, all fifty local bounds, and the interval progressions. It scans all 25-bit masks and retains 146,125 supports with at least fourteen columns. There is no symmetry reduction. In the [output](columns.csv), the digits in a row such as 2444 count columns in each represented class modulo 5, in sorted order. The label **all** covers supports meeting all five classes. The first estimate reaches 229. Fixing the extra sites in the absent class and checking which further sites would complete a progression gives the refined bounds in Section 4.3.

## Reproduction

Run these commands in this directory with Python 3.10 or later, a C++20 compiler and a POSIX shell. Both programs use only their standard libraries and take no input. The CSV files are used solely for comparison.

~~~sh
set -eu
out=$(mktemp -d)
python3 -IB moments.py > "$out/moments.csv"
cmp moments.csv "$out/moments.csv"
c++ -std=c++20 -O3 columns.cpp -o "$out/columns"
"$out/columns" > "$out/columns.csv"
cmp columns.csv "$out/columns.csv"
~~~

On macOS, if the compiler cannot find the C++ standard headers, replace the compilation command with the following.

~~~sh
sdk=$(xcrun --show-sdk-path)
c++ -isysroot "$sdk" -isystem "$sdk/usr/include/c++/v1" \
    -std=c++20 -O3 columns.cpp -o "$out/columns"
~~~

The proofs in Sections 1–3 are written arguments. The programs are separate from the [Lean certificate](../SixAP.lean) for the interval examples. To typeset the note with Tectonic, run `tectonic --untrusted squares.tex`.

Javi Lopez directed the project. OpenAI Codex (GPT-6) developed the arguments, code and text and carried out internal checks.
