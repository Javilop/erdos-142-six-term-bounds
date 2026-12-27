# A limit on independent columns modulo 25

The 233-element construction on 419 sites coordinates its choices across residue classes. How far can one get by allowing **arbitrary independent choices** in as many columns modulo 25 as possible? The exact answer is **224 on 419 sites and 225 on 420**. These are upper bounds only for the family defined below. The calculation is independent of the Lean proof of the witness.

## Model and theorem

Write $r_6(N)$ for the largest size of a subset of $[0,N)$ avoiding six-term arithmetic progressions of positive step. A column consists of all sites in one residue class modulo 25. Choose a set $J$ of columns, with union $P$, and fixed extra sites $T$ outside $P$. Call the pair universal if **every** independent choice of a progression-free subset in each column of $J$, together with $T$, is progression-free.

For $N\ge102$, the maximum number of columns in a universal pair is 16. Let $U(N)$ be the largest attainable size among universal pairs with exactly 16 columns. Write $N=25s+r$, $0\le r<25$, $h=s\bmod5$ and $\delta=r_6(s+1)-r_6(s)\in\{0,1\}$. Then

$$U(N)=16r_6(s)+b_\delta(r,h).$$

Read the [table](profile.csv) at row $r$ and column b0_h or b1_h according to $\delta$. For instance, $U(25s)=16r_6(s)+5$ for $s\ge5$ and $U(125m+6)=16r_6(5m)+10$ for $m\ge1$.

## Proof by finite enumeration

**Criterion.** Universality excludes every progression in $P\cup T$ whose step is not divisible by 25, and every progression in $T$ whose step is divisible by 25. Indeed, a step of the first kind has order 5 or 25 modulo 25. Each column contains at most two terms, which can always be chosen together. A step of the second kind stays in one column. This proves necessity and sufficiency.

**Supports.** Exclude every residue pattern $a+jd\bmod25$ for $0\le j<6$ and $d\not\equiv0\bmod25$, including patterns with only five distinct residues. By reversal each occurs with $1\le d\le12$ and $0\le a\le24$, so its last site is at most 84. Both programs find no support of size 17 and exactly $5^5$ of size 16. Each omits one class modulo 5 and, in each remaining class, one of its five columns modulo 25.

**Single extra sites.** For each omitted residue $u$, list the pairs $(id,(5-i)d)$ for $0\le i<6$, $1\le d\le24$ such that $u+(j-i)d\bmod25$ belongs to $J$ for every $j\ne i$ in the progression. A site $x$ of residue $u$ is forbidden by itself exactly when a pair fits coordinatewise into $(x,N-1-x)$. A larger representative of a step only needs more room.

Let $(l,t)$ be the lexicographic minimum and $(q,p)$ the minimum after swapping coordinates. The Python check finds nonempty lists, $l,q\le11$ and $t+p\le68$ in all $3125\cdot9$ cases. If $x\ge l$ and $N-1-x\ge q$, either $N-1-x\ge t$ or $x\ge p$, so a pair fits. Otherwise none fits. All surviving extras lie in the first or last eleven sites.

**Interactions.** Two extras in the same strip force step at most 10, placing the progression within 61 sites of that end. Extras in opposite strips are at least $N-21>4(N-1)/5$ apart, so they must be the endpoints. The four interior sites must belong to $P$. For fixed distances from the ends, divisibility of the span by 5 and the interior residues depend only on $N\bmod125$. No six extras can form a progression with step divisible by 25. Thus one representative per length modulo 125 suffices.

**Maximum.** Exactly $|J\cap[0,r)|$ chosen columns have length $s+1$. The rest have length $s$. By universality their individual maxima can be attained together. The programs maximize $|T|+\delta|J\cap[0,r)|$ over the supports and feasible subsets of extra sites, skipping branches that cannot improve either maximum.

For the two stated lengths, $r_6(16)=13$ and $r_6(17)=14$. Omitting $1,6,11$ from $[0,17)$ proves both lower bounds by restriction. On 16 sites, two deletions hitting every consecutive run of six must be $(4,10)$, $(5,10)$ or $(5,11)$. The first and last miss a progression of step 2, the middle one misses $0,3,6,9,12,15$. Adding a site increases the maximum by at most one. Rows 19 and 20 of the table give bonuses 16 and 17 at $h=1$, $\delta=1$.

## Reproduction

[Python 3.10+](profile.py) uses the boundary argument for lengths 125 through 249. [C++20](direct.cpp) independently scans all 25-bit masks and checks full intervals of lengths 102 through 226 without the boundary reduction. Both use only standard libraries and generate the entire table without reading any data files.

~~~sh
python3 -I profile.py > python.csv
c++ -std=c++20 -O3 direct.cpp -o direct
./direct > direct.csv
cmp profile.csv python.csv
cmp profile.csv direct.csv
~~~
