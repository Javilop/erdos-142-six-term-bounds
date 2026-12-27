"""Generate the universal-column table using the two boundary strips. Python 3.10+."""

from functools import cache
from itertools import product


def check(ok):
    if not ok:
        raise ArithmeticError("failed combinatorial check")


def supports():
    """Branch on the residues in increasing order and prune completed edges."""
    ending = [set() for _ in range(25)]
    for a in range(25):
        for d in range(1, 25):
            edge = {(a + j*d) % 25 for j in range(6)}
            ending[max(edge)].add(sum(1 << x for x in edge))

    def visit(i, mask, left):
        if left == 0:
            yield mask
        elif i + left <= 25:
            yield from visit(i + 1, mask, left)
            added = mask | (1 << i)
            if all(added & e != e for e in ending[i]):
                yield from visit(i + 1, added, left - 1)

    found = set(visit(0, 0, 16))
    check(not any(visit(0, 0, 17)))
    expected = set()
    for omitted in range(5):
        live = [i for i in range(5) if i != omitted]
        for holes in product(range(5), repeat=4):
            expected.add(sum(1 << (i + 5*j) for i, h in zip(live, holes)
                             for j in range(5) if j != h))
    check(found == expected and len(found) == 3125)
    return sorted(found)


def margins(mask):
    """Minimum left and right room to complete an AP with five supported sites."""
    for r in range(25):
        if mask >> r & 1:
            continue
        tests = [(i*d, (5-i)*d) for d in range(1, 25) for i in range(6)
                 if all(mask >> ((r + (j-i)*d) % 25) & 1 for j in range(6) if j != i)]
        check(tests)
        left, need_right = min(tests)
        right, need_left = min((y, x) for x, y in tests)
        check(max(left, right) <= 11 and need_left + need_right <= 68)
        yield r, left, right


@cache
def edges(n):
    """An AP with two extra sites stays near a boundary or joins the two strips."""
    result = set()
    for d in range(1, 11):
        pattern = sum(1 << (j*d) for j in range(6))
        for i in range(11):
            result.add(pattern << i)
            result.add(pattern << (n - 1 - i - 5*d))
    for i, j in product(range(11), repeat=2):
        span = n - 1 - i - j
        if span % 5 == 0 and span % 125 != 0:
            result.add(sum(1 << (i + t*(span//5)) for t in range(6)))
    return sorted(result)


def optimum(columns, n):
    best = [0, 0]
    repeat = sum(1 << x for x in range(0, n, 25))
    for mask, limits in columns:
        extras = 0
        for r, left, right in limits:
            if r < left:
                extras |= 1 << r
            distance = (n - 1 - r) % 25
            if distance < right:
                extras |= 1 << (n - 1 - distance)

        gain = (mask & ((1 << (n % 25)) - 1)).bit_count()
        cutoff = min(best[0], best[1] - gain)
        if extras.bit_count() <= cutoff:
            continue
        pool = (mask * repeat) | extras
        forbidden = {e & extras for e in edges(n) if e & pool == e}
        check(all(b.bit_count() >= 2 for b in forbidden))
        subset = extras
        while True:
            size = subset.bit_count()
            if size > cutoff and all(subset & b != b for b in forbidden):
                best = [max(best[0], size), max(best[1], size + gain)]
                cutoff = size
            if not subset:
                break
            subset = (subset - 1) & extras
    return best


if __name__ == "__main__":
    columns = [(b, list(margins(b))) for b in supports()]
    print("r,b0_0,b0_1,b0_2,b0_3,b0_4,b1_0,b1_1,b1_2,b1_3,b1_4")
    for r in range(25):
        pairs = [optimum(columns, 125 + 25*h + r) for h in range(5)]
        print(r, *(a for row in zip(*pairs) for a in row), sep=",")
