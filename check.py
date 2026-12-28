"""Independent finite checks for the witnesses. No external dependencies."""
from itertools import combinations
from pathlib import Path
import hashlib
import re

BASE = Path(__file__).resolve().parent
CASES = [(152, 97, 2235), (166, 104, 2673), (171, 106, 2839), (176, 109, 3010), (178, 110, 3080), (185, 114, 3330), (188, 115, 3441), (195, 119, 3705), (199, 121, 3861), (201, 122, 3940), (206, 126, 4141), (209, 127, 4264), (210, 127, 4305), (419, 233, 17347), (420, 234, 17430)]


def verify(n, m, count, items, mask):
    points = set(items)
    if sorted(points) != items or len(points) != m or not all(1 <= i <= n for i in points):
        raise ValueError("size, order or domain")
    if sum(1 << i for i in points) != mask:
        raise ValueError("mask")
    steps = 0
    for d in range(1, (n - 1) // 5 + 1):
        for a in range(1, n - 5*d + 1):
            steps += 1
            if all(a+j*d in points for j in range(6)):
                raise ValueError("progression")
    if steps != count:
        raise ValueError("number of progressions")
    endpoints = 0
    for a,b in combinations(items, 2):
        endpoints += 1
        if (b-a) % 5 == 0 and all(((5-i)*a+i*b)//5 in points for i in range(1,5)):
            raise ValueError("endpoints")
    return steps, endpoints


def reject(reason, *case):
    try:
        verify(*case)
    except ValueError as exc:
        if str(exc) != reason:
            raise
        return
    raise RuntimeError("negative control passed incorrectly")


def main():
    dep = BASE / "FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean"
    if hashlib.sha256(dep.read_bytes()).hexdigest() != "0b4811b451b8d630e2a999f78fc1581c0f9d4609772d78ca2f864e18ae860fde":
        raise RuntimeError("upstream file changed")
    lean = (BASE / "SixAP.lean").read_text(encoding="utf-8")
    masks = re.findall(r"namespace SixAP.N(\d+)\s+def mask : ℕ := (\d+)", lean)
    if [int(n) for n,_ in masks] != [n for n,_,_ in CASES]:
        raise RuntimeError("namespace list")
    for (n,m,count),(_,bits) in zip(CASES,masks):
        items = [int(x) for x in (BASE / f"witness{n}.txt").read_text().split()]
        mask = int(bits)
        steps, endpoints = verify(n,m,count,items,mask)
        if n == 152:
            columns = [[(i-1)//5 for i in items if (i-1)%5 == r] for r in range(5)]
            if [len(c) for c in columns] != [7,21,23,23,23] or columns[0] != [0,10,26,27,28,29,30]:
                raise ValueError("residue description")
            if items[0] != 1 or items[-1] != 152 or endpoints != 4656:
                raise ValueError("endpoints")
            extended = set(items) | {142,147}
            bad = [{a+j*d for j in range(6)} for d in range(1,31) for a in range(1,153-5*d)
                   if all(a+j*d in extended for j in range(6))]
            if (len(extended) != 99 or len(bad) != 25 or any(not row & {142,147} for row in bad)
                    or not any(row & {142,147} == {142} for row in bad)
                    or not any(row & {142,147} == {147} for row in bad)):
                raise ValueError("two-deletion certificate")
        if n == 419:
            columns = [[(i-1)//5 for i in items if (i-1)%5 == r] for r in range(5)]
            if [len(c) for c in columns] != [57,57,5,57,57] or columns[2] != [0,2,5,82,83]:
                raise ValueError("residue description")
            if items[0] != 1 or items[-1] != 419 or endpoints != 27028:
                raise ValueError("endpoints")
        if n == 420:
            columns = [[(i-1)//5 for i in items if (i-1)%5 == r] for r in range(5)]
            if [len(c) for c in columns] != [7,57,57,56,57] or columns[0] != [0,76,79,80,81,82,83]:
                raise ValueError("residue description")
            if items[0] != 1 or items[-1] != 420 or endpoints != 27261:
                raise ValueError("endpoints")
            extended = set(items) | {414}
            bad = [(a,d) for d in range(1,84) for a in range(1,421-5*d)
                   if all(a+j*d in extended for j in range(6))]
            if len(extended) != 235 or bad != [(409,1), (410,2), (398,4)]:
                raise ValueError("one-deletion certificate")
        reject("size, order or domain", n,m+1,count,items,mask)
        reject("mask", n,m,count,items,mask ^ 2)
        spoiled = sorted(set(range(1,7)) | set(x for x in items if x>6))
        spoiled = spoiled[:m]
        reject("progression", n,m,count,spoiled,sum(1 << i for i in spoiled))
        print(f"PASS r6({n}) >= {m}, {steps} progressions, {endpoints} endpoint pairs, 3 negative controls")


if __name__ == "__main__":
    main()
