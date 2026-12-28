"""Run in the pinned Mathlib environment with Lean and leanchecker on PATH."""
import os
from pathlib import Path
import re
import subprocess as sp
import tempfile

ROOT = Path(__file__).resolve().parent
MODULE = "FormalConjecturesForMathlib/Combinatorics/AP/Basic"


def run(*cmd, expect=0):
    p = sp.run(cmd, text=True, stdout=sp.PIPE, stderr=sp.STDOUT)
    if p.returncode != expect:
        raise RuntimeError(f"{cmd[0]} returned {p.returncode}\n{p.stdout[-2500:]}")
    return p.stdout


def main():
    lean = run("lean", "--version")
    if "version 4.36.0," not in lean:
        raise ValueError(lean)
    print(lean.strip())
    path = os.pathsep.join(str(Path(d).resolve()) for d in os.environ["LEAN_PATH"].split(os.pathsep)
                           if d and Path(d).is_dir() and Path(d).name == "lean")
    if not path:
        raise ValueError("use lake env in Mathlib")
    flags = ["lean", "-j1", "-s65536", "-E", "hasSorry", "-DwarningAsError=true", "-Dformat.width=100000"]
    origin = Path.cwd()
    with tempfile.TemporaryDirectory() as work:
        os.chdir(work)
        try:
            os.environ["LEAN_PATH"] = work + os.pathsep + path
            for mod in (MODULE, "SixAP"):
                target = Path(mod + ".lean")
                target.parent.mkdir(exist_ok=True, parents=True)
                contents = (ROOT / target).read_text()
                if re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide|run_cmd|extern|IO)\b", contents):
                    raise ValueError(f"unapproved token in {mod}")
                target.write_text(contents)
                report = run(*flags, "-o", mod+".olean", str(target))
                print("PASS compiled", mod)
            bounds = {152: 97, 166: 104, 171: 106, 176: 109, 178: 110, 185: 114, 188: 115, 195: 119, 199: 121, 201: 122, 206: 126, 209: 127, 210: 127, 419: 233, 420: 234}
            if report.count("depends on axioms:") != len(bounds)+3:
                raise RuntimeError(report[-2000:])
            print(report.strip())
            desired = []
            for n,m in bounds.items():
                target = f"SixAP.N{n}.bound"
                found = re.findall("'"+re.escape(target)+r"' depends on axioms: \[(.*?)\]", report)
                if len(found) != 1 or sorted(found[0].split(", ")) != ["Classical.choice", "Quot.sound", "propext"]:
                    raise RuntimeError(report[-2000:])
                desired.append(f"example : {m} ≤ Set.IsAPOfLengthFree.maxCard 6 {n} := {target}")
            for target in ("SixAP.N419.after", "SixAP.N419.at420", "SixAP.N420.after"):
                found = re.findall("'"+re.escape(target)+r"' depends on axioms: \[(.*?)\]", report)
                if len(found) != 1 or sorted(found[0].split(", ")) != ["Classical.choice", "Quot.sound", "propext"]:
                    raise RuntimeError(report[-2000:])
            desired.extend(["example (n : ℕ) (h : 419 ≤ n) : 233 ≤ Set.IsAPOfLengthFree.maxCard 6 n := SixAP.N419.after n h",
                            "example : 233 ≤ Set.IsAPOfLengthFree.maxCard 6 420 := SixAP.N419.at420",
                            "example (n : ℕ) (h : 420 ≤ n) : 234 ≤ Set.IsAPOfLengthFree.maxCard 6 n := SixAP.N420.after n h"])
            Path("Interface.lean").write_text("import SixAP\n" + "\n".join(desired) + "\n")
            run(*flags, "-o", "Interface.olean", "Interface.lean")
            for mode in range(3):
                bad = []
                for n,m in bounds.items():
                    value = m + (mode == 0)
                    endpoint = n - (mode == 1)
                    length = 6 - (mode == 2)
                    bad.append(f"example : {value} ≤ Set.IsAPOfLengthFree.maxCard {length} {endpoint} := SixAP.N{n}.bound")
                Path("Mutation.lean").write_text("import SixAP\n" + "\n".join(bad) + "\n")
                altered = run(*flags, "-DmaxRecDepth=4096", "Mutation.lean", expect=1)
                if altered.count("error:") != len(bounds) or altered.count("error: Type mismatch") != len(bounds):
                    raise RuntimeError(altered[-1400:])
            print("PASS exact maximum function,", 3*len(bounds), "type mismatch controls")
            run("leanchecker", "--fresh", "-v", "Interface")
            print("PASS independent replay of Interface")
        finally:
            os.chdir(origin)


if __name__ == "__main__":
    main()
