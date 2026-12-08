#!/usr/bin/env python3
"""Turn the lemma agent's closing tactics into whole-proof edits.

Usage: agent_edits.py <census.json> <out.json>
"""
import json, re, sys
from pathlib import Path
P = Path(__file__).parent
A = P / "agent"
# (source file, declaration line, agent test file, try number)
PICK = [
    ("ArkLib/OracleReduction/Security/Basic.lean", 740, "tS_id_soundness", 4),
    ("ArkLib/ProofSystem/Component/CheckClaim.lean", 92, "tW_CheckClaim_92", None),
    ("ArkLib/ProofSystem/Component/ReduceClaim.lean", 83, "tW_ReduceClaim_83", None),
    ("ArkLibTest/OracleReduction/Composition/Sequential/SimulatedFactorization.lean", 113,
     "tW_SimulatedFactorization_113", None),
    ("ArkLibTest/Interactive/StateRestorationWitness.lean", 238, "t1_bad_probability", None),
    ("ArkLibTest/OracleReduction/Composition/Sequential/SharedStateCounterexample.lean", 88,
     "t2_first_perfectCompleteness", None),
    ("ArkLib/Interactive/Legacy/Execution.lean", 571, "tE_prod_ofStateless", None),
]


def split_top(t):
    """Split a tactic sequence at top-level `;` and `<;>`."""
    out, depth, cur, k = [], 0, "", 0
    while k < len(t):
        c = t[k]
        if c in "([{⟨":
            depth += 1
        elif c in ")]}⟩":
            depth -= 1
        if depth == 0 and t.startswith(" <;> ", k):
            out.append(cur.strip()); cur = ""; k += 5; continue
        if depth == 0 and t.startswith("; ", k):
            out.append(cur.strip()); cur = ""; k += 2; continue
        cur += c
        k += 1
    out.append(cur.strip())
    return [x for x in out if x]


def main():
    census = {(d["file"], d["line"]): d for d in json.load(open(sys.argv[1]))}
    edits = []
    for rel, line, test, n in PICK:
        log = (A / (test + ".log")).read_text()
        closed = {int(m.group(1)) for m in re.finditer(r'"data":"AGENT (\d+) closed', log)}
        tries = {}
        for l in (A / (test + ".lean")).read_text().split("\n"):
            m = re.match(r"\s*agent_try (\d+) => \((.*)\)\s*$", l)
            if m:
                tries[int(m.group(1))] = m.group(2)
        if n is None:
            n = min(i for i in closed if "pvcgen" in tries[i])
        assert n in closed, (test, n, closed)
        steps = split_top(tries[n])
        k = next(i for i, s in enumerate(steps) if re.match(r"simp( only)? \[", s))
        m = re.match(r"(simp(?: only)?) \[(.*)\]$", steps[k])
        names = [x.strip() for x in m.group(2).split(",")]
        c = census[(rel, line)]
        src = (Path(sys.argv[1]).parents[2] / rel).read_text().split("\n") if False else open(rel).read().split("\n")
        text = "\n".join(src[line - 1:c["end"]])
        mm = re.search(r":=\s*by\b", text)
        by_line = line - 1 + text[: mm.end()].count("\n")
        on_by = bool(src[by_line][len(text[: mm.end()].split("\n")[-1]):].strip())
        edits.append(dict(kind="agent", file=rel, name=c["name"], decl_line=line, decl_end=c["end"],
                          from_line=by_line + 1 if on_by else by_line + 2, head=m.group(1),
                          lemmas=names, prefix=steps[:k], suffix=steps[k + 1:], test=test, try_=n,
                          pv=None, orig=None, cut=None))
        print(rel, line, "try", n, steps[:k], m.group(1), len(names), steps[k + 1:])
    Path(sys.argv[2]).write_text(json.dumps(edits, indent=1))


if __name__ == "__main__":
    main()
