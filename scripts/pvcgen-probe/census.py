#!/usr/bin/env python3
"""Census of ArkLib proofs whose statements are about oracle computations.

Usage: census.py <repo> <out.json>

For every `theorem`/`lemma`/`example` under ArkLib/ and ArkLibTest/, records the line span,
the statement's tags (event, support, dist, simulateQ, wp, run) and the proof's length.
"""
import json
import re
import sys
from pathlib import Path

DECL = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|nonrec)\s+)*"
    r"(theorem|lemma|example)\b\s*([^\s:({\[]*)"
)
TAGS = {
    "event": re.compile(r"Pr\{|Pr\[|prEvent|probEvent|probOutput|probFailure|prFail"),
    "support": re.compile(r"support|finSupport"),
    "dist": re.compile(r"𝒟\[|evalDist|=ᵈ"),
    "simulateQ": re.compile(r"simulateQ"),
    "wp": re.compile(r"\bwp\b|Triple|⦃"),
    "security": re.compile(r"[cC]ompleteness|[sS]oundness|knowledgeSound|Extractor|zeroKnowledge"),
    "run": re.compile(r"\.run\b|Reduction\.run|Prover\.run|Verifier\.run"),
}


def decl_spans(lines):
    """Yield (start, end) line indices (0-based, end exclusive) of declarations."""
    starts = [i for i, l in enumerate(lines) if DECL.match(l)]
    for s in starts:
        e = s + 1
        while e < len(lines):
            l = lines[e]
            if l and not l[0].isspace() and not l.startswith(")"):
                break
            e += 1
        while e > s + 1 and not lines[e - 1].strip():
            e -= 1
        yield s, e


def split_statement(text):
    """Return (statement, proof, is_tactic) at the first `:=` outside brackets."""
    depth = 0
    opens, closes = "([{⟨", ")]}⟩"
    k = 0
    while k < len(text) - 1:
        c = text[k]
        if c in opens:
            depth += 1
        elif c in closes:
            depth = max(depth - 1, 0)
        elif c == ":" and text[k + 1] == "=" and depth == 0:
            proof = text[k + 2:]
            m = re.match(r"\s*by\b", proof)
            if m:
                return text[:k], proof[m.end():], True
            return text[:k], proof, False
        k += 1
    return text, "", False


def main():
    repo = Path(sys.argv[1])
    out = []
    for root in ("ArkLib", "ArkLibTest"):
        for f in sorted((repo / root).rglob("*.lean")):
            lines = f.read_text().split("\n")
            for s, e in decl_spans(lines):
                text = "\n".join(lines[s:e])
                stmt, proof, tactic = split_statement(text)
                tags = sorted(k for k, r in TAGS.items() if r.search(stmt))
                m = DECL.match(lines[s])
                out.append({
                    "file": str(f.relative_to(repo)),
                    "line": s + 1,
                    "end": e,
                    "name": m.group(2) if m else "",
                    "kind": m.group(1) if m else "",
                    "nlines": e - s,
                    "proof_lines": proof.count("\n") + (1 if proof.strip() else 0),
                    "tactic": tactic,
                    "tags": tags,
                })
    Path(sys.argv[2]).write_text(json.dumps(out, indent=0))
    tagged = [d for d in out if d["tags"] and d["tactic"]]
    print(f"{len(out)} declarations, {len(tagged)} tactic proofs with oracle tags, "
          f"{sum(d['nlines'] for d in tagged)} lines")
    for k in TAGS:
        sel = [d for d in tagged if k in d["tags"]]
        print(f"  {k}: {len(sel)} decls, {sum(d['nlines'] for d in sel)} lines")


if __name__ == "__main__":
    main()
