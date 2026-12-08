#!/usr/bin/env python3
"""Choose pvcgen replacements from the probe, variant and control results.

Usage: choose.py <census.json> <out.json> [--pvmax N] [--min-cut N]

Two kinds of edit, at most one per proof (the one cutting more lines):
- tail: the probe pass found that `pvcgen` closes every goal left at a top-level step; the steps
  from there to the end become `pvcgen` (`all_goals pvcgen` with several goals).
- whole: the variant pass found that `simp only [L] <;> pvcgen` or `simp [L] <;> pvcgen` closes
  the whole proof, where L are the names the original proof passes to simp, rw and unfold, and the
  control pass found that the simp call alone does not close it.
"""
import json
import re
import sys
import glob
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
import analyze  # noqa: E402  (reads the probe results on import)

P = Path(__file__).parent


def arg(name, default):
    return int(sys.argv[sys.argv.index(name) + 1]) if name in sys.argv else default


def wrap(head, names, tail="", width=96):
    """`head [n1, n2, …] tail` broken into lines of at most `width` characters."""
    lines, cur = [], head + " ["
    for k, n in enumerate(names):
        piece = n + ("," if k < len(names) - 1 else "]")
        sep = "" if cur.endswith("[") else " "
        if len(cur) + len(sep) + len(piece) > width and not cur.endswith("["):
            lines.append(cur)
            cur = "  " + piece
        else:
            cur += sep + piece
    if tail and len(cur) + 1 + len(tail) > width:
        lines.append(cur)
        cur = "  " + tail
    elif tail:
        cur += " " + tail
    lines.append(cur)
    return "\n".join(lines)


PROGRAMISH = re.compile(r"Pr\{|Pr\[|prEvent|probEvent|probOutput|probFailure|𝒟\[|evalDist|=ᵈ|"
                        r"simulateQ|\bwp\b|Triple|∈ support|\bsupport \(|finSupport|OracleComp|ProbComp|\.run\b|OptionT|"
                        r"StateT|Completeness|Soundness|liftComp")


def programish(file, line, end):
    """Whether the statement, without the declaration's name, is about programs."""
    text = "\n".join(analyze.src(file)[line - 1:end])
    stmt = re.split(r":=\s*by\b", text, maxsplit=1)[0]
    stmt = re.sub(r"^.*?\b(theorem|lemma|example)\s+\S*", "", stmt, count=1, flags=re.S)
    return bool(PROGRAMISH.search(stmt))


def main():
    census = {(d["file"], d["line"]): d for d in json.load(open(sys.argv[1]))}
    pvmax, mincut = arg("--pvmax", 20000), arg("--min-cut", 2)
    chosen = {}
    drop = set()
    if (P / "drop.json").exists():
        drop = {tuple(x) for x in json.load(open(P / "drop.json"))}

    # tail edits
    for d, best, ps in analyze.rows:
        if not best or best["pv"] > pvmax:
            continue
        cut = best["remaining"] - 1
        if cut < mincut:
            continue
        c = census[(d["file"], d["line"])]
        if not programish(d["file"], d["line"], c["end"]):
            continue
        goals = next(p["goals"] for p in ps if p["line"] == best["line"] and p["status"] == "closed")
        chosen[(d["file"], d["line"])] = dict(
            kind="tail", file=d["file"], name=d["name"], decl_line=d["line"], decl_end=c["end"],
            from_line=best["line"], tactic="pvcgen" if goals == 1 else "all_goals pvcgen",
            cut=cut, pv=best["pv"], orig=best["orig"])

    # whole-proof edits
    simp_alone = set()
    for f in glob.glob(str(P / "res-control.jsonl")):
        for l in open(f):
            r = json.loads(l)
            if r.get("summary"):
                continue
            for p in r["probes"]:
                if p["status"] == "closed":
                    simp_alone.add((r["file"], r["line"], p["kind"].removesuffix("_alone")))
    for l in open(P / "res-variant.jsonl"):
        r = json.loads(l)
        if r.get("summary") or r["errors"]:
            continue
        c = census[(r["file"], r["line"])]
        if not programish(r["file"], r["line"], c["end"]):
            continue
        for p in r["probes"]:
            if p["kind"] not in ("simp_only", "simp") or p["status"] != "closed":
                continue
            if p["cost"] > pvmax or (r["file"], r["line"], p["kind"]) in simp_alone:
                continue
            src = analyze.src(r["file"])
            text = "\n".join(src[r["line"] - 1:c["end"]])
            m = re.search(r":=\s*by\b", text)
            by_line = r["line"] - 1 + text[: m.end()].count("\n")   # 0-based
            on_by = bool(src[by_line][len(text[: m.end()].split("\n")[-1]):].strip())
            from_line = by_line + 1 if on_by else by_line + 2
            old = analyze.code_lines(r["file"], from_line, c["end"] + 1)
            head = "simp only" if p["kind"] == "simp_only" else "simp"
            tac = wrap(head, r["lemmas"]) + "\npvcgen"
            cut = old - len(tac.split("\n"))
            if cut < mincut:
                continue
            prev = chosen.get((r["file"], r["line"]))
            if prev and prev["cut"] >= cut:
                continue
            chosen[(r["file"], r["line"])] = dict(
                kind="whole-" + p["kind"], file=r["file"], name=r["name"], decl_line=r["line"],
                decl_end=c["end"], from_line=from_line, tactic=tac, cut=cut, pv=p["cost"],
                orig=None, head=head, lemmas=r["lemmas"])
    out = sorted((e for k, e in chosen.items() if k not in drop),
                 key=lambda e: (e["file"], e["decl_line"]))
    Path(sys.argv[2]).write_text(json.dumps(out, indent=1))
    kinds = {}
    for e in out:
        kinds.setdefault(e["kind"], [0, 0])
        kinds[e["kind"]][0] += 1
        kinds[e["kind"]][1] += e["cut"]
    print(f"{len(out)} edits, {sum(e['cut'] for e in out)} lines cut; by kind {kinds}")


if __name__ == "__main__":
    main()
