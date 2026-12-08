#!/usr/bin/env python3
"""Summarize probe results: best cut per candidate, pvcgen cost vs. the original steps it replaces."""
import json, sys, glob, functools

@functools.lru_cache(None)
def src(f):
    return open(f).read().split("\n")

def code_lines(f, a, b):
    """Non-blank, non-comment lines among 1-based lines a..b-1 of file f."""
    n, depth = 0, 0
    for l in src(f)[a - 1:b - 1]:
        t = l.strip()
        if depth or t.startswith("/-"):
            depth += t.count("/-") - t.count("-/")
            continue
        if t and not t.startswith("--"):
            n += 1
    return n

latest = {}
for f in (__name__ == '__main__' and sys.argv[1:]) or sorted(glob.glob('.lake/pvcgen-stress/res-probe-*.jsonl')):
    for l in open(f):
        d = json.loads(l)
        if not d.get('summary'):
            latest[(d['file'], d['line'])] = d
rows = []
for d in latest.values():
        if d['errors']:
            continue
        ps = sorted(d['probes'], key=lambda p: p['id'])
        end = next((p for p in reversed(ps) if p['status'] == 'nogoals'), None)
        best = None
        for k, p in enumerate(ps):
            if p['status'] != 'closed':
                continue
            if end is None:
                continue
            between = sum(q['cost'] for q in ps[k:] if q is not end and q['id'] < end['id'])
            orig = end['hb'] - p['hb'] - between
            cand = dict(remaining=code_lines(d['file'], p['line'], d['line'] + d['nlines']), pv=p['cost'], orig=orig, line=p['line'])
            if best is None or cand['remaining'] > best['remaining']:
                best = cand
        rows.append((d, best, ps))
if __name__ == '__main__':
    closing = [(d, b) for d, b, _ in rows if b and b['remaining'] >= 2]
    print(f"candidates {len(rows)}; closing with >=2 lines replaced: {len(closing)}; "
          f"net lines cut {sum(b['remaining'] - 1 for _, b in closing)}")
    tot_pv = sum(b['pv'] for _, b in closing); tot_orig = sum(b['orig'] for _, b in closing)
    print(f"heartbeats over those: pvcgen {tot_pv}, original steps {tot_orig}")
    for d, b in sorted(closing, key=lambda x: -x[1]['remaining']):
        print(f"{b['remaining']:3d}/{d['nlines']:3d}  pv {b['pv']:6d}  orig {b['orig']:6d}  "
              f"{d['file']}:{b['line']}  {d['name']}")
