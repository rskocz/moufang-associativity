"""Check that all requested root names and just the three allowed axioms occur in a Lean export."""
import json, sys
from pathlib import Path

root = Path(__file__).resolve().parent
expected = set((root/'targets.txt').read_text().splitlines())
if len(expected) != 17:
    raise SystemExit('Expected 17 targets')
allowed = {'propext','Classical.choice','Quot.sound'}
names = {0:''}
found = set()
axioms = set()
with open(sys.argv[1] if len(sys.argv)>1 else root/'prooftargets.ndjson', 'rb') as f:
    for line in f:
        if line.startswith(b'{"in":'):
            obj = json.loads(line)
            pair = obj.get('str') or obj.get('num')
            prefix = names[pair['pre']]
            segment = str(pair.get('str',pair.get('i',pair.get('num'))))
            names[obj['in']] = (prefix+'.' if prefix else '') + segment
        elif line.startswith((b'{"thm":',b'{"def":',b'{"axiom":',b'{"opaque":')):
            kind, d = next(iter(json.loads(line).items()))
            name = names[d['name']]
            if kind == 'axiom':
                axioms.add(name)
            elif name in expected:
                found.add(name)
if found != expected or axioms != allowed:
    raise SystemExit(f'Missing {expected-found}, observed axioms {axioms}')
print('All 17 named declarations found. Exported axioms',sorted(axioms))
