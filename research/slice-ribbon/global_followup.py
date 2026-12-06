"""Look for replayable unlinks missed by basic simplification."""
import json
from pathlib import Path
import random
import sys

import snappy
from band_screen import candidates, components, fox_nullity, linking_zero


def main():
    data = json.loads(Path(sys.argv[1]).read_text())
    random.seed(44)
    count, hits, best = 0, [], None
    for out, spec in candidates(snappy.Link(data['pd']), 'shortest', 4, 2):
        if not linking_zero(out):
            continue
        out.simplify('basic')
        if any(fox_nullity(out, p) != 2 for p in (3, 5, 7, 11, 13)):
            continue
        count += 1
        out.simplify('global')
        assert components(out) == 2
        score = (len(out.crossings), spec)
        if best is None or score < best:
            best = score
        if not out.crossings:
            hits.append(spec)
    print(json.dumps({'seed': 44, 'fixture': data['knot'], 'global_attempts': count,
                      'unlinks': hits, 'smallest_residual': best}, sort_keys=True))


if __name__ == '__main__':
    main()
