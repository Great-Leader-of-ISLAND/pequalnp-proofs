"""Test the NOT root directly with the two completed projection tiers."""

import json
from pathlib import Path
from time import monotonic

import kchk
import kgen


def main():
    here = Path(__file__).resolve().parent
    witness = json.loads((here / "witness16.json").read_text())
    cache = json.loads((here / "projections-cached.json").read_text())
    roots = [tuple(entry) for tier in ("rt3", "rt2") for entry in cache[tier]]
    instance, _, _, _ = kgen.layout([tuple(edge) for edge in witness["edges"]])
    engine = kchk.Engine(instance)
    if not engine.pOk(0, roots):
        raise ValueError("invalid cached projections")

    print(f"cached_projections={len(roots)} relation_source={cache['source_run']}", flush=True)
    for bound, min_true in ((15, 1), (14, 0)):
        for true_gates in range(min_true, bound + 1):
            start = monotonic()
            before = kchk.STATS["node"]
            print(f"starting K={bound} t={true_gates}", flush=True)
            result = engine.chk([], roots, 0, bound, true_gates, kchk.FF, 1)
            nodes = kchk.STATS["node"] - before
            print(f"K={bound} t={true_gates} result={result} nodes={nodes} "
                  f"seconds={monotonic() - start:.2f}", flush=True)
            if result:
                print("CACHED_ROUTE_INCONCLUSIVE", flush=True)
                return

    print("CACHED_ROOTS_REPLAYED; projection validity and original Lean proof pending", flush=True)


if __name__ == "__main__":
    main()
