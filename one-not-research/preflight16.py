"""Test both lower-bound roots for the independently replayed 16-gate witness."""

import json
from pathlib import Path
from time import monotonic

import kchk
import kgen


def main():
    source = Path(__file__).with_name("witness16.json")
    witness = json.loads(source.read_text())
    gates = witness["gates"]
    if len(gates) != 16 or witness["entries_verified"] != 256:
        raise ValueError("expected the 16-gate replay record")

    started = monotonic()
    instance, _, _, info = kgen.layout([tuple(edge) for edge in witness["edges"]])
    engine = kchk.Engine(instance)
    print(f"pair_rows={len(info['P'])} width={instance.NN}", flush=True)
    tables = kgen.tables(engine, verbose=True, cap=15)
    validated = []
    for depth in (3, 2, 1):
        for row in tables[depth]:
            if not kchk.okE(engine, kchk.pr(validated, row[0]), row):
                raise ValueError(f"projection table replay failed: {row!r}")
        validated = tables[depth] + validated
    roots = tables[3] + tables[2] + tables[1]
    if not engine.pOk(0, roots):
        raise ValueError("invalid root projection table")
    print(f"TABLES_REPLAYED seconds={monotonic() - started:.2f}", flush=True)

    for bound, minimum_true in ((14, 0), (15, 1)):
        for true_gates in range(minimum_true, bound + 1):
            tick = monotonic()
            result = engine.chk([], roots, 0, bound, true_gates, kchk.FF, 1)
            print(f"root K={bound} t={true_gates} result={result} seconds={monotonic() - tick:.2f}", flush=True)
            if result:
                print("ROOT_ROUTE_INCONCLUSIVE", flush=True)
                return

    print("PYTHON_ROOTS_REPLAYED", flush=True)


if __name__ == "__main__":
    main()
