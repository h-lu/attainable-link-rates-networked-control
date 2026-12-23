"""Run the finite checks and compare their exact outputs with the supplied record."""
import json
from pathlib import Path
import sys

sys.dont_write_bytecode = True
import burst
import envelopes
import flows
import geometry
import paths
import products
import signals
import timing


def run():
    if not __debug__:
        raise RuntimeError("Re-run Python without -O. The finite checks use assertions.")
    suites = (signals, timing, products, envelopes, flows, paths, burst, geometry)
    actual = {m.__name__: m.checks() for m in suites}
    print(json.dumps(actual, sort_keys=True, indent=2))
    if "--print-only" not in sys.argv:
        path = Path(__file__).with_name("expected.json")
        expected = json.loads(path.read_text(encoding="utf-8"))
        if actual != expected:
            raise SystemExit("The exact outputs differ from expected.json")
        print("All finite checks passed and match expected.json.")


if __name__ == "__main__":
    run()
