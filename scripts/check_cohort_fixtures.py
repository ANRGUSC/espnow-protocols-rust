"""Verify fixture bytes against the recorded PyWiSim revision's digest manifest."""

import hashlib
import json
from pathlib import Path


def main():
    root = Path(__file__).resolve().parents[1] / "fixtures" / "cohort"
    pins = json.loads((root / "pins.json").read_bytes())
    expected = pins["fixtures"]
    actual = {path.stem: path for path in root.glob("*.json") if path.name != "pins.json"}
    if len(expected) != 15 or expected.keys() != actual.keys():
        raise SystemExit("the pinned cohort must contain exactly 15 registered fixtures")
    for slug, path in actual.items():
        if hashlib.sha256(path.read_bytes()).hexdigest() != expected[slug]:
            raise SystemExit(f"fixture digest mismatch: {path}")
    print(f"Verified {len(actual)} fixture digests from {pins['source_revision']}")


if __name__ == "__main__":
    main()
