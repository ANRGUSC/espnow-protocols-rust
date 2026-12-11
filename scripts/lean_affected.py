"""Select proof targets for a git change, conservatively on an unknown base."""

import json
import subprocess
import sys


PROOF_TARGETS = {
    "aodv": "proofs/Aodv/",
    "consensus": "proofs/Consensus/",
    "echo": "proofs/Echo/",
    "flooding": "proofs/Flooding/",
    "hello": "proofs/Hello/",
    "leader-election": "proofs/LeaderElection/",
    "two-phase-commit": "proofs/TwoPhaseCommit/",
}
SHARED_PREFIXES = ("protocol-api/", "sim/", "espnow/", "examples/firmware/", "proofs/Shared/")
SHARED_FILES = {
    "Cargo.toml",
    "Cargo.lock",
    "proofs/lean-toolchain",
    "proofs/lakefile.toml",
    "proofs/lake-manifest.json",
    "scripts/verify-protocol",
    "scripts/lean_affected.py",
    ".github/workflows/lean.yml",
}


def affected(base: str, head: str) -> list[str]:
    if not base or not head:
        return sorted(PROOF_TARGETS)
    result = subprocess.run(
        ["git", "diff", "--name-only", "--no-renames", "-z", base, head, "--"],
        capture_output=True,
        check=False,
    )
    if result.returncode:
        return sorted(PROOF_TARGETS)
    paths = result.stdout.decode("utf-8", errors="surrogateescape").split("\0")
    if any(path in SHARED_FILES or path.startswith(SHARED_PREFIXES) for path in paths):
        return sorted(PROOF_TARGETS)
    return sorted(
        name
        for name, proof_path in PROOF_TARGETS.items()
        if any(path.startswith((f"protocols/{name}/", proof_path)) for path in paths)
    )


if __name__ == "__main__":
    print(json.dumps(affected(*sys.argv[1:]), separators=(",", ":")))
