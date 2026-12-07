#!/usr/bin/env python3
"""Verify SHA-256 checksums and byte sizes listed in results_v3/manifest_v3.json."""

import hashlib
import json
import sys
from pathlib import Path


def main() -> int:
    root = Path(__file__).resolve().parent
    manifest_path = root / "results_v3" / "manifest_v3.json"
    data = json.loads(manifest_path.read_text(encoding="utf-8"))
    files = data.get("files", {})

    verified = 0
    errors = []
    for rel_path, meta in sorted(files.items()):
        fpath = root / rel_path
        if not fpath.is_file():
            errors.append(f"MISSING: {rel_path}")
            continue
        raw = fpath.read_bytes()
        sha = hashlib.sha256(raw).hexdigest()
        if len(raw) != meta["bytes"] or sha != meta["sha256"]:
            errors.append(
                f"MISMATCH: {rel_path} (bytes={len(raw)} vs {meta['bytes']}, sha256={sha} vs {meta['sha256']})"
            )
            continue
        verified += 1

    print(f"Manifest timestamp: {data.get('generated_at')}")
    print(f"Verified files: {verified}/{len(files)}")
    if errors:
        for err in errors:
            print(" ", err)
        return 1
    print("SHA-256 CHECKSUM AUDIT: PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
