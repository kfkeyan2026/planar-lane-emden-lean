"""Restore the R56 dependency files used by this project from the author's R56 source archive."""
from pathlib import Path
import argparse
import hashlib
import json
import zipfile


def digest(data):
    return hashlib.sha256(data).hexdigest()


def restore(source, root):
    spec = json.loads((root / "verification/r56-dependency.json").read_bytes())
    if digest(source.read_bytes()) != spec["archive_sha256"]:
        raise ValueError("R56 archive digest does not match verification/r56-dependency.json")
    with zipfile.ZipFile(source) as archive:
        for target, entry in spec["files"].items():
            original = archive.read(entry["source"])
            if "edits" in entry:
                lines = original.decode("utf-8-sig").splitlines()
                for start, end, replacement in reversed(entry["edits"]):
                    lines[start:end] = replacement
                text = entry["newline"].join(lines) + entry["trailing_newline"]
                restored = (b"\xef\xbb\xbf" if entry["bom"] else b"") + text.encode("utf-8")
            else:
                restored = original
            if digest(restored) != entry["sha256"]:
                raise ValueError(f"Restored source digest mismatch for {target}")
            path = root / target
            if path.exists() and digest(path.read_bytes()) != entry["sha256"]:
                raise ValueError(f"Local file differs from the release for {target}")
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(restored)
    return len(spec["files"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    args = parser.parse_args()
    print("Restored", restore(args.source, Path(__file__).resolve().parent), "R56 files")