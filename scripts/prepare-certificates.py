"""Reassemble the oversized binary LRAT certificate from raw Git blobs."""

from hashlib import sha256
import json
from pathlib import Path
from tempfile import NamedTemporaryFile


ROOT = Path(__file__).resolve().parents[1]
MANIFEST = Path(__file__).with_name("certificates.json")


def digest(path: Path) -> str:
    with path.open("rb") as stream:
        for_hash = sha256()
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            for_hash.update(block)
        return for_hash.hexdigest()


def main() -> None:
    manifest = json.loads(MANIFEST.read_text(encoding="utf-8"))
    cert = ROOT / manifest["output"]
    parts = [(ROOT / item["file"], item) for item in manifest["parts"]]
    for path, part in parts:
        if path.stat().st_size != part["bytes"] or digest(path) != part["sha256"]:
            raise ValueError(f"Invalid certificate part {part['file']}")

    if cert.is_file() and cert.stat().st_size == manifest["bytes"] and digest(cert) == manifest["sha256"]:
        print("LRAT certificate SHA-256 verified.")
        return

    full_hash = sha256()
    count = 0
    with NamedTemporaryFile(dir=cert.parent, suffix=".lrat.tmp", delete=False) as temp:
        temp_path = Path(temp.name)
        try:
            for path, _ in parts:
                with path.open("rb") as stream:
                    for block in iter(lambda: stream.read(1024 * 1024), b""):
                        temp.write(block)
                        full_hash.update(block)
                        count += len(block)
            temp.close()
            if count != manifest["bytes"] or full_hash.hexdigest() != manifest["sha256"]:
                raise ValueError("The joined LRAT certificate failed its size or SHA-256 check")
            temp_path.replace(cert)
        finally:
            temp.close()
            temp_path.unlink(missing_ok=True)
    print("Reassembled and verified the frozen LRAT certificate.")


if __name__ == "__main__":
    main()
