"""Publish recoverable, individually verified six-point proof shards to GCS."""
import hashlib
import json
import os
import subprocess
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from urllib.parse import quote
from urllib.request import Request, urlopen

BUCKET = "plexus-168819-erdos831-h6"
ROOT = Path("/work/erdos831-replay-volume/replay")
RUNTIME = Path("/work/erdos831-kernel")
PREFIX = "run-20261207"
META = "http://metadata.google.internal/computeMetadata/v1/instance/service-accounts/default/token"

def upload(path, name):
    for attempt in range(5):
        try:
            request = Request(META, headers={"Metadata-Flavor": "Google"})
            with urlopen(request, timeout=15) as response:
                token = json.load(response)["access_token"]
            obj = quote(f"{PREFIX}/{name}", safe="")
            uri = f"https://storage.googleapis.com/upload/storage/v1/b/{BUCKET}/o?uploadType=media&name={obj}"
            headers = {"Authorization": "Bearer " + token, "Content-Type": "application/octet-stream",
                       "Content-Length": str(path.stat().st_size)}
            with path.open("rb") as stream, urlopen(Request(uri, data=stream, headers=headers), timeout=180) as response:
                entry = json.load(response)
                if int(entry["size"]) != path.stat().st_size:
                    raise OSError("GCS object size mismatch")
            return
        except OSError:
            if attempt == 4:
                raise
            time.sleep(2 ** attempt)

def latest():
    receipts = ROOT / "checked.jsonl"
    if not receipts.exists():
        return {}
    lines = receipts.read_bytes().splitlines(keepends=True)
    rows = [json.loads(line) for line in lines if line.endswith(b"\n")]
    return {(r["word"], r["order"]): r for r in rows}

def groups():
    rows = map(json.loads, (RUNTIME / "cert-cvc5.jsonl").read_text().splitlines())
    keys = sorted((r["word"], r["order"]) for r in rows if r["result"] == "unsat")
    if len(keys) != len(set(keys)) or len(keys) != 2330:
        raise ValueError("Incorrect transcript size")
    return [keys[i:i + 16] for i in range(0, len(keys), 16)]

def shard(job):
    index, keys, rows = job
    label = f"shard-{index:03d}"
    ledger = ROOT / "shards" / (label + ".jsonl")
    paths = [ledger]
    with ledger.open("w") as receipt:
        for key in keys:
            stem = "C" + "_".join(key)
            source = ROOT / "SixReplay" / (stem + ".lean")
            log = ROOT / "logs" / (stem + ".log")
            row = rows[key]
            if hashlib.sha256(source.read_bytes()).hexdigest() != row["source_sha256"]:
                raise ValueError(f"Source changed for {stem}")
            marker = f"'Erdos831.RankedPlane.excluded_{key[0]}_{key[1]}' depends on axioms: [propext, Classical.choice, Quot.sound]"
            if marker not in log.read_text():
                raise ValueError(f"Axiom report missing for {stem}")
            objects = ROOT / ".lake/build/lib/lean/SixReplay"
            if not (objects / (stem + ".olean")).is_file():
                raise ValueError(f"Missing object for {stem}")
            paths += [source, log, log.with_suffix(".rss"), *sorted(objects.glob(stem + ".*"))]
            receipt.write(json.dumps(row) + "\n")
    with tempfile.TemporaryDirectory(dir=ROOT / "shards") as tmp:
        arc = Path(tmp) / (label + ".tar.zst")
        listing = Path(tmp) / "members"
        listing.write_text("".join(str(p.relative_to(ROOT)) + "\n" for p in paths))
        subprocess.run(["tar", "-I", "zstd -1 -T1", "-cf", str(arc), "-C", str(ROOT), "-T", str(listing)], check=True)
        upload(arc, "shards/" + arc.name)
        upload(ledger, "shards/" + ledger.name)
    (ROOT / "shards" / (label + ".uploaded")).touch()

def checkpoint(phase, final=False):
    folder = ROOT / "shards"
    folder.mkdir(exist_ok=True)
    rows = latest()
    batches = groups()
    pending = [(i, batch, rows) for i,batch in enumerate(batches)
               if all(rows.get(k, {}).get("valid") for k in batch)
               and not (folder / f"shard-{i:03d}.uploaded").exists()]
    for key,row in rows.items():
        if row["valid"]:
            continue
        stem = "C" + "_".join(key)
        log = ROOT / "logs" / (stem + ".log")
        marker = folder / (stem + ".failure")
        digest = hashlib.sha256(log.read_bytes()).hexdigest()
        if not marker.is_file() or marker.read_text() != digest:
            upload(log, "failures/" + log.name)
            marker.write_text(digest)
    def progress():
        packet = {"phase": phase, "updated_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
                  "kernel_checked": sum(r["valid"] for r in rows.values()), "total": 2330,
                  "failed_latest": sum(not r["valid"] for r in rows.values()),
                  "uploaded_shards": len(list(folder.glob("*.uploaded"))), "total_shards": len(batches)}
        path = ROOT / "progress.json"
        path.write_text(json.dumps(packet, indent=2) + "\n")
        upload(path, path.name)
        print(json.dumps(packet), flush=True)
    progress()
    with ThreadPoolExecutor(4) as pool:
        for _ in pool.map(shard, pending if final else pending[:8]):
            pass
    progress()
    for name in ("replay.log", "repair.log", "aggregate.log", "import-check.log"):
        p = ROOT / name
        if p.exists():
            upload(p, "logs/" + name)

if __name__ == "__main__":
    import sys
    checkpoint(sys.argv[1], "--all" in sys.argv)
