"""Resume on the proof disk, publish verified shards, and assemble the final theorem."""
import shutil
import os
import subprocess
import sys
import time
from pathlib import Path
from cloud_six_checkpoint import ROOT, RUNTIME, checkpoint, latest, upload

def run():
    toolchain = ROOT.parent / "runtime/toolchains/leanprover--lean4---v4.35.0"
    smt = RUNTIME / "smt435"
    palomar = RUNTIME / "palomar"
    dirs = [ROOT / ".lake/build/lib/lean", palomar / ".lake/build/lib/lean",
            smt / ".lake/build/lib/lean", palomar / "Replay/.lake/build/lib/lean"]
    dirs += [p / ".lake/build/lib/lean" for p in sorted((smt / ".lake/packages").iterdir())]
    os.environ.update(PATH=f"{toolchain}/bin:" + os.environ["PATH"],
                      LEAN_PATH=":".join(map(str, dirs)), LEAN_SYSROOT=str(toolchain),
                      LD_LIBRARY_PATH=f"{toolchain}/lib/lean:{toolchain}/lib", LEAN_NUM_THREADS="1")
    plugin = smt / ".lake/packages/cvc5/.lake/build/lib/libcvc5_cvc5.so"
    scripts = Path(__file__).resolve().parent
    transcript = RUNTIME / "cert-cvc5.jsonl"
    # Lean resolves the top-level SixReplay package from the first search path.
    # Install the reconstruction extension there as well when restoring shards.
    case_dir = ROOT / ".lake/build/lib/lean/SixReplay"
    case_dir.mkdir(parents=True, exist_ok=True)
    for src in (palomar / "Replay/.lake/build/lib/lean/SixReplay").glob("EqualitySum.*"):
        shutil.copyfile(src, case_dir / src.name)
    (ROOT / "SixReplay").mkdir(exist_ok=True)
    shutil.copyfile(palomar / "Replay/SixReplay/EqualitySum.lean", ROOT / "SixReplay/EqualitySum.lean")
    receipts = ROOT / "checked.jsonl"
    if receipts.exists():
        data = receipts.read_bytes()
        if data and not data.endswith(b"\n"):
            complete = data.rfind(b"\n") + 1
            (ROOT / "interrupted-receipt.txt").write_bytes(data[complete:])
            receipts.write_bytes(data[:complete])
    else:
        receipts.touch()
    valid = [r for r in latest().values() if r["valid"]]
    for row in valid:
        obj = ROOT / ".lake/build/lib/lean/SixReplay" / ("C"+row["word"]+"_"+row["order"]+".olean")
        if not obj.is_file():
            raise RuntimeError("Restore the missing shard before resuming: " + str(obj))
    # Import a previously accepted theorem before starting workers after a VM move.
    if valid:
        first = valid[0]
        stem = first["word"]+"_"+first["order"]
        query = f"import SixReplay.C{stem}\n#print axioms Erdos831.RankedPlane.excluded_{stem}\n"
    else:
        query = "import Erdos831.Classification\n#print axioms Erdos831.RankedPlane.lower_six_of_exclusions\n"
    probe = subprocess.run(["lean","--stdin"], input=query, text=True, capture_output=True, check=True)
    if "[propext, Classical.choice, Quot.sound]" not in probe.stdout:
        raise RuntimeError("Checkpoint import has an unexpected axiom report")
    (ROOT / "import-check.log").write_text(probe.stdout)

    def execute(phase, cmd):
        with (ROOT / (phase+".log")).open("a") as log:
            proc = subprocess.Popen(cmd, cwd=smt, stdout=log, stderr=subprocess.STDOUT)
            while proc.poll() is None:
                checkpoint(phase)
                try:
                    proc.wait(timeout=25)
                except subprocess.TimeoutExpired:
                    pass
            if proc.returncode:
                raise RuntimeError(f"{phase} exited with {proc.returncode}")
    base = [sys.executable, str(scripts/"replay_ordered.py"), str(transcript), str(RUNTIME/"bridges435"), str(ROOT), str(plugin)]
    execute("replay", base + ["--workers","44","--timeout","300"])
    execute("repair", base + ["--workers","16","--timeout","600","--repair-failed"])
    checkpoint("checking-completeness", final=True)
    execute("aggregate", [sys.executable,str(scripts/"check_six_result.py"),str(transcript),str(ROOT)])
    report = subprocess.run(["lean","--stdin"], input="import SixReplay\n#print axioms Erdos831.lower_six\n#print axioms Erdos831.h_six\n",
                            text=True, capture_output=True, check=True)
    for name in ("lower_six","h_six"):
        if f"'Erdos831.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]" not in report.stdout:
            raise RuntimeError("Final axiom check failed")
    axioms = ROOT / "final-axioms.txt"
    axioms.write_text(report.stdout)
    upload(axioms, axioms.name)
    source = ROOT / "verified-sources.tar.zst"
    subprocess.run(["tar","-I","zstd -3 -T4","-cf",str(source),"-C",str(ROOT),"SixReplay","SixReplay.lean","checked.jsonl"],check=True)
    upload(source,source.name)
    upload(ROOT/"checked.jsonl","checked.jsonl")
    checkpoint("complete",final=True)

if __name__ == "__main__":
    try:
        run()
    except Exception:
        import traceback
        fail = ROOT / "driver-error.log"
        fail.write_text(traceback.format_exc())
        upload(fail,"logs/driver-error.log")
        checkpoint("needs-attention")
        raise
