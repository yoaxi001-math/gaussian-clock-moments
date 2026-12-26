"""Check each module with Lean 4.19. Run from the project root via lake env python scripts/verify.py."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import re
import subprocess
import sys
import tomllib

ROOT = Path(__file__).resolve().parents[1]
MODULES = tomllib.loads((ROOT / "lakefile.toml").read_text(encoding="utf-8"))["lean_lib"][0]["roots"]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
ENTRY = "ClockCounts"  # imports CrossingCounts and RootStability


def check(module, env, out):
    src = ROOT / (module + ".lean")
    body = src.read_text(encoding="utf-8")
    if re.search(r"\b(sorry|admit|axiom|native_decide)\b", body):
        raise ValueError(f"{module} contains a forbidden token. Check comments as well as code.")
    result = subprocess.run(["lean", "-DwarningAsError=true", "-o",
                             str(out / (module + ".olean")), src.name],
                            cwd=ROOT, env=env, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, encoding="utf-8")
    if result.returncode:
        raise RuntimeError(f"{module}\n{result.stdout}")
    checks = re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]", result.stdout)
    if not checks or len(checks) != len(re.findall(r"^#print axioms ", body, re.M)):
        raise ValueError(f"Check #print axioms output for {module}\n{result.stdout}")
    for name, ax in checks:
        if set(ax.split(", ")) - ALLOWED:
            raise ValueError(f"Review {name}: {ax}")
    return (src.name, sha256(body.encode("utf-8")).hexdigest(), checks)


def main():
    version = subprocess.check_output(["lean", "--version"], cwd=ROOT, encoding="utf-8").strip()
    if "version 4.19.0," not in version:
        raise RuntimeError(version)
    print(version)
    print("Lean modules checked with -DwarningAsError=true. SHA-256 uses LF newlines.")
    with TemporaryDirectory() as path:
        out = Path(path)
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join([path, env.get("LEAN_PATH", "")])
        with ThreadPoolExecutor(max_workers=2) as pool:
            queued = [pool.submit(check, m, env, out) for m in MODULES if m != ENTRY]
            rows = [r.result() for r in queued]
        rows.append(check(ENTRY, env, out))
    for src, digest, checks in rows:
        print(f"\n{src}  {digest}")
        for name, ax in checks:
            print(f"  {name}  [{ax}]")
    print(f"\nPASS   {len(rows)} modules   {sum(len(r[2]) for r in rows)} named axiom reports")


if __name__ == "__main__":
    main()
