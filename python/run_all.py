"""Run all sibling checks with assertions enabled, in isolated processes."""

from pathlib import Path
import os
import subprocess
import sys
from time import monotonic


def main():
    directory = Path(__file__).resolve().parent
    scripts = sorted(p for p in directory.glob("*.py") if p.name != "run_all.py")
    if not scripts:
        raise SystemExit("No checks found")
    env = dict(os.environ, PYTHONUTF8="1")
    env.pop("PYTHONOPTIMIZE", None)
    failed = []
    for script in scripts:
        print(f"\n--- {script.name} ---", flush=True)
        start = monotonic()
        try:
            subprocess.run([sys.executable, "-B", str(script)], cwd=directory,
                           env=env, check=True, timeout=120)
        except (subprocess.CalledProcessError, subprocess.TimeoutExpired) as error:
            print(error, flush=True)
            failed.append(script.name)
        else:
            print(f"PASS {script.name} ({monotonic() - start:.2f}s)", flush=True)
    print(f"\n{len(scripts) - len(failed)}/{len(scripts)} passed")
    if failed:
        raise SystemExit("Failed " + ", ".join(failed))


if __name__ == "__main__":
    main()
