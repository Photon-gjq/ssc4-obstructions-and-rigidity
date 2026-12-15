"""Check the printed transitive dependencies and audit coverage. Run after lake build."""

from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def ensure(ok, detail):
    if not ok:
        raise SystemExit(detail)


def public_theorems():
    # Repository convention: one declaration per line, named namespaces.
    names = []
    for path in sorted(ROOT.rglob("*.lean")):
        if ".lake" in path.parts:
            continue
        source = path.read_text(encoding="utf-8")
        ensure(not re.search(r"\b(sorry|admit|axiom|native_decide)\b", source),
               f"Disallowed construct in {path}")
        stack = []
        for line in re.sub(r"/-.*?-/|--[^\n]*", "", source, flags=re.S).splitlines():
            line = line.strip()
            if line.startswith("namespace "):
                stack.append(line.split()[1])
            elif line.startswith("end "):
                ensure(stack.pop() == line.split()[1], f"Bad namespace in {path}")
            elif re.match(r"^(theorem|lemma) ", line):
                names.append(".".join(stack + [line.split()[1]]))
            elif re.search(r"\b(theorem|lemma)\s+\w+", line):
                ensure(line.startswith(("private theorem ", "private lemma ")),
                       f"Check declaration format in {path}: {line}")
        ensure(not stack, f"Unclosed namespace in {path}")
    return names


def main():
    names = public_theorems()
    ensure(names, "Missing source declarations")
    path = ROOT / "SSC4/AxiomAudit.lean"
    requests = re.findall(r"^#print axioms (\S+)$", path.read_text(encoding="utf-8"), re.M)
    ensure(sorted(names) == sorted(requests), f"Audit mismatch: {set(names) ^ set(requests)}")
    result = subprocess.run(["lake", "env", "lean", "SSC4/AxiomAudit.lean"], cwd=ROOT,
                            stdout=subprocess.PIPE, encoding="utf-8", check=True)
    seen = []
    print(result.stdout, end="")
    for line in result.stdout.splitlines():
        match = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[(.*)\])", line)
        ensure(match, f"Unrecognized Lean output: {line!r}")
        name, deps = match.groups()
        unexpected = set(deps.split(", ")) - ALLOWED if deps else set()
        ensure(not unexpected, f"{name} uses {unexpected}")
        seen.append(name)
    ensure(seen == requests, "Missing or unexpected dependency report")
    print(f"PASS {len(seen)} public theorems, no unapproved dependencies")


if __name__ == "__main__":
    main()
