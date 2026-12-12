"""Rebuild the Lean project and match every explicit theorem with its audit entry.

Usage: python verify.py [--standalone PATH]
Requires Python 3.10+ and the pinned Lean toolchain on PATH. No pip packages.
"""
import argparse
import csv
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
MODULES = ROOT / "ChenXiao"
GUIDE = {
    "Annulus": "3.3–3.5", "Boundary": "5.1; 5.3–5.4",
    "Bundle": "3.1–3.7", "Descent": "1.3; 1.4", "Exhaustion": "1; 3–6",
    "Disc": "1.3; 1.4", "Grauert": "2.1–2.6", "Levi": "3.4 (3.11)", "Main": "1.1–1.2; 3.4–3.6",
    "Maximum": "1.3; 1.4", "Modification": "4.1–4.2", "Projective": "1.1; 3",
    "Radius": "3.3–3.5", "Regularity": "1.1; 3.4–3.6",
    "Residue": "2 (canonical case)", "Results": "1.1–1.2",
    "Stein": "6.1–6.6", "Surface": "5.1–5.4",
}

def run(*cmd):
    result = subprocess.run(cmd, cwd=ROOT, capture_output=True,
                            encoding="utf-8", errors="replace")
    output = result.stdout + "\n" + result.stderr
    if result.returncode or re.search(r"(?im)(?:^|[ :])(warning|error):", output):
        sys.stderr.write(output)
        raise SystemExit(f"Check failed: {' '.join(cmd)}")
    return output

def ordered():
    entries = {}
    def add(module):
        if module in entries:
            return
        source = (MODULES / (module + ".lean")).read_text(encoding="utf-8-sig")
        for dep in re.findall(r"^import (\S+)", source, re.M):
            if dep.startswith("ChenXiao."):
                add(dep.split(".", 1)[1])
            elif dep != "Std":
                raise ValueError(dep)
        entries[module] = source
    for f in sorted(MODULES.glob("*.lean")):
        add(f.stem)
    return entries

def declarations(source):
    # These modules use top-level namespaces and named or anonymous sections.
    scopes = []
    for n, line in enumerate(source.splitlines(), 1):
        if line.startswith("namespace "):
            scopes.append(line.split()[1])
        elif re.match(r"^(noncomputable )?section\b", line):
            scopes.append("")
        elif re.match(r"^end\b", line):
            scopes.pop()
        elif line.startswith("theorem "):
            name = ".".join(s for s in scopes + [line.split()[1]] if s)
            yield n, name
    if scopes:
        raise ValueError(scopes)

def single(entries):
    contents = ["import Std\n\n/-!\n# Chen and Xiao, arXiv:2612.09791v1\n\n"
                "Partial Lean 4.24.0 formalization. The principal results require\n"
                "explicit analytic and geometric inputs. See STATUS.md in the\n"
                "source project for their mathematical scope.\n-/\n"]
    for k, v in entries.items():
        body = re.sub(r"^import .+\n", "", v, flags=re.M).strip()
        contents.append(f"\n/- Original module: ChenXiao.{k} -/\nsection\n{body}\nend\n")
    return "".join(contents)

def index(entries, report):
    audit = {name: ", ".join(sorted(s.strip() for s in ax.split(",") if s.strip()))
             for name, ax in re.findall(r"^PASS (\S+)\s+\[([^\]]*)\]", report, re.M)}
    rows = []
    for k, src in sorted(entries.items()):
        for n, name in declarations(src):
            if name not in audit:
                raise ValueError(f"Missing in audit: {k}:{n} {name}")
            rows.append([name, f"ChenXiao/{k}.lean", n, GUIDE[k], audit[name]])
    if len(rows) != len({x[0] for x in rows}):
        raise ValueError("Duplicate name")
    with (ROOT / "Theorems.csv").open("w", newline="", encoding="utf-8-sig") as f:
        out = csv.writer(f, lineterminator="\n")
        out.writerow(["Name", "Source", "Line", "Module relevance", "Axioms (excludes hypotheses)"])
        out.writerows(rows)
    print(f"{len(rows)} explicit theorem declarations in {len(entries)} modules.")
    print(" ".join(report[report.rindex("Checked "):].split()))

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--standalone", type=Path, help="save a checked single-file source")
    args = parser.parse_args()
    src = ordered()
    print(run("lake", "env", "lean", "--version").strip(), flush=True)
    run("lake", "build")
    print("Build passed.", flush=True)
    run("lake", "env", "lean", "Inspect.lean")
    print("Signature checks passed.", flush=True)
    with TemporaryDirectory(dir=ROOT) as tmp:
        temp = Path(tmp) / "ChenXiao261209791.lean"
        temp.write_text(single(src), encoding="utf-8", newline="\n")
        run("lake", "env", "lean", str(temp))
        if args.standalone:
            args.standalone.write_bytes(temp.read_bytes())
        print("Single-file check passed.", flush=True)
    index(src, run("lake", "env", "lean", "Audit.lean"))
