"""Check the exact source inventory, pinned dependencies, theorem names and axiom lists."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
MODULES = set("Envelope Grid Minimax Shape Switch Modes Decision Polynomial Order OffGrid Audit".split())
THEOREMS = {"TerminalWindow."+s for s in """
sandwich grid_power at_two at_three at_four at_five
tends sharp_discrete greatest_lower numbers inside width_formula
cutoff_open achieved optimal minimax best_constant relative_gain
integer_error limit_error active_signs rounded reduce degree_six
degree_five earlier_rise crossing_unique normalized zero_test tau_spec
compare_last tau_order decreasing maxima ties wins
window_iff power_test rational_screen at_six rem_mono integer_order
exceptional_position off_power off_sample off_error extra_point continuum_lower cutoff_ten
""".split()}
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def integrity():
    rows = (ROOT / "SHA256SUMS").read_text(encoding="utf-8").splitlines()
    files = set()
    for line in rows:
        digest, rel = line.split("  ", 1)
        p = (ROOT / rel).resolve()
        require(ROOT in p.parents and rel not in files, f"unexpected entry {rel}")
        require(hashlib.sha256(p.read_bytes()).hexdigest() == digest, f"checksum mismatch for {rel}")
        files.add(rel)
    local = list((ROOT / "Window").rglob("*.lean"))
    require({p.stem for p in local} == MODULES and len(local)==len(MODULES), "module set")
    for p in local:
        require(p.relative_to(ROOT).as_posix() in files, "unlisted source")
        require(not re.search(r"\b(sorry|sorryAx|admit|axiom|unsafe|partial|native_decide|implemented_by)\b",
                              p.read_text(encoding="utf-8")), f"unsafe token in {p.name}")
    print(f"PASS: {len(files)} SHA-256 hashes, {len(MODULES)} Lean files", flush=True)


def audit():
    v = subprocess.check_output(["lean", "--version"], text=True)
    require("version 4.33.1," in v, v)
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    for dep in manifest["packages"]:
        source = ROOT / manifest["packagesDir"] / dep["name"]
        head = subprocess.check_output(["git", "-C", str(source), "rev-parse", "HEAD"], text=True)
        require(head.strip() == dep["rev"], f"unexpected revision of {dep['name']}")
        status = subprocess.check_output(["git", "--no-optional-locks", "-C", str(source), "status",
                                          "--porcelain", "--untracked-files=no"])
        require(not status, f"tracked changes in {dep['name']}")
    print(f"PASS: {len(manifest['packages'])} dependency revisions")
    source = (ROOT / "Window/Audit.lean").read_text(encoding="utf-8")
    require(len(re.findall(r"^example\b", source, re.M))==len(THEOREMS)+5, "literal examples")
    proc = subprocess.run(["lean", "-DwarningAsError=true", "-DautoImplicit=false",
                           "-DrelaxedAutoImplicit=false", "Window/Audit.lean"],
                          cwd=ROOT, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    sys.stdout.write(proc.stdout)
    proc.check_returncode()
    rows = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", proc.stdout)
    require(len(rows) == len(THEOREMS) and {n for n, _ in rows} == THEOREMS, "declaration set")
    for name, listing in rows:
        require({v.strip() for v in listing.split(",")} <= AXIOMS, f"unexpected axiom in {name}")
    print(f"PASS: {len(rows)} exact theorem contracts and axiom lists, five controls")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--integrity", action="store_true", help="check the archive before invoking Lake")
    if parser.parse_args().integrity:
        integrity()
    else:
        audit()
