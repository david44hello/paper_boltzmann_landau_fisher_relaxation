#!/usr/bin/env python3
# Copyright (C) Dave Goel 2026--now. See LICENSE.
"""Check the declarations in the claim map and report their kernel dependencies."""

import argparse
import csv
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REPORT = re.compile(
    r"^'([^'\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*$",
    re.MULTILINE,
)
FORBIDDEN = re.compile(
    r"\b(sorry|sorryAx|admit|unsafe|axiom|extern|native_decide|implemented_by|"
    r"csimp|debug\.skipKernelTC|Lean\.ofReduceBool|Lean\.trustCompiler)\b|\bdecide\s+\+native\b"
)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read_targets():
    with (ROOT / "CLAIM_MAP.tsv").open(encoding="utf-8") as stream:
        rows = list(csv.DictReader(stream, delimiter="\t"))
    mapping = {row["lean_declaration"]: index for index, row in enumerate(rows, 2)}
    require(rows and len(mapping) == len(rows), "empty map or repeated declaration")
    config = json.loads((ROOT / "comparator.json").read_text(encoding="utf-8"))
    targets = [row["lean_declaration"] for row in rows if row["comparator"] == "yes"]
    require(set(targets) == set(config["theorem_names"]), "comparator targets disagree")
    require(set(config["permitted_axioms"]) == ALLOWED, "unexpected axiom policy")
    probe = (ROOT / "PrintAxioms.lean").read_text(encoding="utf-8")
    names = re.findall(r"^#print axioms (\S+)$", probe, re.MULTILINE)
    require(names == list(mapping), "PrintAxioms and claim map disagree")
    return mapping, targets


def scan(targets):
    paths = list((ROOT / "Fisher").rglob("*.lean")) + list(ROOT.glob("*.lean"))
    require((ROOT / "RegistryChallenge.lean") in paths, "no challenge")
    for path in paths:
        source = path.read_text(encoding="utf-8")
        if path.name == "RegistryChallenge.lean":
            source, count = re.subn(r":= by sorry$", ":= by", source, flags=re.MULTILINE)
            require(count == len(targets), "unexpected number of challenge goals")
        problem = FORBIDDEN.search(source)
        require(problem is None, f"{path.name} contains a prohibited token {problem}")


def parse_report(text, mapping):
    found = {}
    for name, items in REPORT.findall(text):
        deps = set(items.split())
        deps = {dep.rstrip(",") for dep in deps}
        require(not deps - ALLOWED, f"{name} uses additional axioms {deps - ALLOWED}")
        require(name not in found, f"duplicate report for {name}")
        found[name] = sorted(deps)
    require(found.keys() == mapping.keys(), f"unmatched reports {found.keys() ^ mapping.keys()}")
    return found


def markdown(found, mapping):
    lines = [
        "# Kernel axiom audit", "",
        f"Lean reported dependencies for all {len(found)} declarations in the claim map.",
        "Mathematical hypotheses are part of the theorem statements. See the scope notes in "
        "[CLAIM_MAP.tsv](CLAIM_MAP.tsv).", "",
        "| Lean declaration | Claim map line | Kernel axioms |", "| --- | --- | --- |",
    ]
    for name, line in mapping.items():
        deps = ", ".join(f"«{dep}»" for dep in found[name]) or "none"
        lines.append(f"| «{name}» | {line} | {deps} |")
    return "\n".join(lines).replace("«", chr(96)).replace("»", chr(96)) + "\n"


def test():
    example = "'X' depends on axioms: [propext,\n Classical.choice, Quot.sound]\n"
    require(parse_report(example, {"X": 2})["X"] == sorted(ALLOWED), "valid example rejected")
    for bad in ("", example * 2, example.replace("propext", "extra")):
        try:
            parse_report(bad, {"X": 2})
        except ValueError:
            continue
        raise ValueError("invalid example accepted")
    print("Audit parser tests passed.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    for mode in ("test", "scan", "write"):
        modes.add_argument("--" + mode, action="store_true")
    args = parser.parse_args()
    if args.test:
        return test()
    mapping, targets = read_targets()
    scan(targets)
    if args.scan:
        print(f"Scanned sources for {len(mapping)} claims and {len(targets)} comparison targets.")
        return
    run = subprocess.run(["lake", "env", "lean", "PrintAxioms.lean"], cwd=ROOT,
                         stdout=subprocess.PIPE, text=True, encoding="utf-8")
    if run.returncode:
        print(run.stdout)
        run.check_returncode()
    report = markdown(parse_report(run.stdout, mapping), mapping)
    target = ROOT / "AUDIT.md"
    if args.write:
        target.write_text(report, encoding="utf-8")
    require(target.read_text(encoding="utf-8") == report, "AUDIT.md differs from Lean output")
    print(f"Checked {len(mapping)} declarations. Only the standard axioms occur.")


if __name__ == "__main__":
    main()
