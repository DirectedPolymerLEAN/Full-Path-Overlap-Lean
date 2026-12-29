"""Check a trusted, already built, pinned pair. Use Python 3.9 or later from this project."""
import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

PROJECT = 'Full-Path-Overlap-Lean'
LIB = "DirectedPolymer-SHF-KPZ-Lean"
PAPER = "Full-Path-Overlap-Lean"
LOCKS = {
    "DirectedPolymer-SHF-KPZ-Lean": {
        "lake-manifest.json": "90b958d179f44da570a6aaffb9644fa4c0c0b01407520771ee9bdbbbcbe0cf17",
        "lakefile.toml": "a387af846e0312e01813adbc68cc69b93021d757579fd63809eecd91669d3fb4",
        "lean-toolchain": "ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c",
        "checks/reader.json": "86a575333074e5633e74506f43378ee30174f9ea84884bd5947c402caae39d0e",
        "checks/sources.json": "652e40153bbf0681ec3a7cedf4cffeb6f14720759268b34e55d7376c56731b59",
        "checks/imports.json": "519080aee9588c9a937a0ad6d6ed5320f972f0a385a9e63a35d211270ec4cefb"
    },
    "Full-Path-Overlap-Lean": {
        "lake-manifest.json": "fa31f6385d457ecd1e3b448e3722836f103ef8348a1697e39692aba355a148a6",
        "lakefile.toml": "1df8c223a56df35df73f14725b1c98f877c7492b723c12f33a0dbc7b573fdf7b",
        "lean-toolchain": "ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c",
        "checks/reader.json": "614ba947eb5d7c34511bdd5c5d014c40f1a50d015c787c13211c3e59277a8fb3",
        "checks/sources.json": "34947cd660cb6fc9662df5445f7005ff61218bac6a3a46482f3fc6380a3cc1c3"
    }
}
ALLOWED = {"Classical.choice", "Quot.sound", "propext"}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def unique(pairs):
    result = dict(pairs)
    require(len(pairs) == len(result), "Duplicate JSON key")
    return result


def read_locked(base, project, name):
    file = base / name
    require(not file.is_symlink() and file.resolve().is_relative_to(base), "Unexpected file " + name)
    data = file.read_bytes()
    require(hashlib.sha256(data).hexdigest() == LOCKS[project][name], "Changed file " + str(file))
    return data


def load(base, project, name):
    return json.loads(read_locked(base, project, name), object_pairs_hook=unique)


def sources(base, project):
    manifest = load(base, project, "lake-manifest.json")
    require(manifest["name"] == ("directed_polymer" if project == LIB else "lean_practice"),
            "Unexpected Lake project")
    read_locked(base, project, "lakefile.toml")
    require(read_locked(base, project, "lean-toolchain").strip() == b"leanprover/lean4:v4.35.0",
            "Unexpected Lean toolchain")
    hashes = load(base, project, "checks/sources.json")
    require(len(hashes) == (2239 if project == LIB else 822), "Wrong source count")
    for path, expected in hashes.items():
        file = base / path
        require(file.resolve().is_relative_to(base) and not file.is_symlink()
                and hashlib.sha256(file.read_bytes()).hexdigest() == expected, "Changed " + path)
    return manifest


def inputs(base, checks=None):
    """Check the pinned Git dependency even if only the paper import is requested."""
    base = base.resolve()
    manifest = sources(base, PROJECT)
    library = base
    entries = {}
    if PROJECT == PAPER:
        deps = [p for p in manifest["packages"] if p["name"] == "directed_polymer"]
        require(len(deps) == 1 and deps[0]['type'] == 'git', 'Expected one Git library')
        dependency = deps[0]
        require(dependency['rev'] == '05857c6542b02a013c912e6abaa746d5c848e324' and
                dependency['url'] == 'https://github.com/DirectedPolymerLEAN/DirectedPolymer-SHF-KPZ-Lean.git', 'Wrong Git pin')
        library = (base / manifest['packagesDir'] / 'directed_polymer').resolve()
        require(library == base / '.lake/packages/directed_polymer', 'Unexpected library location')
        require(dependency['rev'] == dependency['inputRev'] and
                re.fullmatch(r'[0-9a-f]{40}', dependency['rev']), 'Expected an immutable library revision')
        require((library / '.git').is_dir() and
                subprocess.check_output(['git', '-C', str(library), 'rev-parse', 'HEAD'],
                                        encoding='utf-8').strip() == dependency['rev'],
                'Wrong library revision')
        sources(library, LIB)
        entries = load(base, PAPER, "checks/reader.json")
        require(len(entries) == 201 and {e["import"] for e in entries.values()} == {"PathOverlap"},
                "Wrong companion inventory")
        if checks is None:
            return entries, {}
        require(checks.resolve() == (library / "checks").resolve(), "Wrong library checks directory")
    else:
        require(checks is None, "The library does not require companion checks")
    more = load(library, LIB, "checks/reader.json")
    routes = load(library, LIB, "checks/imports.json")
    require(len(more) == 518 and not set(entries).intersection(more), "Wrong or overlapping inventory")
    require(len(routes) == 194 and sum(map(len, routes.values())) == 1051
            and set().union(*map(set, routes.values())) == set(more), "Unexpected reader imports")
    for name, row in more.items():
        require(name in routes[row["import"]], "Missing recommendation for " + name)
    for route, names in routes.items():
        require(names and len(names) == len(set(names)), "Duplicate or empty route " + route)
    entries.update(more)
    return entries, routes


def probe(modules, names, module):
    lines = (["module"] if module else []) + ["import " + m for m in modules]
    for n in sorted(names):
        lines.extend(["#check " + n, "#print axioms " + n])
    return "\n".join(lines) + "\n"


def plans(entries, routes, module=False, paper_first=False, separate=False):
    joint = PROJECT == PAPER and bool(routes)
    require(not paper_first or joint, "--paper-first needs both projects")
    if separate:
        require(PROJECT == LIB and module, "--each-import requires --module in the library")
        for m, names in sorted(routes.items()):
            subset = {n: entries[n] for n in names}
            yield [m], subset, probe([m], subset, True)
        return
    if joint:
        mods = sorted(routes, reverse=paper_first)
        mods = ["PathOverlap"] + mods if paper_first else mods + ["PathOverlap"]
    elif PROJECT == PAPER:
        mods = ["PathOverlap"]
    else:
        mods = sorted(routes, reverse=not module)
    yield mods, entries, probe(mods, entries, module)


def check_output(text, entries):
    require(not re.search(r"(?m)(?:^error:|: error:|declaration uses .sorry.)", text), "Lean error")
    reports = re.findall(r"'([^'\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", text)
    require(Counter(n for n, _ in reports) == Counter(list(entries)), "Missing, duplicate or unexpected axiom output")
    for name, body in reports:
        got = sorted(a.strip() for a in body.split(",") if a.strip())
        require(got == entries[name]["axioms"] and set(got) <= ALLOWED, "Axioms differ for " + name)


def run_lean(text):
    env = {k:v for k,v in os.environ.items() if not k.startswith(("LAKE_", "LEAN_"))}
    env.update(LEAN_NUM_THREADS="1", GIT_TERMINAL_PROMPT="0", GIT_ALLOW_PROTOCOL="file")
    with tempfile.TemporaryDirectory(prefix="CheckImports") as tmp:
        path = Path(tmp) / "CheckImports.lean"
        path.write_bytes(text.encode("utf-8"))
        cmd = ["lake", "--no-cache", "--no-build", "env", "lean", "-j1", "-DautoImplicit=false", str(path)]
        job = subprocess.run(cmd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding="utf-8")
        if job.returncode:
            raise SystemExit(job.stdout[-1800:] or "Lean failed")
        return job.stdout


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--module", action="store_true", help="Begin the test with module")
    parser.add_argument("--check-inputs", action="store_true", help="Verify the source hashes and test plan without running Lean")
    if PROJECT == PAPER:
        parser.add_argument("--library-checks", type=Path, help="Also check the pinned library")
        parser.add_argument("--paper-first", action="store_true", help="Import PathOverlap first in the combined check")
    else:
        parser.add_argument("--each-import", action="store_true", help="With --module, run 194 separate Lean tests")
    opts = parser.parse_args()
    base = Path.cwd().resolve()
    require(base == Path(__file__).resolve().parent.parent, "Run from this project root")
    entries, routes = inputs(base, getattr(opts, "library_checks", None))
    count = pairs = 0
    for mods, subset, text in plans(entries, routes, opts.module, getattr(opts, "paper_first", False),
                                    getattr(opts, "each_import", False)):
        if not opts.check_inputs:
            check_output(run_lean(text), subset)
        count += 1
        pairs += len(subset)
    print(len(entries), "names,", count, "tests,", pairs, "name checks.")
    print("Inputs verified. Lean was not run." if opts.check_inputs else "Lean read all names. The recorded axiom sets match.")


if __name__ == "__main__":
    main()
