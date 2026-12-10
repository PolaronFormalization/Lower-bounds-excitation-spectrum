#!/usr/bin/env python3
"""Build every module, audit every declaration, and record the checked sources.

Run ``python3 scripts/verify.py --clean`` for a fresh release verification.
Only this project's build outputs are removed; dependency caches are retained.
The report is written on both success and failure, so an old success report
cannot silently survive a failed new verification.
Run ``python3 scripts/verify.py --check-report`` to compare a successful record
with the current sources without rebuilding.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import statistics
import subprocess
import sys

from check_sources import LAYERS, ROOT, sources

REPORT = ROOT / "verification/result.json"
LOG = ROOT / "verification/build.log"


def now() -> str:
    return datetime.now(timezone.utc).isoformat(timespec="seconds")


def write_report(report: dict) -> None:
    temporary = REPORT.with_suffix(".tmp")
    temporary.write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n")
    temporary.replace(REPORT)


def frozen_library() -> dict:
    pin = json.loads((ROOT / "verification/library.json").read_text())
    return {"commit": pin["commit"], "source": pin["source"], "files": len(pin["files"])}


def input_paths() -> list[Path]:
    paths = list(sources()) + list((ROOT / "verification").rglob("*.lean")) + [ROOT / name for name in (
        "lean-toolchain", "lakefile.toml", "lake-manifest.json",
        "verification/library.json",
    )]
    paths.extend(p for p in (ROOT / "scripts").rglob("*")
                 if p.is_file() and p.suffix in (".py", ".sh"))
    paths.extend(p for p in (ROOT / ".github/workflows").glob("*")
                 if p.is_file() and p.suffix in (".yml", ".yaml"))
    return sorted(set(paths))


def hashes() -> dict[str, str]:
    return {p.relative_to(ROOT).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
            for p in input_paths()}


def output(*args: str, cwd: Path = ROOT) -> str:
    return subprocess.check_output(args, cwd=cwd, text=True, stderr=subprocess.STDOUT).strip()


def dependencies() -> list[dict]:
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    result = []
    for package in manifest["packages"]:
        path = ROOT / manifest["packagesDir"] / package["name"]
        actual = output("git", "rev-parse", "HEAD", cwd=path)
        dirty = output("git", "status", "--porcelain", "--untracked-files=no", cwd=path)
        if actual != package["rev"] or dirty:
            raise RuntimeError(f"Dependency {package['name']} differs from its pinned revision")
        result.append({"name": package["name"], "revision": actual, "url": package["url"]})
    return result


def git_revision() -> str | None:
    """Record the checked commit when this directory is itself a Git checkout."""
    try:
        if Path(output("git", "rev-parse", "--show-toplevel")).resolve() == ROOT:
            return output("git", "rev-parse", "HEAD")
    except (OSError, subprocess.CalledProcessError):
        pass
    return None


def check_report() -> int:
    """Detect stale records, including files added after a successful build."""
    try:
        report = json.loads(REPORT.read_text())
        if report.get("status") != "passed":
            raise RuntimeError("There is no successful verification record")
        expected = report.get("input_hashes")
        if not isinstance(expected, dict) or not expected:
            raise RuntimeError("The verification record has no source inventory")
        actual = hashes()
        changed = sorted(name for name in expected.keys() | actual.keys()
                         if expected.get(name) != actual.get(name))
        if changed:
            raise RuntimeError("Files differ from the verified snapshot: " + ", ".join(changed))
        if frozen_library() != report.get("frozen_library"):
            raise RuntimeError("The frozen-library snapshot differs from the verification record")
        if hashlib.sha256(LOG.read_bytes()).hexdigest() != report.get("build_log_sha256"):
            raise RuntimeError("The build log differs from the verification record")
    except (Exception, SystemExit) as error:
        print(f"Verification record does not match: {error}", file=sys.stderr)
        return 1
    print("The successful verification record matches all current Lean sources and build inputs.")
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--clean", action="store_true", help="rebuild every project module")
    mode.add_argument("--check-report", action="store_true",
                      help="compare the successful record with current sources without rebuilding")
    args = parser.parse_args()
    os.chdir(ROOT)
    if args.check_report:
        return check_report()
    REPORT.parent.mkdir(exist_ok=True)
    report = {
        "status": "running", "started_at_utc": now(),
        "command": "python3 scripts/verify.py" + (" --clean" if args.clean else ""),
        "clean_project_build": args.clean,
        "lean_build": "not_run", "main_statements": "not_run", "axiom_audit": "not_run",
        "hash_algorithm": "sha256",
    }
    write_report(report)
    LOG.write_text(f"Verification started: {report['started_at_utc']}\n", encoding="utf-8")
    try:
        before = hashes()
        report["input_hashes"] = before
        report["git_revision"] = git_revision()
        report["frozen_library"] = frozen_library()
        report["lean_toolchain"] = (ROOT / "lean-toolchain").read_text().strip()
        report["lean_version"] = output("lean", "--version")
        report["lean_commit"] = output("lean", "--githash")
        report["lake_version"] = output("lake", "--version")
        report["platform"] = platform.platform()
        expected = report["lean_toolchain"].rsplit(":", 1)[-1].removeprefix("v")
        if f"version {expected}," not in report["lean_version"]:
            raise RuntimeError("The active Lean version does not match lean-toolchain")
        report["dependencies"] = dependencies()
        if args.clean:
            build_path = ROOT / ".lake/build"
            if build_path.is_symlink() or build_path.parent.is_symlink():
                raise RuntimeError("Refusing to clean a project build directory that is a symbolic link")
            if build_path.exists():
                shutil.rmtree(build_path)
        audit_path = ROOT / ".lake/verification/audit.json"
        audit_path.parent.mkdir(parents=True, exist_ok=True)
        audit_path.unlink(missing_ok=True)
        report.update({"source_checks": "not_confirmed", "lean_build": "not_confirmed",
                       "main_statements": "not_confirmed", "axiom_audit": "not_confirmed"})
        with LOG.open("w", encoding="utf-8") as log:
            log.write(report["lean_version"] + "\n" + report["lake_version"] + "\n")
            log.write("Clean project build: " + str(args.clean) + "\n")
            log.flush()
            process = subprocess.Popen(["bash", "scripts/check.sh"], cwd=ROOT,
                                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
            assert process.stdout is not None
            for line in process.stdout:
                sys.stdout.write(line)
                sys.stdout.flush()
                log.write(line)
                log.flush()
            code = process.wait()
        if code:
            raise RuntimeError(f"Source checks, build, or axiom audit failed (exit {code}). See {LOG.name}")
        audit = json.loads(audit_path.read_text())
        if not isinstance(audit, dict) or audit.get("status") != "passed":
            raise RuntimeError("The axiom audit did not return a passing report")
        if (type(audit.get("declarations")) is not int or audit["declarations"] <= 0
                or not isinstance(audit.get("modules"), list)
                or any(not isinstance(module, str) for module in audit["modules"])
                or audit.get("source_modules") != len(audit["modules"])
                or audit.get("allowed_axioms") != ["propext", "Classical.choice", "Quot.sound"]):
            raise RuntimeError("The axiom audit returned a malformed report or an unexpected policy")
        if dependencies() != report["dependencies"]:
            raise RuntimeError("Dependency revisions changed during verification")
        if frozen_library() != report["frozen_library"]:
            raise RuntimeError("The frozen-library snapshot changed during verification")
        after = hashes()
        if before != after:
            changed = sorted(name for name in before.keys() | after.keys()
                             if before.get(name) != after.get(name))
            report["changed_during_verification"] = changed
            raise RuntimeError("Verification inputs changed during the build. Rerun on stable sources")
        paths = list(sources())
        modules = sorted(".".join(p.relative_to(ROOT).with_suffix("").parts) for p in paths)
        if sorted(audit["modules"]) != modules:
            raise RuntimeError("The audited modules do not match the current source modules")
        lengths = [len(p.read_text().splitlines()) for p in paths if p.parent != ROOT]
        report.update({
            "status": "passed", "source_checks": "passed", "lean_build": "passed",
            "main_statements": "passed", "sources_unchanged_during_verification": True,
            "axiom_audit": "passed", "declarations": audit["declarations"],
            "source_modules": len(paths), "allowed_axioms": audit["allowed_axioms"],
            "warning_policy": "Record build warnings and reject any warning in the verification programs",
            "warning_messages": sum(line.startswith("warning:") for line in LOG.read_text().splitlines()),
            "main_theorems": audit["main_theorems"],
            "required_proof_dependencies": audit["required_proof_dependencies"],
            "mathematical_files": len(lengths), "mathematical_lines": sum(lengths),
            "median_file_lines": statistics.median(lengths), "largest_file_lines": max(lengths),
            "module_counts": {layer: sum(p.parts[0] in (layer, layer + ".lean") for p in
                              (path.relative_to(ROOT) for path in paths))
                              for layer in LAYERS},
            "build_log_sha256": hashlib.sha256(LOG.read_bytes()).hexdigest(),
        })
    except (Exception, SystemExit) as error:
        report["status"] = "failed"
        report["error"] = str(error)
        with LOG.open("a", encoding="utf-8") as log:
            log.write(f"Verification failed: {error}\n")
        print(f"Verification failed: {error}", file=sys.stderr)
    report["finished_at_utc"] = now()
    write_report(report)
    if report["status"] == "passed":
        print(f"Verified {report['declarations']} declarations in {report['source_modules']} modules.")
        print("Checked both theorem statements and the pinned PolaronLibrary sources.")
        print("See verification/result.json and verification/build.log.")
        return 0
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
