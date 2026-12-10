#!/usr/bin/env python3
"""Check pinned sources, module coverage and boundaries between libraries."""
from __future__ import annotations

import hashlib
import json
import re
from functools import lru_cache
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LAYERS = ("MathPhys", "Froehlich", "StrongCoupling", "ExcitationLowerBound")
MATHLIB = "9bac2d0692944a775113f7c130fd5e5b4608a854"
LIBRARY = "c7a84b00f9cc8d619672bd958e0d71cddfafb420"
TOOLCHAIN = "leanprover/lean4:v4.36.0-rc2"

# The source tree uses one import per command, including public imports.
IMPORT = re.compile(r"(?:(?:public|private|meta|all)\s+)*import\s+([\w.]+)")
FORBIDDEN = re.compile(r"\b(?:axiom|sorry|sorryAx|admit|unsafe)\b")
COMMENTS = re.compile(r'--[^\n]*|/\-|"(?:(?:\\.)|[^"\\])*"', re.S)
NESTING = re.compile(r"/-|-/")


def code(source: str) -> str:
    """Remove comment and string contents while retaining line positions."""
    chunks = []
    start = 0
    while (token := COMMENTS.search(source, start)):
        chunks.append(source[start:token.start()])
        end = token.end()
        if token.group() == "/-":
            depth = 1
            while depth:
                nested = NESTING.search(source, end)
                if not nested:
                    raise ValueError("Unclosed block comment")
                depth += 1 if nested.group() == "/-" else -1
                end = nested.end()
        chunks.append(" " + "\n" * source.count("\n", token.start(), end))
        start = end
    return "".join(chunks) + source[start:]


def require(condition, detail):
    if not condition:
        raise SystemExit(f"Source validation failed: {detail}")


def sources(layers=LAYERS):
    for layer in layers:
        root = ROOT / f"{layer}.lean"
        require(root.is_file() and (ROOT / layer).is_dir(), f"missing library {layer}")
        yield root
        yield from sorted((ROOT / layer).rglob("*.lean"))


def foundation():
    pins = json.loads((ROOT / "verification/library.json").read_text())
    require(pins["commit"] == LIBRARY, "unexpected PolaronLibrary revision")
    current = {p.relative_to(ROOT).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
               for p in sources(LAYERS[:2])}
    expected = pins["files"]
    changed = sorted(p for p in current.keys() | expected.keys()
                     if current.get(p) != expected.get(p))
    require(not changed, f"changed PolaronLibrary files: {changed}")
    require((ROOT / "lean-toolchain").read_text().strip() == TOOLCHAIN, "Lean toolchain")
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    revisions = [p["rev"] for p in manifest["packages"] if p["name"] == "mathlib"]
    require(revisions == [MATHLIB], "Mathlib revision in lake-manifest.json")
    require(f'rev = "{MATHLIB}"' in (ROOT / "lakefile.toml").read_text(),
            "Mathlib revision in lakefile.toml")
    print(f"Verified {len(current)} PolaronLibrary files at {LIBRARY}.")


def import_graph(layers=LAYERS):
    graph = {}
    for path in sources(layers):
        name = ".".join(path.relative_to(ROOT).with_suffix("").parts)
        require(name not in graph, f"duplicate module {name}")
        graph[name] = set()
        for number, raw in enumerate(code(path.read_text(encoding="utf-8")).splitlines(), 1):
            line = raw.strip()
            if match := IMPORT.fullmatch(line):
                graph[name].add(match[1])
            elif re.match(r"(?:(?:private|public|meta|all)\s+)*import\b", line):
                raise SystemExit(f"Unexpected import syntax in {name}, line {number}")
            elif match := FORBIDDEN.search(line):
                raise SystemExit(f"Forbidden token {match[0]} in {name}, line {number}")
    # Dependencies may point only to earlier libraries or the same library.
    for name, imports in graph.items():
        layer = name.split(".")[0]
        for dep in imports:
            dest = dep.split(".")[0]
            if dest in {"Mathlib", "Init", "Std", "Lean", "Batteries", "Qq", "Aesop"}:
                continue
            require(dep in graph, f"unknown module {dep} imported by {name}")
            require(layers.index(dest) <= layers.index(layer), f"{name} imports {dep}")
    return graph


def check():
    foundation()
    graph = import_graph()

    @lru_cache(None)
    def closure(name):
        return frozenset({name}).union(*(closure(dep) for dep in graph.get(name, ())))

    # Keep the classical analysis and quantum tools usable separately.
    boundaries = {
        "StrongCoupling.Analysis.": ("StrongCoupling.Classical",),
        "StrongCoupling.Fock.": ("StrongCoupling.Classical", "StrongCoupling.Bogoliubov"),
        "StrongCoupling.Localization": ("StrongCoupling.Classical", "StrongCoupling.Bogoliubov"),
        "StrongCoupling.Bogoliubov": ("StrongCoupling.Localization", "StrongCoupling.Hamiltonian"),
        "StrongCoupling.Classical": ("Froehlich", "MathPhys.QFT", "StrongCoupling.Hamiltonian",
                                     "StrongCoupling.Fock", "StrongCoupling.Bogoliubov",
                                     "StrongCoupling.Spatial", "StrongCoupling.Localization"),
    }
    for name in graph:
        layer = name.split(".")[0]
        require(name in closure(layer), f"{name} is missing from the imports of {layer}")
        for prefix, forbidden in boundaries.items():
            if name.startswith(prefix):
                invalid = sorted(dep for dep in closure(name) if dep.startswith(forbidden))
                require(not invalid, f"{name} depends on {invalid[:3]}")
    print(f"Checked the import graph of all {len(graph)} modules in {len(LAYERS)} libraries.")
    return sorted(graph)


if __name__ == "__main__":
    check()
