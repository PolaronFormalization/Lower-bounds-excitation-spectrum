#!/usr/bin/env python3
"""Export a selection of StrongCoupling modules and their local imports."""
from pathlib import Path
import argparse
import json
import shutil

from check_sources import ROOT, foundation, import_graph


def export(dest, entries):
    foundation()
    layers = ('MathPhys', 'Froehlich', 'StrongCoupling')
    modules = import_graph(layers)
    for m in entries:
        if m not in modules or m.split('.')[0] != 'StrongCoupling':
            raise SystemExit(f'Unknown StrongCoupling entry point: {m}')
    selected = set()
    pending = list(entries)
    while pending:
        m = pending.pop()
        if m in selected:
            continue
        selected.add(m)
        for dep in modules[m]:
            if dep in modules:
                pending.append(dep)
    if dest.exists() or dest.is_symlink():
        raise SystemExit(f'Choose a new directory. Already exists: {dest}')
    dest.mkdir(parents=True)
    for m in sorted(selected):
        path = Path(*m.split('.')).with_suffix('.lean')
        (dest/path).parent.mkdir(exist_ok=True, parents=True)
        shutil.copyfile(ROOT/path, dest/path)
    if 'StrongCoupling' not in selected:
        modern = all((ROOT/Path(*m.split('.')).with_suffix('.lean')).read_text().startswith('module\n')
                     for m in entries)
        preamble, command = ('module\n\n', 'public import') if modern else ('', 'import')
        imports = ''.join(f'{command} {m}\n' for m in sorted(set(entries)))
        (dest/'StrongCoupling.lean').write_text(preamble+imports)

    # Retain the toolchain, exact external revisions and Lean options.
    for name in ['LICENSE', 'lean-toolchain']:
        shutil.copyfile(ROOT/name, dest/name)
    for name in ['lake-manifest.json', 'lakefile.toml']:
        content = (ROOT/name).read_text().replace('"ExcitationSpectrum"', '"StrongCouplingLibrary"')
        if name == 'lakefile.toml':
            header, *libs = content.split('[[lean_lib]]')
            lines = header.splitlines(keepends=True)
            content = ''.join('defaultTargets = ["StrongCoupling"]\n' if line.startswith('defaultTargets')
                              else line for line in lines)
            for lib in libs:
                if any(f'name = "{layer}"' in lib and (dest/layer).is_dir() for layer in layers):
                    content += '[[lean_lib]]' + lib
        (dest/name).write_text(content)
    (dest/'.gitignore').write_text('.lake/\n')
    pin = json.loads((ROOT/'verification/library.json').read_text())
    (dest/'README.md').write_text(
        '# Strong-coupling theory\n\nBuild with `lake exe cache get` and `lake build`. '
        'Import `StrongCoupling` or an individual entry point.\n\n'
        + ''.join(f'* `{m}`\n' for m in sorted(set(entries)))
        + f'\nSource modules from [PolaronLibrary]({pin["source"]}) are pinned at `{pin["commit"]}`.\n')
    print('Exported', len(selected), 'source modules to', dest)
    for layer in layers:
        print(layer, sum(m.split('.')[0] == layer for m in selected))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('destination', type=Path, help='a new directory')
    parser.add_argument('modules', nargs='*', default=['StrongCoupling.Classical'])
    args = parser.parse_args()
    export(args.destination, args.modules)
