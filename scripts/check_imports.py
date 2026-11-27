"""Check that both audited entry points import every proof module in their package."""

from pathlib import Path
import re
import sys

root = Path(__file__).resolve().parents[1]
for directory, namespace in [(root, "Bootstrap"), (root / "paper", "Paper")]:
    sources = {
        ".".join(path.relative_to(directory).with_suffix("").parts)
        for path in (directory / namespace).rglob("*.lean")
    }
    entry = directory / f"{namespace}.lean"
    imports = set(re.findall(rf"^import ({namespace}\.[\w.]+)$", entry.read_text(), re.M))
    for name in sorted(sources - imports):
        print(f"Missing import in {entry.name}: {name}", file=sys.stderr)
    for name in sorted(imports - sources):
        print(f"Missing source for import: {name}", file=sys.stderr)
    if sources != imports or not sources:
        sys.exit(1)
    print(f"All {len(sources)} proof modules are imported by {entry.name}")
