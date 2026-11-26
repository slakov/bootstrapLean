"""Check that every proof module participates in the default build and axiom audit."""

from pathlib import Path
import re
import sys

root = Path(__file__).resolve().parents[1]
sources = {
    ".".join(path.relative_to(root).with_suffix("").parts)
    for path in (root / "Bootstrap").rglob("*.lean")
}
imports = set(
    re.findall(
        r"^import (Bootstrap\.[\w.]+)$",
        (root / "Bootstrap.lean").read_text(),
        flags=re.MULTILINE,
    )
)
for name in sorted(sources - imports):
    print(f"Missing import in Bootstrap.lean: {name}", file=sys.stderr)
for name in sorted(imports - sources):
    print(f"Missing source for import: {name}", file=sys.stderr)
if sources != imports or not sources:
    sys.exit(1)
print(f"All {len(sources)} proof modules are imported by Bootstrap.lean")
