"""Check the manuscript numbering and the line links in the reviewer index."""

from pathlib import Path
import re
import sys

root = Path(__file__).resolve().parents[1]
index = root / "docs" / "CORRESPONDENCE.md"
guide = index.read_text()
paper = root / "bootstrap-arxiv.tex"

# The manuscript numbers these four environments with one counter per section.
section = statement = 0
expected = []
for line_number, line in enumerate(paper.read_text().splitlines(), start=1):
    if line.startswith(r"\section{"):
        section += 1
        statement = 0
    if re.match(r"\\begin\{(?:theorem|lemma|corollary|proposition)\}", line):
        statement += 1
        expected.append((f"{section}.{statement}", str(line_number)))

rows = re.findall(r"^\| \[([\d.]+)\]\(\.\./bootstrap-arxiv\.tex#L(\d+)\)", guide, re.M)
errors = []
if not expected or rows != expected:
    errors.append(f"Manuscript numbering or links differ. Expected {expected}, found {rows}")

anchors = re.findall(r"\[([\w.']+)\]\(([^)]+\.lean)#L(\d+)\)", guide)
for label, target, number in anchors:
    path = index.parent / target
    lines = path.read_text().splitlines() if path.is_file() else []
    declaration = rf"\b(?:theorem|lemma|def)\s+{re.escape(label)}(?![\w'])"
    if not 1 <= int(number) <= len(lines) or not re.search(declaration, lines[int(number) - 1]):
        errors.append(f"Broken declaration link for {label} at {target}#L{number}")

if not anchors:
    errors.append("No Lean declarations linked from the index")
if errors:
    sys.exit("\n".join(errors))
print(f"Verified index links for {len(rows)} numbered statements and {len(anchors)} Lean declarations")
