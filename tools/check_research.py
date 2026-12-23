#!/usr/bin/env python3
"""Check the research index and rerun the exploratory programs.

These tests are separate from verify.sh. They exercise finite cases, not
the unbounded claims proposed in the accompanying research notes.
"""
from pathlib import Path
import re
import subprocess
import sys
from urllib.parse import unquote, urlsplit

ROOT = Path(__file__).resolve().parents[1]
NOTES = ["RESEARCH.md", "AGENTS.md", "README.md", "PROGRESS.md", "Joint.md",
         "Opening.md", "WOpening.md", "WCompare.md", "Results.md",
         "ResearchProfiles.md", "ResearchAutomata.md", "ResearchChains.md",
         "ResearchPackages.md", "Single.md", "Ranks.md", "DSkeleton.md"]


def heading_ids(path):
    """Simple GitHub heading forms referenced by the index."""
    titles = re.findall(r"^#+ +(.+)$", path.read_text(), re.M)
    return {re.sub(r"[^\w -]", "", title.lower()).replace(" ", "-") for title in titles}


def links():
    failures = []
    total = 0
    for name in NOTES:
        note = ROOT / name
        for target in re.findall(r"\]\(([^)\s]+)\)", note.read_text()):
            link = urlsplit(target)
            if link.scheme or link.netloc:
                continue
            total += 1
            path = note.parent / unquote(link.path) if link.path else note
            if not path.exists() or (link.fragment and
                    (path.suffix != ".md" or unquote(link.fragment) not in heading_ids(path))):
                failures.append(f"{name} -> {target}")
    if failures:
        raise SystemExit("Broken local links\n" + "\n".join(failures))
    print(f"Checked {total} local links in {len(NOTES)} files.", flush=True)


def main():
    if not __debug__:
        raise SystemExit("Run without -O so the experiments can use assertions.")
    links()
    for name in ["profile", "automata", "packages"]:
        program = ROOT / "tools" / f"{name}_experiment.py"
        print(f"Running {program.name}", flush=True)
        subprocess.run([sys.executable, "-B", str(program)], cwd=ROOT, check=True)
    subprocess.run([sys.executable, "-B", str(ROOT / "tools/d_skeleton.py")], cwd=ROOT, check=True)
    print("Research checks passed. These are finite tests.")


if __name__ == "__main__":
    main()
