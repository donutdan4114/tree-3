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
         "ResearchPackages.md", "Single.md", "Ranks.md", "DSkeleton.md",
         "Guard.md", "AfterD.md", "Payload.md", "Forced.md", "FanGuard.md",
         "Decomposition.md", "Layered.md", "Phases.md", "TwoCoordinates.md",
         "HighFan.md", "Safe.md", "SafeBoost.md", "T5.md", "T5Ideas.md",
         "PhaseBounds.md", "Fifth.md", "BoostNext.md", "ExtraCap.md",
         "SixClass.md", "Seven.md", "Interval.md", "DiagonalNext.md",
         "OpeningShift.md", "Inversion.md", "Hyper.md", "Eight.md", "Pure.md",
         "Nine.md", "Ceiling.md", "Ten.md", "Repeated.md", "Eleven.md", "Twelve.md",
         "WeakOpening.md", "Trio.md", "Fusion.md", "Refinement.md", "Comparison.md",
         "BinaryDelay.md", "DegreeDelay.md", "OneArm.md", "Balance.md", "StarOpening.md", "AfterStars.md",
         "Thirteen.md", "Shift.md", "SecondStar.md", "SecondUpper.md", "CubeDelay.md", "JointDelay.md", "TwoRows.md", "Elongated.md", "ThirdStar.md", "FreeTargets.md", "TupleCounters.md", "MarkedBlock.md", "MiddlePairs.md", "Rays.md", "FiveUpper.md", "NarrowRays.md", "PairThreshold.md", "OneCover.md", "FourthStar.md", "FifthStar.md", "FivePair.md", "StrictSeeds.md", "InsideOpening.md", "InsideFive.md", "FanCut.md", "AfterSpike.md", "Delay.md", "Sector.md", "Terminal.md",
         "Graft.md", "GraftVectors.md", "NestBound.md", "Prefix.md", "ThreeTests.md", "Fourth.md", "Shadow.md", "Macaulay.md", "Lookahead.md", "Fresh.md", "Second.md", "Probes.md", "Counting.md", "Normalize.md", "PRIOR_ART.md"]


def heading_ids(path):
    """Simple GitHub heading forms referenced by the index."""
    titles = re.findall(r"^#+ +(.+)$", path.read_text(), re.M)
    return {re.sub(r"[^\w -]", "", title.lower()).replace(" ", "-") for title in titles}


def routes():
    """Catch lost entries, duplicated identifiers, and missing evidence."""
    note = (ROOT / "RESEARCH.md").read_text()
    sections = {"E": 14, "O": 228, "L": 70, "U": 51, "P": 12}
    existing = {f"{k}{n}" for k, last in sections.items() for n in range(1, last + 1)}
    found = set()
    section = None
    for line in note.splitlines():
        if line.startswith("## "):
            section = line[3:4]
        if not re.match(r"^\| [A-Z]\d+ \|", line):
            continue
        _, key, result, evidence, _ = (part.strip() for part in line.split("|"))
        if key in found or not key.startswith(section):
            raise SystemExit(f"Duplicate or misplaced entry {key}")
        if not result or not evidence or "](" not in line:
            raise SystemExit(f"Missing result or evidence for {key}")
        found.add(key)
    if existing - found:
        raise SystemExit(f"Missing research entries {sorted(existing - found)}")
    print(f"Checked {len(found)} research entries.", flush=True)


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
    routes()
    links()
    for name in ["profile_experiment", "automata_experiment", "packages_experiment",
                 "d_skeleton", "after_d", "d_payload", "tuple_words", "row_shift",
                 "ninth", "complex_ninth", "ninth_replay", "tenth",
                 "weak_openings", "suffix_examples", "two_moves", "opening_probes",
                 "third_probe", "fourth_fan", "rank_code", "after_stars", "star_queries", "short_list", "compressed",
                 "middle_pairs", "arm_deficit", "five_upper", "pair_threshold", "one_cover", "fourth_star", "fifth_star", "five_pair", "strict_seeds", "inside_opening", "inside_five", "nested_letters", "after_spike", "delay", "sector", "terminal"]:
        program = ROOT / "tools" / f"{name}.py"
        print(f"Running {program.name}", flush=True)
        subprocess.run([sys.executable, "-B", str(program)], cwd=ROOT, check=True)
    for number in ("eight", "nine", "ten", "eleven", "twelve"):
        program = ROOT / "tools" / f"draw_{number}.py"
        diagram = ROOT / "paper" / f"{number}.svg"
        drawing = subprocess.check_output([sys.executable, "-B", str(program)], cwd=ROOT)
        if drawing != diagram.read_bytes():
            raise SystemExit(f"Regenerate {diagram.name} with {program.name}")
    print("All five opening diagrams match the checked trees.")
    print("Research checks passed. These are finite tests.")


if __name__ == "__main__":
    main()
