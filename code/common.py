"""Shared entropy convention and certificate output utilities."""

import argparse
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PARTIES = "ABCD"
ZY = {
    "A": -2, "B": -2, "C": -1,
    "AB": 3, "AC": 3, "BC": 3,
    "AD": 1, "BD": 1, "CD": -1,
    "ABC": -4, "ABD": -1,
}
DUAL_ZY = {"".join(x for x in PARTIES if x not in s): c for s, c in ZY.items()}
TOTAL_CORRELATION = {"A": 1, "B": 1, "C": 1, "ABC": -1, "": -2}


def load_data(name):
    return json.loads((ROOT / "data" / name).read_text())


def output_argument(name, description):
    parser = argparse.ArgumentParser(description=description)
    parser.add_argument("--output", default=str(ROOT / "certificates" / name),
                        help="JSON output path, or '-' for standard output only")
    return parser


def write_certificate(result, destination):
    text = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if str(destination) != "-":
        path = Path(destination)
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)
    print(text, end="")


def subset_mask(subset):
    return sum(1 << PARTIES.index(letter) for letter in subset)
