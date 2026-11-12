#!/usr/bin/env python3
"""Run every exact certificate and regenerate the reproducibility record."""

import importlib
import json
import sys
from pathlib import Path

from common import ROOT, output_argument, write_certificate

JOBS = [
    ("check_identities", "identities.json"),
    ("certify_six_branch", "six_branch.json"),
    ("certify_dual_family", "dual_family.json"),
    ("certify_classical_dual", "classical_dual.json"),
    ("certify_type_class", "type_class.json"),
    ("certify_five_qubit", "five_qubit.json"),
    ("certify_pure_family", "pure_family.json"),
    ("certify_dephasing", "dephasing.json"),
    ("certify_sharp_threshold", "sharp_threshold.json"),
]


def main():
    parser = output_argument("validation.json", __doc__)
    parser.add_argument("--certificate-dir", default=str(ROOT / "certificates"),
                        help="Directory for the individual JSON certificates")
    args = parser.parse_args()
    destination = Path(args.certificate_dir)
    destination.mkdir(parents=True, exist_ok=True)
    checks = []
    for module_name, filename in JOBS:
        module = importlib.import_module(module_name)
        result = module.certify()
        (destination / filename).write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
        checks.append({"program": module_name + ".py", "certificate": filename, "passed": True})
        print("PASS " + module_name, file=sys.stderr)
    write_certificate({"checks": checks, "all_checks_passed": True}, args.output)


if __name__ == "__main__":
    main()
