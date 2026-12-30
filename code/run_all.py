#!/usr/bin/env python3
"""Canonical entrypoint for paper-check --full replay."""
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import verify_nodal_line  # noqa: E402

if __name__ == "__main__":
    verify_nodal_line.main()
