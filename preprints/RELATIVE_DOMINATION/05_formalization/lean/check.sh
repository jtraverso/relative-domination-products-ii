#!/bin/sh
set -eu
cd "$(dirname "$0")"
lake exe cache get
lake env python3 -B audit.py --all
