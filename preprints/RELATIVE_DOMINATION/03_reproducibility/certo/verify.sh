#!/bin/sh
set -eu
cd "$(dirname "$0")"
certo verify reception.json --spec reception.py --oneline
