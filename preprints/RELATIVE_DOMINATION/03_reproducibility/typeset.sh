#!/bin/sh
set -eu
cd "$(dirname "$0")"
python3 -B render.py
python3 -B companions.py
python3 -B render_figure.py
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
for file in ../01_manuscript/*.tex ../05_formalization/*.tex
do
    for run in 1 2
    do
        xelatex -no-shell-escape -halt-on-error -interaction=nonstopmode -output-directory="$tmp" "$file"
    done
    cp "$tmp/$(basename "${file%.tex}.pdf")" "${file%.tex}.pdf"
done
