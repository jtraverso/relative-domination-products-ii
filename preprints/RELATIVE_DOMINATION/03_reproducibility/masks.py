"""Compare the two lists in Corollary 11 with the Lean definitions."""
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
M = ROOT / "01_manuscript/relative_domination_en"
LEAN = ROOT / "05_formalization/lean"
MARKER = "For nine rows use the following real and exterior masks, respectively."

def read(p):
    return p.read_text(encoding="utf-8")

def numbers(x):
    return tuple(int(n.strip()) for n in x.split(","))

def printed(text):
    data = " ".join(text.split())
    if data.count(MARKER) != 1:
        raise ValueError("Corollary 11 heading missing or repeated")
    after = data.split(MARKER)[1].split("The real incidence",1)[0]
    if len(after)>300:
        raise ValueError("Corollary 11 end marker missing")
    masks = tuple(numbers(q) for q in re.findall(r"\(([\d,\s]+)\)", after))
    if tuple(map(len,masks)) != (9,4):
        raise ValueError("Expected nine real and four exterior masks")
    return masks

def compare(text, reference, name):
    found = printed(text)
    if found != reference:
        raise ValueError(f"Corollary 11 in {name} disagrees with Lean. Found {found}, expected {reference}")
    return found

def check_masks(pdf=False):
    real = re.search(r"^def real := \[([0-9, ]+)\]", read(LEAN/"Relative/FourWords.lean"), re.M)
    exterior = re.search(r"def example4 [^\n]+:=\s*\(\[([0-9, ]+)\] : List ℕ\)",read(LEAN/"Separation.lean"))
    if real is None or exterior is None:
        raise ValueError("Check the definitions of Four.real and Four.example4")
    reference = numbers(real[1]), numbers(exterior[1])
    for ext in (".tex",".md"):
        a,b = compare(read(M.with_suffix(ext)),reference,ext)
    if pdf:
        out = subprocess.check_output(["pdftotext","-layout","-enc","UTF-8",str(M.with_suffix(".pdf")),"-"])
        compare(out.decode("utf-8"),reference,"PDF")
    tex = read(M.with_suffix(".tex"))
    if tex.count("132,256)") != 1:
        raise ValueError("Expected a unique terminal real mask in Corollary 11")
    try:
        compare(tex.replace("132,256)","132,258)"),reference,"negative control")
    except ValueError as e:
        if "disagrees with Lean" not in str(e):
            raise
    else:
        raise ValueError("Regression test failed to detect 258")
    print("PASS Corollary 11 real and exterior masks, TeX, Markdown," +
          (" PDF," if pdf else "") + " and Lean. Rejected 258.")
    return a+b

if __name__=="__main__":
    check_masks("--pdf" in sys.argv)
