"""Check the reading copy against the audited names and literal witnesses."""
import re
import subprocess
import sys
from pathlib import Path

root = Path(__file__).resolve().parents[1]
repo = root / "05_formalization"
doc = root / "01_manuscript" / "relative_domination_en.tex"
guide = root / "02_validation" / "MANUSCRIPT-COVERAGE.md"
tex = doc.read_text(encoding="utf-8")
companion = guide.read_text(encoding="utf-8")
audit = (repo / "lean/AUDIT.txt").read_text(encoding="utf-8")


def require(ok, why):
    if not ok:
        raise SystemExit("FAIL " + str(why))


subprocess.run([sys.executable, "-B", str(Path(__file__).with_name("render.py")),
                "--check"], check=True)
require(doc.with_suffix(".pdf").read_bytes().startswith(b"%PDF-"), "PDF")
for path in (guide, doc.with_suffix(".md")):
    for link in re.findall(r"\]\(([^)]+)\)", path.read_text(encoding="utf-8")):
        if link.startswith(("https://", "mailto:", "#")):
            continue
        require((path.parent / link.split("#")[0]).is_file(), link)
print("PASS reading copy and local file links")
bib = re.findall(r"\\bibitem\{([^}]+)\}", tex)
cites = re.findall(r"\\cite(?:\[[^\]]+\])?\{([^}]+)\}", tex)
require(set(bib) == {k.strip() for c in cites for k in c.split(",")} and len(bib) == 13, bib)
print("PASS all thirteen bibliography keys cited and resolved")
names = re.findall(r"^'([^']+)' (?:depends on axioms: \[.*?\]|does not depend on any axioms)$", audit, re.M)
require(len(set(names)) == len(names) == 2258 and
        audit.rstrip().endswith("PASS 280 modules, 2258 theorem axiom checks"), "combined audit")
axioms = {s.strip() for a in re.findall(r"depends on axioms: \[([^\]]*)\]", audit)
          for s in a.split(",")}
require(axioms == {"propext", "Classical.choice", "Quot.sound"}, axioms)
print("PASS recorded Lean audit with 2,258 distinct theorem queries in 280 modules")
kinds = {"thm": "Theorem", "lem": "Lemma", "cor": "Corollary"}
statements = re.findall(r"\\begin\{(thm|lem|cor)\}\[", tex)
rows = re.findall(r"^\| (Theorem|Lemma|Corollary) (\d+) \| [^|]+ \| ([^|]+) \|$", companion, re.M)
require(len(rows) == len(statements) == 11, "result count")
require([(k, int(i)) for k, i, _ in rows] ==
        [(kinds[k], i) for i, k in enumerate(statements, 1)], "result order")
table = re.findall(r"^(\d)\. [^&\n]+& \\cert\{([^}]+)\}", tex, re.M)
require([int(i) for i, _ in table] == list(range(1, 9)), "section map")
refs = {"Relative." + item.strip() for row in rows + table for item in row[-1].split(",")}
aux = re.findall(r"^\| Auxiliary Lemma ([A-D]) \| [^|]+ \| ([^|]+) \|$", companion, re.M)
require([k for k,_ in aux] == list("ABCD") and tex.count(r"\begin{auxlem}") == 4,
        "auxiliary lemmas")
proofs = re.findall(r"^\| (?:Forced suppliers|Pure columns|Exterior service|Cost-three group) \| [^|]+ \| ([^|]+) \|$", companion, re.M)
require(len(proofs) == 4, "final matrix checks")
trees = re.findall(r"^\| [^|]+ \| (PaperII\.\w+Leaves) \| ([^|]+) \|$", companion, re.M)
source = (repo / "lean/PaperII.lean").read_text(encoding="utf-8")
sizes = dict(re.findall(r"theorem (\w+Leaves) : .*? = (\d+) := by decide \+kernel", source))
printed = re.findall(r"^[^&\n]+& ([\d,]+) ", tex.split(r"\label{trees}")[1].split(r"\end{table}")[0], re.M)
require(len(trees) == len(sizes) == len(printed) == 7 and
        [s.replace(",", "") for s in printed] == [sizes[k[8:]] for k,_ in trees], "tree sizes")
for group in [*(v for _,v in aux), *proofs, *(k+","+v for k,v in trees)]:
    refs.update("Relative." + v.strip() for v in group.split(","))
require(r"\cert{" not in tex.split(r"\begin{document}")[1].split(r"\section*{Formal verification}")[0],
        "implementation name in the main text")
require(refs <= set(names), sorted(refs - set(names)))
print(f"PASS 11 numbered results, 4 auxiliary lemmas, 7 tree sizes, 8 section entries, {len(refs)} distinct audited declarations")
drawings = re.findall(r"\\foreach \\i/\\j in \{([^}]+)\}", tex)
graphs = re.findall(r"joins \[([^\]]+)\] i.val j.val", source)
require(len(drawings) == len(graphs) == 2, "figure count")
for image, graph in zip(drawings, graphs):
    shown = sorted(re.findall(r"(\d+)/(\d+)", image))
    expected = sorted(re.findall(r"\((\d+),(\d+)\)", graph))
    require(shown == expected, "edges in Figure 1")
print("PASS both TikZ edge lists agree with the kernel-checked drawings")
source = (repo / "lean/Relative/ReceptionWords.lean").read_text(encoding="utf-8")
for key, marker in [("tests", "adding the weights of equal entries."),
                    ("dual", "For the upper bound take the following thirteen")]:
    raw = source.split("def " + key + " ", 1)[1].split(":= [", 1)[1].split("][j.val]", 1)[0]
    display = tex.split(marker, 1)[1].split(r"\begin{gathered}", 1)[1].split(r"\end{gathered}", 1)[0]
    require(re.sub(r"[^0-9,{}]", "", raw) == re.sub(r"[^0-9,{}]", "", display), key)
print("PASS 39 primal entries and 13 dual selections match Lean in order and multiplicity")
print("Internal consistency only. Read the statements against Lean for semantic review.")

probes = "import PaperII\n" + "".join("#check "+n+"\n" for n in sorted(refs))
probe = root / "02_validation" / "lean" / "signatures.lean"
if "--write" in sys.argv:
    probe.write_text(probes,encoding="utf-8")
require(probe.read_text(encoding="utf-8") == probes,"signature inventory")
section = tex.split(r"\subsection{Paying for the displays}")[1].split(r"\section{Eleven")[0]
require(not re.search(r"[IDK]_[vu]\b",section) and section.count(r"\Phi_v")==3 and
        section.count(r"\Phi_u")==1, "retained colors")
require("A projection using neighboring columns" in tex and "T_v" in tex, "terminology")
print("PASS signature inventory and notation")
masks = (repo/"lean/Relative/FreeCheck.lean").read_text(encoding="utf-8").split("def maxima : List ℕ := [",1)[1].split("]",1)[0]
listed = tex.split("Every profile passing this rank test",1)[1].split(r"\begin{gathered}",1)[1].split(r"\end{gathered}",1)[0]
require(re.findall(r"\d+",masks) == re.findall(r"\d+",listed) and len(masks.split(","))==19, "upper masks")
signatures = probe.with_suffix(".txt").read_text(encoding="utf-8")
actual = re.findall(r"^(Relative\.[\w.]+?)(?:\.\{[^}]*\})?(?=[ :]|$)", signatures,re.M)
require(sorted(refs) == actual and "error:" not in signatures, "recorded Lean signatures")
print("PASS all 19 upper masks and all recorded signatures")
