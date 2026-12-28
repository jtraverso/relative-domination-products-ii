"""Render the GitHub reading copy from the English preprint. Standard library only."""
import re
from pathlib import Path
import sys

root = Path(__file__).resolve().parents[1]
src = root / "01_manuscript" / "relative_domination_en.tex"
tex = src.read_text(encoding="utf-8")
s = tex.split(r"\begin{abstract}",1)[1].split(r"\end{document}")[0]
title = re.search(r"\\title\{(.+)\}",tex)[1].replace(r"\\"," ")
version = re.search(r"\\date\{(.+)\}",tex)[1].replace(r"\enspace","")
links = " · ".join(f"[{name}]({url})" for url,name in re.findall(r"\\href\{([^}]+)\}\{([^}]+)\}",version))
series, version = version.split(r"\\[3pt]\href")[0].removeprefix(r"\small ").split(r"\\[3pt]")
md = f"""# {title}

**Juan Pablo Traverso Gianini · {version}**

*{series}*

Independent researcher, Santiago, Chile · [jtraverso@gmail.com](mailto:jtraverso@gmail.com) · [ORCID 0009-0003-6068-4096](https://orcid.org/0009-0003-6068-4096)

{links}

## Abstract
"""
s = s.replace(r"\end{abstract}","").replace(r"\noindent","").replace(r"\quad\textbf","· "+r"\textbf")
s = re.sub(r"\\Needspace\{[^}]+\}","",s)
labels = {"map": "2", "graphs": "1", "trees": "1"}
s = re.sub(r"\\begin\{figure\}.*?\\caption\{(.*?)\}\n\\label\{graphs\}.*?\\end\{figure\}",
           lambda m: "![Real graphs on eleven and eight rows](figures/real_profiles.png)\n\n**Figure 1.** " + m[1],
           s, flags=re.S)
def leaf_table(m):
    lines = re.findall(r"^([^&\n]+)& ([\d,]+) ", m[0], re.M)
    return ("**Table 1. Binary certificates for the nine-row reduction**\n\n"
            "| Test | Leaves |\n|---|---:|\n" +
            "\n".join(f"| {a.strip()} | {b} |" for a,b in lines))
s = re.sub(r"\\begin\{table\}\[htbp\].*?\\end\{table\}",leaf_table,s,count=1,flags=re.S)
auxiliary = 0
def aux(m):
    global auxiliary
    letter = "ABCD"[auxiliary]
    auxiliary += 1
    labels[m[2]] = letter
    return f"\n**Auxiliary Lemma {letter} ({m[1]}).** "
s = re.sub(r"\\begin\{auxlem\}\[([^]]+)\]\\label\{([^}]+)\}\n",aux,s)
s = s.replace(r"\end{auxlem}", "\n")
sec = sub = thm = eq = 0
def headings(m):
    global sec, sub
    level, star, title, key = m.groups()
    if star:
        return "## " + title
    if level == "section":
        sec += 1
        sub = 0
        n = str(sec)
    else:
        sub += 1
        n = f"{sec}.{sub}"
    if key:
        labels[key] = n
    return ("### " if sub else "## ") + n + (". " if not sub else " ") + title

s = re.sub(r"\\(subsection|section)(\*?)\{([^}]+)\}(?:\\label\{([^}]+)\})?",headings,s)
def theorem(m):
    global thm
    thm += 1
    kind, name, key = m.groups()
    labels[key] = str(thm)
    word = {"cor":"Corollary","thm":"Theorem","lem":"Lemma"}[kind]
    return f"\n**{word} {thm} ({name}).** "
s = re.sub(r"\\begin\{(thm|lem|cor)\}\[([^]]+)\]\\label\{([^}]+)\}\n",theorem,s)
s = re.sub(r"\\end\{(?:thm|lem|cor)\}", "\n", s)
s = re.sub(r"\\begin\{proof\}(?:\[([^\]]+)\])?\n",lambda m: "\n*"+(m[1] or "Proof")+".* ",s)
s = s.replace(r"\end{proof}"," □\n")
def formula(m):
    global eq
    eq += 1
    labels[m[1]] = str(eq)
    return "\n$$\n"+m[2].strip()+r"\tag{"+str(eq)+"}\n$$\n"
s = re.sub(r"\\begin\{equation\}\\label\{([^}]+)\}(.+?)\\end\{equation\}",formula,s,flags=re.S)
s = s.replace(r"\[","\n$$").replace(r"\]","$$\n")
s = re.sub(r"\\(eqref|ref)\{([^}]+)\}",lambda m: "("+labels[m[2]]+")" if m[1]=="eqref" else labels[m[2]],s)
s = s.replace("~"," ").replace("A--C","A–C")
def items(m):
    lines=[]
    for n,v in enumerate(m[1].strip().split(r"\item ")[1:],1):
        lines.append(str(n)+". "+v.strip().replace("\n","\n   "))
    return "\n"+"\n".join(lines)+"\n"
s = re.sub(r"\\begin\{enumerate\}(.*?)\\end\{enumerate\}",items,s,flags=re.S)
tick = chr(96)
def table(m):
    t = "### Table 2. Correspondence between the sections and the Lean development\n\n| Section | Lean declarations |\n|---|---|\n"
    for sec,ns in re.findall(r"^(\d\..*?) & \\cert\{([^}]+)\}",m[1],re.M):
        t += "| "+sec+" | "+", ".join(tick+x+tick for x in ns.split(", "))+" |\n"
    return t
s = re.sub(r"\\begin\{table\}(.+?)\\end\{table\}",table,s,flags=re.S)
s = re.sub(r"\\begin\{thebibliography\}.*?\n","## References\n\n",s)
s = s.replace(r"\end{thebibliography}","")
refs = {k:str(i) for i,k in enumerate(re.findall(r"\\bibitem\{([^}]+)\}",s),1)}
s = re.sub(r"\\cite(?:\[([^\]]+)\])?\{([^}]+)\}",lambda m: "["+refs[m[2]]+(", "+m[1] if m[1] else "")+"]",s)
s = re.sub(r"\\bibitem\{([^}]+)\}",lambda m:"\n["+refs[m[1]]+"]",s)
s = re.sub(r"\\href\{([^}]+)\}\{([^}]+)\}",lambda m: "["+m[2]+"]("+m[1]+")",s)
for name, mark in [("textbf","**"),("emph","*"),("cert",tick)]:
    s = re.sub(r"\\"+name+r"\{([^}]+)\}",lambda m:mark+m[1].replace(r"\_","_")+mark,s)
for name, body in {"G":"Gamma","sq":"mathbin{\\square}","LL":"mathcal{L}","PP":"mathcal{P}","CC":"mathcal{C}","rk":"operatorname{rk}","setm":"setminus"}.items():
    s = re.sub(r"\\"+name+r"(?![a-zA-Z])",lambda m:"\\"+body,s)
s = re.sub(r"(?<=\d)--(?=\d)", "–", s)
s = re.sub(r" *\n +□","\n\n□",s)
s = re.sub(r"(?<!\$)\n\s*□"," □",s)
s = re.sub(r"(?m)^(## [^\n]+)\n(?=[^\n])",r"\1\n\n",s)
s = re.sub(r"[ \t]+\n","\n",s)
s = re.sub(r"\n{3,}","\n\n",md+s).strip()+"\n"
dest = src.with_suffix(".md")
if "--check" in sys.argv:
    if dest.read_text(encoding="utf-8") != s:
        raise SystemExit("Regenerate the Markdown reading copy")
else:
    dest.write_text(s, encoding="utf-8")
