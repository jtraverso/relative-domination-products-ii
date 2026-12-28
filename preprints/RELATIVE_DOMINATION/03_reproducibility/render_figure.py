"""Rebuild the Markdown figure from the manuscript's TikZ source."""
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil
import subprocess

folder = Path(__file__).resolve().parents[1] / "01_manuscript"
tex = (folder / "relative_domination_en.tex").read_text(encoding="utf-8")
picture = tex[tex.index(r"\begin{tikzpicture}"):tex.index(r"\end{tikzpicture}")]
source = (tex.split(r"\begin{document}")[0] + r"\begin{document}\pagestyle{empty}\noindent"
          + picture + r"\end{tikzpicture}\end{document}")
with TemporaryDirectory() as work:
    (Path(work) / "fig.tex").write_text(source, encoding="utf-8")
    subprocess.run(["xelatex", "-no-shell-escape", "-halt-on-error",
                    "-interaction=nonstopmode", "fig.tex"], cwd=work, check=True)
    subprocess.run(["pdftoppm", "-r", "260", "-png", "-singlefile", "fig.pdf", "fig"],
                   cwd=work, check=True)
    subprocess.run([shutil.which("magick") or "convert", "fig.png", "-trim", "+repage",
                    "-bordercolor", "white", "-border", "20", "-strip",
                    "-define", "png:exclude-chunks=date,time", str(folder / "figures" / "real_profiles.png")],
                   cwd=work, check=True)
