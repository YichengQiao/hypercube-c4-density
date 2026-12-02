"""Typeset the single Markdown manuscript using Pandoc and XeLaTeX."""
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory
from urllib.parse import quote

HERE = Path(__file__).resolve().parent
REPO = HERE.parent
ONLINE = "https://github.com/YichengQiao/hypercube-c4-density/blob/v1.0.0/"
PREAMBLE = r"""\documentclass[10pt,a4paper]{article}
\usepackage[margin=24mm,top=23mm,bottom=24mm]{geometry}
\usepackage{fontspec,unicode-math,amsmath,booktabs,longtable,array,calc}
\usepackage{xcolor,hyperref}
\setmainfont{Latin Modern Roman}
\setmathfont{Latin Modern Math}
\setmonofont[Scale=MatchLowercase]{Latin Modern Mono}
\definecolor{inklink}{HTML}{184D66}
\hypersetup{colorlinks=true,urlcolor=inklink,linkcolor=inklink,pdfauthor={yicheng qiao},
pdftitle={Local restrictions and edge density in square-free hypercubes}}
\urlstyle{same}
\providecommand{\tightlist}{\setlength{\itemsep}{0pt}\setlength{\parskip}{0pt}}
\setlength{\parindent}{1em}
\setlength{\parskip}{2pt plus 1pt}
\setlength{\emergencystretch}{2em}
\raggedbottom
\begin{document}
\begin{center}
{\Large\bfseries Local restrictions and edge density in square-free hypercubes\par}
\vspace{5pt}
{\large yicheng qiao\par}
\vspace{3pt}
{3 December 2026\par}
\end{center}
"""

def online_link(match):
    url = match.group(1)
    if url.startswith(("http:", "https:", "#", "mailto:")):
        return match.group(0)
    filename, separator, fragment = url.partition("#")
    path = (HERE / filename).resolve().relative_to(REPO).as_posix()
    return "](" + ONLINE + quote(path, safe="/") + separator + fragment + ")"


def main():
    manuscript = (HERE/"paper.md").read_text(encoding="utf-8")
    start = manuscript.index("## Abstract")
    body = re.sub(r"\]\(([^)]+)\)", online_link, manuscript[start:])
    # The headings carry their printed numbers in the Markdown.
    body = re.sub(r"^(#{2,6}) ", lambda m: m.group(1)[1:]+" ", body, flags=re.M)
    with TemporaryDirectory(prefix="cube-paper-") as tmp:
        work = Path(tmp)
        tex = subprocess.check_output([os.environ.get("PANDOC","pandoc"), "-f", "markdown+tex_math_dollars",
                                       "-t", "latex", "--no-highlight", "--wrap=none"], input=body, text=True)
        tex = tex.replace(r"\section{", r"\section*{").replace(r"\subsection{", r"\subsection*{")
        # Printed Git and SHA digests need break points within the text measure.
        tex = re.sub(r"\\texttt\{([a-f0-9]{40,64})\}", lambda m: r"\texttt{" +
                     r"\allowbreak{}".join(re.findall(".{1,8}", m[1])) + "}", tex)
        (work/"paper.tex").write_text(PREAMBLE + tex + "\n"+r"\end{document}", encoding="utf-8")
        for _ in range(2):
            run = subprocess.run(["xelatex", "-halt-on-error", "-interaction=nonstopmode", "paper.tex"],
                                 cwd=work, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if run.returncode:
                raise RuntimeError(run.stdout.decode("utf-8", errors="replace")[-3000:])
        shutil.copyfile(work/"paper.pdf", HERE/"paper.pdf")

if __name__ == "__main__":
    main()
