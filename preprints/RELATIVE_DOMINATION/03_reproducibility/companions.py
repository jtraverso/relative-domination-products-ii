from pathlib import Path
import re,sys
root=Path(__file__).resolve().parents[1]
f=root/'05_formalization'
preamble=(root/'01_manuscript/relative_domination_en.tex').read_text(encoding='utf-8').split(r'\title{')[0]
for lang in ['en','es']:
    src=f/f'companion_{lang}.md'
    title,subtitle,author,body=src.read_text(encoding='utf-8').split('\n\n',3)
    header='Lean companion' if lang=='en' else 'Guía de Lean'
    pre=preamble.replace('Relative domination at ranks four and five',header).replace('Relative domination in Cartesian products at ranks four and five',title[2:]).replace('en-US','en-US' if lang=='en' else 'es-CL')
    body=body.replace('\n## What the finite', '\n\\newpage\n## What the finite').replace('\n## Qué comprueban','\n\\newpage\n## Qué comprueban')
    body=re.sub('^## (.*)$',r'\\section*{\1}',body,flags=re.M)
    body=re.sub('^### (.*)$',r'\\subsection*{\1}',body,flags=re.M)
    body=re.sub(r'\*\*(.*?)\*\*',r'\\textbf{\1}',body)
    body=re.sub(r'`([^`]+)`',r'\\nolinkurl{\1}',body)
    out=pre+r'\begin{document}\begin{center}{\Large '+title[2:]+r'}\par\medskip '+subtitle.strip('*')+r'\par '+author+r'\end{center}'+'\n'+body+'\\end{document}\n'
    if '--check' in sys.argv:
        if src.with_suffix('.tex').read_text(encoding='utf-8')!=out: raise SystemExit(str(src))
    else: src.with_suffix('.tex').write_text(out,encoding='utf-8')
