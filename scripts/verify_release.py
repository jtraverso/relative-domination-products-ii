from pathlib import Path
import sys,json,re,subprocess
root=Path(__file__).resolve().parents[1]
d=root/'preprints/RELATIVE_DOMINATION'
sys.path.insert(0,str(d/'03_reproducibility'))
from verify_package import check,main,files,archive,need
main()
j=json.loads((root/'PUBLICATION_INDEX.json').read_text(encoding='utf-8'))
need(j['version']=='1.0' and (root/j['formalization']).is_file(),'publication index')
if j.get('doi'):
    for n in ['CITATION.cff','CITATION.md','README.md','preprints/RELATIVE_DOMINATION/01_manuscript/relative_domination_en.tex','preprints/RELATIVE_DOMINATION/01_manuscript/relative_domination_en.md']:
        content=(root/n).read_text(encoding='utf-8')
        need(j['doi'] in content and j['repository'] in content,n)
paths=files(root)
if (root/'scripts/prepare_release.py').exists():
    from verify_package import digest
    inputs=(root/'publication/INPUTS.sha256').read_text(encoding='utf-8').splitlines()
    need(inputs==[digest(paths[k])+'  '+k for k in sorted(paths)
        if not k.startswith('archives/') and k not in ('manifest_sha256.txt','publication/INPUTS.sha256')],'release inputs')
    print('PASS staging manifest',len(inputs))
for n,p in paths.items():
    if not n.endswith('.md'):continue
    for link in re.findall(r'\]\(([^)]+)\)',p.read_text(encoding='utf-8')):
        if link.startswith(('http://','https://','mailto:','#')):continue
        target=(p.parent/link.split('#')[0]).resolve()
        need(target.is_relative_to(root) and target.exists(),[n,link])
print("PASS repository links and index")
if (root/'manifest_sha256.txt').is_file():
    check(root,root/'manifest_sha256.txt')
    archive(root/j['distribution'],{k:p for k,p in paths.items() if not k.startswith('archives/') and k!='manifest_sha256.txt'})
else:
    need(not (root/'archives').exists(),'missing repository manifest')
    print('Distribution extracted. Check the detached SHA-256 before extraction.')
subprocess.run([sys.executable,'-B',str(root/'scripts/check_portability.py')],check=True)
print('PASS Preprint 1.0')
