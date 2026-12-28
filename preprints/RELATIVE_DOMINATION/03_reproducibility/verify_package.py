"""Check a reviewed preprint directory without a network connection."""
from pathlib import Path
import hashlib,json,subprocess,sys,zipfile
root=Path(__file__).resolve().parents[1]
formal=root/'05_formalization'
validation=root/'02_validation'
lean=formal/'lean'
def need(ok,x):
    if not ok: raise SystemExit("FAIL "+str(x))
def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
def files(folder):
    return {p.relative_to(folder).as_posix():p for p in folder.rglob('*') if p.is_file() and
        not {'.git','.lake','__pycache__'}.intersection(p.relative_to(folder).parts) and p.suffix not in {'.pyc','.olean'}}
def check(folder,manifest):
    s=files(folder)
    del s[manifest.relative_to(folder).as_posix()]
    rows=manifest.read_text(encoding='utf-8').splitlines()
    need(rows==[digest(s[n])+'  '+n for n in sorted(s)],manifest)
    print('PASS',len(s),'SHA-256 entries in',manifest.name)
def archive(path,expected):
    need(Path(str(path)+'.sha256').read_text(encoding='utf-8').strip()==digest(path)+'  '+path.name,path)
    with zipfile.ZipFile(path) as z:
        need(sorted(z.namelist())==sorted(expected),path)
        for name,p in expected.items():need(z.read(name)==p.read_bytes(),name)
    print('PASS',path.name,len(expected),'entries')
def main():
    frozen = '993236e7ae730ef1d90d8876f0b2baffb85f3dc8c004474e20b2c31fe44efac6'
    need(digest(formal/'relative-domination-lean-v1.0.zip') == frozen,'formal freeze')
    check(lean,lean/'SHA256SUMS')
    archive(formal/'relative-domination-lean-v1.0.zip',files(lean))
    check(root,root/'04_integrity/manifest_sha256.txt')
    need((lean/'AUDIT.txt').read_bytes()==(validation/'lean/checking-axioms.log').read_bytes(),'audit logs')
    build=json.loads((validation/'lean/build.json').read_text(encoding='utf-8'))
    need(build['source_hashes']=={n:digest(p) for n,p in files(lean).items() if n.endswith('.lean')},'Lean sources')
    for stem,record in json.loads((validation/'typesetting.json').read_text(encoding='utf-8')).items():
        folder=formal if stem.startswith("companion") else root/'01_manuscript'
        for suffix,key in [('tex','source'),('md','markdown'),('pdf','pdf')]:
            need(digest(folder/(stem+'.'+suffix))==record[key+'_sha256'],stem)
    for p,args in [(lean/'encode.py',[]),(Path(__file__).with_name('companions.py'),['--check']),
                   (Path(__file__).with_name('check_paper.py'),[]),(Path(__file__).with_name('check_witness.py'),[])]:
        subprocess.run([sys.executable,'-B',str(p),*args],check=True)
if __name__=='__main__':main()
