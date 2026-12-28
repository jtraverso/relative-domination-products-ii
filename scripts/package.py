"""Deterministic ZIPs from the reviewed bytes. Use only in an editorial working copy."""
from pathlib import Path
import sys,zipfile
root=Path(__file__).resolve().parents[1]
edition=root/'preprints/RELATIVE_DOMINATION'
formal=edition/'05_formalization'
sys.path.insert(0,str(edition/'03_reproducibility'))
from verify_package import files,digest

def manifest(folder,output):
    paths=files(folder)
    content=''.join(digest(paths[name])+'  '+name+'\n' for name in sorted(paths) if paths[name]!=output)
    output.write_bytes(content.encode('utf-8'))
def pack(p,paths):
    with zipfile.ZipFile(p,'w') as z:
        for n in sorted(paths):
            info=zipfile.ZipInfo(n,(2026,12,27,0,0,0))
            info.create_system=3
            info.external_attr=0o100644<<16
            z.writestr(info,paths[n].read_bytes(),zipfile.ZIP_DEFLATED,compresslevel=9)
    Path(str(p)+'.sha256').write_bytes((digest(p)+'  '+p.name+'\n').encode('utf-8'))

if __name__=='__main__':
    if sys.argv[1:]!=['--rebuild']:raise SystemExit('Use --rebuild in an editorial copy')
    if (root/'.git').is_dir():
        import subprocess
        extras=subprocess.check_output(['git','ls-files','--others','--exclude-standard'],cwd=root)
        if extras:raise SystemExit("Review and stage untracked files before packaging")
    # The checked formal companion is immutable across editorial builds.
    from verify_package import archive, check
    check(formal/"lean",formal/"lean/SHA256SUMS")
    archive(formal/"relative-domination-lean-v1.0.zip",files(formal/"lean"))
    manifest(edition,edition/'04_integrity/manifest_sha256.txt')
    if (root/'scripts/prepare_release.py').exists():
        inputs=root/'publication/INPUTS.sha256'
        paths=files(root)
        inputs.write_bytes(''.join(digest(paths[k])+'  '+k+'\n' for k in sorted(paths)
            if not k.startswith('archives/') and k not in ('manifest_sha256.txt','publication/INPUTS.sha256')).encode('utf-8'))
    pack(root/'archives/relative-domination-products-ii-v1.0.zip',{k:p for k,p in files(root).items() if not k.startswith('archives/') and k!='manifest_sha256.txt'})
    manifest(root,root/'manifest_sha256.txt')
