"""Check path collisions and text decoding independently of the host platform."""
from pathlib import Path,PureWindowsPath
import sys,unicodedata
root=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(root/'preprints/RELATIVE_DOMINATION/03_reproducibility'))
from verify_package import files,need
used=set()
for n,p in files(root).items():
    k=unicodedata.normalize('NFC',n).casefold()
    need(k not in used and len(n)<210,n)
    used.add(k)
    for s in n.split('/'):
        need(not PureWindowsPath(s).is_reserved() and s==s.rstrip(' .') and not set(s).intersection('<>:"|?*\\'),n)
    if p.suffix not in {'.zip','.png','.pdf'}:p.read_text(encoding='utf-8')
print('PASS portable paths and UTF-8',len(used))
