"""Check the literal Lean input against the included JSON data, or regenerate it."""
import json
import sys
from pathlib import Path

root=Path(__file__).resolve().parent
data=json.loads((root/'certificates.json').read_text(encoding='utf-8'))
rows=[item['add'] for item in data]
if len(rows)!=244 or max(map(len,rows))>9:
    raise ValueError('unexpected template dimensions')
text='''import Relative.Rank
namespace Relative.Input
-- Exact input data. Every row is the full "add" tuple before dropping nested masks.
def entries : List (List ℕ) := [
''' + ',\n'.join('  '+str(row) for row in rows) + ''']
end Relative.Input
'''
src=root/'Relative'/'Input.lean'
if sys.argv[1:]==['--write']:
    src.write_text(text,encoding='utf-8')
if src.read_text(encoding='utf-8') != text:
    raise ValueError('Lean frontier differs from certificates.json')
print('PASS 244 Lean input rows match the JSON frontier')
