from pathlib import Path
import json,gzip,sys
D=Path(__file__).resolve().parent
s=(D.parents[1]/'phase91/tri17/export.py').read_text(encoding='utf-8')
q=json.loads((D/'scores.json').read_bytes())
if '--write'in sys.argv:
    from scores import words,pr
    W=words(Path(sys.argv[2]))
    pr.store(D/'exceptions.gz',[[i,k,list(map(int,W[i].split()))]for i,k in q['exceptional']])
rows=json.load(gzip.open(D/'exceptions.gz'))
assert [[i,k]for i,k,w in rows]==q['exceptional']
exec(s.replace('Tri17Data91','ArmsData92').replace('length=207','length='+str(len(rows))))
