"""Trust and completeness checks on frozen receipts. No solving or new proof generation."""
from pathlib import Path
import gzip,hashlib,json,sys
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D/'opposite'))
from record import check,N,M
from last73 import NAMES,EXTRA
def get(f):return json.loads((D/f).read_bytes())
def digest(f):
    with f.open('rb')as s:return hashlib.file_digest(s,'sha256').hexdigest()
def verify():
    pins=get('release-files.json')
    for f,h in pins.items():assert digest(D/f)==h,f
    log=get('lean-clean.json')
    for name in NAMES+EXTRA:
        v=log['modules'][Path(name).name]
        assert v['exit_code']==0 and v['sha']==digest(D/(name+'.lean'))
    for name in ('Terminal73','Final73','Certificate','DirectionProfile'):
        print(*log['modules'][name]['axioms'],sep='\n')
    cert=get('near246/rebuild.json')['modules']
    h=get('near246/Facet73_0_661.json')['checked']['sources']
    for name,v in cert.items():assert v['exit_code']==0 and v['sha']==h[name]
    assert len(h)==len(cert)==20
    print(*cert['Facet73_0_661']['axioms'])
    for k in range(18,22):
        t=get(f'sixwide/{k}.json' if k<21 else 'six21/merge.json')['checked']
        raw=gzip.decompress((D/'atlas'/f'u{k}.gz').read_bytes())
        assert hashlib.sha256(raw).hexdigest()==t['output_hash' if k<21 else 'packed_sha']
    log=get('public.json')
    assert len(log)==20
    for row in log:
        assert row['exit_code']==0 and digest(D.parent/row['command'][0])==row['script_sha256']
    for i,rows in enumerate(check()):
        assert set(rows)==set(range(M[i])) and all(r[1]==0 for r in rows.values())
    print(len(pins),'pinned files. Receipt audit only.')
if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions needed')
    verify()
