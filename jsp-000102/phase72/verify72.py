"""Verify sealed sources and compare the short-form or reproduced main build log."""
from pathlib import Path
import argparse,hashlib,json
D=Path(__file__).resolve().parent
def get(n):return json.loads((D/n).read_bytes())
def check(built=None):
    files=get('release-files.json')
    for name,seal in files.items():
        assert hashlib.sha256((D/name).read_bytes()).hexdigest()==seal,name
    ref=get('lean-clean.json')
    data=json.loads(built.read_bytes())if built else ref
    entries=data['modules']
    assert data['archive_inputs']==ref['archive_inputs']==get('../phase71/lean-clean.json')['inputs']['base']
    assert len(entries)==123 and set(entries)==set(ref['modules'])
    for k,v in entries.items():
        assert v['sha']==ref['modules'][k]['sha'] and v['exit_code']==0 and 'sorryAx'not in str(v['axioms'])
    for n in ['Paper72','Joint72','Frame72','Charge72','NoTwelve72','Promote72','exceptions/Exceptional72']:
        row=entries[Path(n).stem]
        assert files[n+'.lean']==row['sha']
        if n in ('NoTwelve72','exceptions/Exceptional72'):print(*row['axioms'],sep='\n')
    legacy=get('public.json')
    assert len(legacy)==20
    for row in legacy:
        assert row['exit_code']==0 and hashlib.sha256((D.parent/row['command'][0]).read_bytes()).hexdigest()==row['script_sha256']
    families=list(get('repeat/summary.json')['ledger'].values())
    assert len(families)==9 and sum(x['fit36']for x in families)==45849626
    assert all(x['open']==0 for x in families)
    bulk=get('bulk/primary.json')['checked']
    assert sum(x['n']for x in bulk.values())==794272
    assert sum(x['totals']['fit36']for x in bulk.values())==46425158
    assert sum(x['totals']['unresolved']for x in bulk.values())==3
    print(len(files),'pinned files,',len(entries),'modules. This step compares receipts only.')
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--built',type=Path)
    check(p.parse_args().built)
