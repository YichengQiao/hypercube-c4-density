"""Build the parity corollaries on the freshly generated 26 modules."""
from build import *
def main():
    p=argparse.ArgumentParser();p.add_argument('workdir',type=Path)
    p.add_argument('--lean',type=Path,required=True);p.add_argument('--record',action='store_true')
    a=p.parse_args()
    wd=a.workdir.resolve();stats=json.loads((wd/'built.json').read_text())
    base=json.loads(gzip.decompress((D/'full-lean.json.gz').read_bytes()))
    for k,v in base['metrics'].items():
        assert stats[k]['source']==v['source'] and stats[k]['object']==sha(wd/(k+'.olean'))
    mod='Even72';shutil.copyfile(D/(mod+'.lean'),wd/(mod+'.lean'))
    v=run(str(a.lean.resolve()),wd,[mod])[mod]
    print(v)
    ck=dict(lock=sha(D/'sources.json'),source=sha(D/(mod+'.lean')),script=sha(D/'even.py'),output=v['output'])
    dest=D/'even.json'
    if a.record:dest.write_text(json.dumps(dict(metrics=v,checked=ck),indent=2)+'\n')
    else:assert ck==json.loads(dest.read_text())['checked']
if __name__=='__main__':main()
