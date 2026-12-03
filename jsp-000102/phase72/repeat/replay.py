"""Check the independent audit ledger and physical controls. --full repeats the search."""
from pathlib import Path
import argparse,gzip,hashlib,json,subprocess,sys,tempfile
D=Path(__file__).resolve().parent
P=D.parent
FIELDS='spectra viable test0 test1 retest0 pairs fit_joins fit36 open'.split()
END={'18':148,'19':148,'20':148,'21':148,'single':690,'parent':888,'one':2070,'two':1554,'same':74}
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def read(p):return json.loads(p.read_bytes())
def original(mode):
    if mode.isdigit():return read(P/'mixed'/f'gpu{mode}.json')['checked']['rows']
    if mode=='same':
        g=P/'highnew'
        return [r for a,b in read(g/'summary.json')['ranges'] for r in read(g/f'forced-{a}-{b}.json')['checked']]
    return read(P/'extension'/f'{mode}.json')['rows']
def inspect():
    ledger={};seals={};jobs=[]
    files=['kernel.cu','scan.cpp','control.cpp','engine.hpp','cpu.py','run.py','replay.py']
    inputs=['../../phase64/census/atlas131.json.gz','../../phase64/census/atlas132.json.gz',
            '../../phase69/near248/classes.json.gz','../../phase69/near248/catalogue.json.gz',
            '../p247/atlas.json.gz']
    for p in files:seals[p]=hashlib.sha256((D/p).read_text().encode()).hexdigest()
    for p in inputs:seals[p]=sha(D/p)
    for mode,n in END.items():
        ref=original(mode);assert len(ref)==n
        cuts=[0,18,58,n] if mode=='same' else [0,n]
        costs=[];rows=[]
        for a,b in zip(cuts,cuts[1:]):
            path=D/f'{mode}-{a}-{b}.json.gz'
            v=json.loads(gzip.decompress(path.read_bytes()));seals[path.name]=sha(path)
            assert (v['mode'],v['start'],v['stop'],len(v['rows']))==(mode,a,b,b-a)
            rows.extend(v['rows']);costs.append(v)
            jobs.append((mode,a,b))
        for i,(r,t) in enumerate(zip(rows,ref,strict=True)):
            assert len(r)==10 and i==r[0]==t['id'] and r[-1]==0 and all(k>=0 for k in r)
            if mode=='same':
                assert r[1:3]==[t['spectra'],t['possible']] and r[3]+r[4]==t['tests']
                assert r[6:]==[t[k]for k in ('combinations','fit85','fit36','open')]
            else:
                keys='spectra viable test132 test130 retest132 pairs fit85 fit36'.split()if mode.isdigit()else FIELDS[:-1]
                assert r[1:9]==[t[k]for k in keys] and t['unknown']==0
        totals=dict(zip(FIELDS,list(map(sum,zip(*rows)))[1:],strict=True))
        entry={'rows':n,**totals,'peak_kib':max(x['peak_kib']for x in costs)}
        for k in ('wall_s','cpu_s'):entry[k]=round(sum(x[k]for x in costs),3)
        if mode.isdigit():entry['atlas']=read(P/'mixed'/f'gpu{mode}.json')['checked']['atlas']
        ledger[mode]=entry
    total={k:sum(x[k]for x in ledger.values())for k in ['rows',*FIELDS]}
    total['peak_kib']=max(x['peak_kib']for x in ledger.values())
    for k in ('wall_s','cpu_s'):total[k]=round(sum(x[k]for x in ledger.values()),3)
    return dict(ledger=ledger,total=total,sha256=seals),jobs
def main(o):
    if not __debug__:raise RuntimeError('assertions required')
    result,jobs=inspect()
    with tempfile.TemporaryDirectory()as tmp:
        exe=Path(tmp)/'control'
        subprocess.run(['g++','-std=c++20','-march=native','-O3',D/'control.cpp','-o',exe],check=True)
        s=subprocess.check_output([exe],text=True).splitlines()
        assert s==['signed_changes 46080','induced_Q3_graphs 1048576']
        result['controls']=s
    report=D/'summary.json'
    if o.record:report.write_text(json.dumps(result,indent=2)+'\n')
    assert read(report)==result
    print(result['total'],flush=True)
    if o.full:
        for mode,a,b in jobs:
            extra=['--cpu']if o.cpu or mode in ('same','one','two')else []
            for k in ('ptx','data','include','time'):
                if getattr(o,k) is not None:extra.extend(['--'+k,str(getattr(o,k))])
            subprocess.run([sys.executable,'-B',D/'run.py',mode,'--start',str(a),'--stop',str(b),*extra],check=True)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    for k in ('cpu','full','record'):p.add_argument('--'+k,action='store_true')
    for k in ('ptx','data','include'):p.add_argument('--'+k)
    p.add_argument('--time',type=int,default=1800)
    main(p.parse_args())
