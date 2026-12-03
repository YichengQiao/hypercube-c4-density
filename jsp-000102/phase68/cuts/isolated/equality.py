"""At the universal minimum, bound the number of heavy edges on the two distant 56-layers."""
import argparse,collections,json,subprocess,tempfile
from scan import D,basis,cpu,witness
from universal import DUP,FULL,HOLES
from pathlib import Path
def main(record):
    st=cpu();rows=json.loads((D/'universal.json').read_bytes())['checked']['orbits_and_minimizers']
    eq=[r for r in rows if r[2][0]+r[3][0]==16];assert len(eq)==5
    far=basis();masks=[]
    for w,n,a,b in eq:
        w=int(w,16);masks.extend([w,DUP|(FULL^w)])
    def chunks(x):return f'{x%(1<<64)} {x>>64}\n'
    inp=f'{len(far)} {len(masks)}\n'+''.join(map(chunks,far+masks))+str(sum(1<<x for x in HOLES))+'\n'
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp)/'scan';subprocess.run(['g++','-O3','-march=native','-std=c++20',D/'frontier.cpp','-o',exe],check=True)
        raw=subprocess.check_output([exe],input=inp.encode()).splitlines()
    records=[]
    for i,r in enumerate(eq):
        sides=[]
        for t in (0,1):
            vals=raw[2*i+t].split()
            assert int(vals[2])==8 and int(vals[20-1])>=0
            sides.append([far[j] for j in map(int,vals[20:])])
        for u in sides[0]:
            for v in sides[1]:
                cert=witness(u&v);records.append([r[0],hex(u),hex(v),32-len(cert['cover']),cert])
    ck=dict(pairs=len(records),max_remote_connectors=max(r[3] for r in records),items=records)
    path=D/'equality.json'
    if record:path.write_text(json.dumps(dict(checked=ck,cpu_seconds=round(cpu()-st,4)),separators=(',',':'))+'\n')
    else:assert json.loads(path.read_bytes())['checked']==ck
    print('remote vertical capacities at sum 16',collections.Counter(r[3] for r in records),round(cpu()-st,4))
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--record',action='store_true');main(p.parse_args().record)
