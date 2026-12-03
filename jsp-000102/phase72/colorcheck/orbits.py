"""Independently expand every colouring representative under the exact quota stabilizer."""
from check import *
sys.path.insert(0,str(D.parent/'p246'))
import final
from collections import defaultdict
def run():
    begin=cpu();clock=time.monotonic()
    gs,parts,other=final.assembled()
    headers=list(range(len(gs)));hs={gs[i][0]for i in list(parts)+[3110,3517]}
    lookup=defaultdict(lambda:defaultdict(lambda:[[],[],[]]))
    for j,k in enumerate(['small','exact','dom']):
        if k=='small':
            src=load(C/'small.json.gz')
            candidate=entries()
        else:
            src=load(C/(k+'.json.gz'))
            candidate=[(r[0],int(r[-1],16))for r in src]
        assert len(candidate)==len(src)
        for (h,w),r in zip(candidate,src):
            assert h in hs and r[0]==h
            lookup[h][final.quotas(w)][j].append((final.ternary(w),*r[2:5]))
    with tempfile.TemporaryDirectory()as td,tempfile.TemporaryFile()as fp:
        def store(*v):fp.write(struct.pack('<'+'Q'*len(v),*v))
        store(len(hs),*sorted(hs))
        for i in list(parts)+[3110,3517]:
            h,table=gs[i]
            reg=defaultdict(list)
            if i in parts:
                for a in parts[i]:
                    w=int(a,16);reg[final.quotas(w)].append(final.ternary(w))
            eligible=[q for idx,q in enumerate(table)if q in reg or other.get((i,idx))]
            assert set(eligible)==set(lookup[h])
            store(h,len(eligible))
            for q in eligible:
                store(*q)
                if q in reg:full=(reg[q],(),())
                else:full=((),*final.expand([int(w,16)for w in other[i,table.index(q)]],q))
                for a,b in zip(full,lookup[h][q]):
                    store(len(a),len(b))
                    for w in a:fp.write(w.to_bytes(48,'little'))
                    for w,m,g,s in b:
                        fp.write(w.to_bytes(48,'little'));store(m,g,s)
        fp.seek(0);exe=Path(td)/'o'
        subprocess.run(['g++','-O3','-march=native','-std=c++20',D/'orbits.cpp','-o',exe],check=True)
        r=subprocess.check_output([exe],stdin=fp).decode()
    elapsed=dict(cpu_s=cpu()-begin,wall_s=time.monotonic()-clock,peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    inputs=[D/f for f in ['check.cpp','check.py','orbits.cpp','orbits.py']]
    inputs+= [C/(k+'.json.gz')for k in ['small','exact','dom','size']]
    inputs+= [C/k for k in ['count.py','rep.py','survey.py']]+[D.parent/'p246/sources.json']
    checked=dict(report=r,hashes={str(p.relative_to(D.parent)):sha(p.read_bytes()) for p in inputs})
    dst=D/'orbits.json'
    if '--record'in sys.argv:dst.write_text(json.dumps(dict(checked=checked,metrics=elapsed),indent=2)+'\n')
    else:assert checked==json.loads(dst.read_text())['checked']
    print(r,elapsed)
if __name__=='__main__':run()
