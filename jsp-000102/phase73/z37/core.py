from split import *
def data():
    H={0,15,22,25};DUP=0;idx=0
    for d in range(5):
        for x in range(32):
            if not x>>d&1:
                if x in H or x+2**d in H:DUP|=1<<idx
                idx+=1
    rep=json.loads((J/'phase68/cuts/isolated/universal.json').read_text())['checked']['orbits_and_minimizers']
    assert len(rep)==209 and DUP.bit_count()==20
    for s,*_ in rep:
        w=int(s,16)
        b=[((w>>(16*i))&65535)|((((DUP|~w)>>(16*i))&65535)<<16)for i in range(5)]+[0xffffffff-sum(2**x for x in H)]
        assert all(u.bit_count()==20 for u in b[:5])
        yield b
def run(o):
    start=cpu()
    control=[*data()]
    inp=''.join(' '.join(map(str,t))+'\n'for t in control)
    with tempfile.TemporaryDirectory()as tmp:
        p=o.work or Path(tmp)
        if not(p/'core').exists():
            (p/'bank').write_bytes(subprocess.check_output([sys.executable,'-B',J/'phase72/bulk/sample.py','bank']))
            subprocess.run(['g++','-O3','-std=c++20','-march=native',D/'core.cpp','-o',p/'core'],check=True)
        out=subprocess.check_output([p/'core',p/'bank',str(o.step),str(o.kind),str(o.minimum)]+([o.export]if o.export else []),input=inp.encode(),timeout=95)
    rows=[list(map(int,r.split()))for r in out.splitlines()]
    print([sum(u[i]for u in rows)for i in range(1,len(rows[0]))],cpu()-start)
    ck=dict(records=rows,input=digest(inp.encode()),output=digest(out))
    dest=D/f'core{o.step}-{o.kind}-{o.minimum}.json.gz'
    if o.record:dest.write_bytes(gzip.compress(json.dumps(dict(checked=ck,cpu_s=cpu()-start)).encode(),mtime=0))
    else:assert ck==json.loads(gzip.decompress(dest.read_bytes()))['checked']
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument("--export");ap.add_argument("--kind",type=int,default=2);ap.add_argument("--minimum",type=int,default=32);ap.add_argument('--step',type=int,default=1);ap.add_argument('--record',action='store_true');ap.add_argument('--work',type=Path);run(ap.parse_args())
