from atlas import *
def run(o):
    t=cpu();w=o.work
    exe=w/'prune'
    subprocess.run(['g++','-march=native','-std=c++20','-O3',D/'prune.cpp','-o',exe],check=True)
    f=w/f'join{o.group}.txt'
    with f.open('rb')as inp:h=hashlib.file_digest(inp,'sha256').hexdigest()
    assert h==json.loads((D/f'join{o.group}.json').read_text())['checked']['sha']
    out=w/f'keep{o.group}.txt'
    with f.open('rb')as i,out.open('wb')as p:
        run=subprocess.run([exe],stdin=i,stdout=p,stderr=subprocess.PIPE,timeout=50,check=True)
    with out.open('rb')as i:sha=hashlib.file_digest(i,'sha256').hexdigest()
    counts=list(map(int,run.stderr.split()))
    hist=collections.Counter()
    for r in out.open():hist['-'.join(map(str,sorted(map(int,r.split()[-6:]))))]+=1
    assert counts[0]==sum(counts[1:])and counts[1]==sum(hist.values())
    v=dict(input=h,counts=counts,hist=hist,sha=sha)
    f=D/f'keep{o.group}.json';print(v,cpu()-t)
    if o.record:f.write_text(json.dumps(dict(checked=v,cpu_s=round(cpu()-t,3)),indent=2)+'\n')
    assert v==json.loads(f.read_bytes())['checked']
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('work',type=Path);p.add_argument('group',type=int,choices=(1,3));p.add_argument('--record',action='store_true')
    run(p.parse_args())
