"""No-cap, different decision on the 117 end-cases. Enumerate far covers with early outer matching."""
from project import *
def main():
    start=cpu();original=json.loads(gzip.decompress((D/'tail-physical.json.gz').read_bytes()));lines,other=original
    data=[[-1,0]+[0]*24]+lines; code=(J/'phase68/construction/covers.cpp').read_text()
    old='void solve(U cover,U inside){\n   if(capped)return;'
    new='''void solve(U cover,U inside){
   if(best<=43)return;
   A necessary=base;
   for(U b=inside&~H;b;b&=b-1) {int x=countr_zero(b);necessary[x]|=1ULL<<x;}
   if(matching(necessary,44)>=44)return;'''
    assert code.count(old)==1
    code=code.replace(old,new).replace('if(capped)return;','if(best<=43)return;').replace('&& !capped','&& best>43')
    with tempfile.TemporaryDirectory() as td:
        p=Path(td);(p/'a.cpp').write_text(code);subprocess.run(['g++','-O3','-march=native','-std=c++20',p/'a.cpp','-o',p/'a'],check=True)
        (p/'in').write_text(''.join(' '.join(map(str,r))+'\n' for r in data))
        subprocess.run([p/'a',p/'in',p/'out',str(2**62)],check=True)
        o=[list(map(int,r.split())) for r in (p/'out').read_text().splitlines()]
    assert len(o)==118 and o[0][0]==-1 and o[0][4]==36
    assert all(j[0]==v[0] and j[3]==0 and j[4]>=44 for j,v in zip(o[1:],other,strict=True))
    ck=dict(physical_rows=len(lines),positive_control=o[0][1:],
        checked_outer_threshold=44,cover_nodes=sum(r[1] for r in o[1:]),cover_leaves=sum(r[2] for r in o[1:]),
        rows=o[1:],input_sha256=hashlib.sha256(dump(original)).hexdigest())
    f=D/'tailcheck.json';cost=round(cpu()-start,3)
    if '--record' in sys.argv:f.write_text(json.dumps(dict(checked=ck,cpu_seconds=cost),indent=1)+'\n')
    else:assert ck==json.loads(f.read_bytes())['checked']
    print('different uncapped cover enumeration',len(lines),ck['cover_nodes'],ck['cover_leaves'],cost,flush=True)
if __name__=='__main__':main()


