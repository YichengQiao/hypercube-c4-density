from gen import *
import struct,collections
def sha(b):return hashlib.sha256(b).hexdigest()
def digest(f):
    with f.open('rb')as a:return hashlib.file_digest(a,'sha256').hexdigest()
def ck(f):return json.loads(f.read_bytes())['checked']
def prepare(w):
    subprocess.run(['g++','-O3','-march=native','-std=c++20',J/'phase64/census/canon.cpp','-o',w/'canon'],check=True)
    d={}
    for k in (53,54):
        f=w/f'{k}-1.txt';v=ck(D/f'{k}.json');assert digest(f)==v['sha']
        with f.open('rb')as fp:
            out=subprocess.check_output([w/'canon'],stdin=fp,timeout=150)
        n=0
        for row in out.splitlines():
            *g,size,hits=map(int,row.split())
            v6=tuple(g);n+=hits
            if v6 not in d:d[v6]=[size,0,0]
            assert size==d[v6][0]and d[v6][k-52]==0
            d[v6][k-52]=hits
        assert n==int(v['counts'][-1])
        print(k,n,len(d),flush=True)
    return d
def check_mass(table,w):
    s=(E/'mass.cpp').read_text().replace('>53-lo','>size<5>(g)-lo')
    s=s.replace('int m=0,n=0,overlap=0;','int m=0,n=0,overlap=0,u=0;')
    s=s.replace('if(k==54)overlap++;','if(k==54){overlap++;u+=count53(t);}')
    s=s.replace('assert(n&&m==freq*(46080/orbit));','assert(n+overlap>0 && m+u==freq*(46080/orbit) && m%(46080/orbit)==0);')
    s=s.replace('<<n<<" "<<overlap','<<m/(46080/orbit)<<" "<<u/(46080/orbit)')
    exe=w/'mass'
    subprocess.run(['g++','-O3','-march=native','-std=c++20','-x','c++','-','-o',exe],input=s.encode(),check=True)
    b=''.join(' '.join(map(str,x))+'\n'for x in struct.iter_unpack('<8I',table)).encode()
    return subprocess.check_output([exe],input=b)
def summary(table,mass,d=None):
    hist=collections.Counter();vol=collections.Counter();nhits=[0,0];last=None
    for i,(r,s)in enumerate(zip(struct.iter_unpack('<8I',table),mass.splitlines(),strict=True)):
        a,b,c=map(int,s.split());assert a==i
        g=r[:6];key=tuple(sorted(x.bit_count()for x in g))
        assert last is None or g>last
        last=g;assert key[0]==21 and sum(key)==130 and sum((b,c))==r[-1]
        k='-'.join(map(str,key))
        if k in ('21-21-21-21-22-24','21-21-21-22-22-23'):
            if d is not None:assert [r[-2],b,c]==d[g]
            nhits[0]+=b;nhits[1]+=c
        hist[k]+=1;vol[k]+=r[-2]
    assert len(hist)==5
    assert nhits==[int(ck(D/f'{k}.json')['counts'][-1])for k in [53,54]]
    return dict(packed_sha=sha(table),mass_sha=sha(mass),new_rooted=nhits,count=sum(hist.values()),labelled=sum(vol.values()),hist=hist,volume=vol)
def main(o):
    t=cpu();w=o.work;d=None
    if not o.verify:
        d=prepare(w)
        ext=gzip.decompress(o.v21.read_bytes())
        assert sha(ext)==ck(E/'build.json')['packed_sha']
        merged=sorted([(*k,s,b+c) for k,(s,b,c) in d.items()]+list(struct.iter_unpack('<8I',ext)))
        raw=b''.join(struct.pack('<8I',*row)for row in merged)
        del merged
        o.u21.write_bytes(gzip.compress(raw,compresslevel=3,mtime=0))
    raw=gzip.decompress(o.u21.read_bytes())
    mass=check_mass(raw,w);v=summary(raw,mass,d)
    info=dict(checked=v,cpu_s=round(cpu()-t,3),peak_child_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,peak_self_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
    if o.record:(D/'merge.json').write_text(json.dumps(info,indent=2)+'\n')
    assert ck(D/'merge.json')==v
    print(info)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    for k in ('work','u21'):p.add_argument(k,type=Path)
    p.add_argument('--v21',type=Path)
    p.add_argument('--record',action='store_true');p.add_argument('--verify',action='store_true')
    main(p.parse_args())

