"""Audit all 130-edge representatives, independently computing both source multiplicities."""
from atlas import *
def run(o):
    t=cpu()
    text=(D/'mass.cpp').read_text()
    text=text.replace('>53-lo','>size<5>(g)-lo')
    text=text.replace('int m=0,n=0,overlap=0;','int m=0,n=0,overlap=0,u=0;')
    text=text.replace('if(k==54)overlap++;','if(k==54){overlap++;u+=count53(t);}')
    text=text.replace('assert(n&&m==freq*(46080/orbit));','assert(n+overlap>0 && m+u==freq*(46080/orbit) && m%(46080/orbit)==0);')
    text=text.replace('<<n<<" "<<overlap','<<m/(46080/orbit)<<" "<<u/(46080/orbit)')
    ref=json.loads((D/'build.json').read_bytes())['checked']
    table=gzip.decompress(o.atlas.read_bytes());assert digest(table)==ref['packed_sha']
    with tempfile.TemporaryDirectory()as td:
        exe=Path(td)/'mass'
        subprocess.run(['g++','-O3','-march=native','-std=c++20','-x','c++','-','-o',exe],input=text.encode(),check=True)
        data=''.join(' '.join(map(str,r))+'\n'for r in struct.iter_unpack('<8I',table)).encode()
        output=subprocess.check_output([exe],input=data)
    split=[0,0,0];sums=[0,0];a=bytearray();h=hashlib.sha256()
    for j,(l,v)in enumerate(zip(output.splitlines(),struct.iter_unpack('<8I',table),strict=True)):
        i,s,t1=map(int,l.split())
        assert i==j and v[-1]==s+t1
        sums[0]+=s;sums[1]+=t1
        split[int(s>0)+2*int(t1>0)-1]+=1
        if s:a.extend(struct.pack('<8I',*v[:7],s))
        if t1:h.update((' '.join(map(str,(*v[:7],t1)))+'\n').encode())
    assert len(table)==32*ref['count'] and split[0]==9755 and split[2]==ref['overlap']
    assert digest(a)==json.loads((D/'atlas.json').read_bytes())['checked']['packed_sha']
    assert h.hexdigest()==ref['canonical54_sha']
    assert sums==[json.loads((D/f).read_bytes())['checked']['rows']for f in ('layers.json','layers54.json')]
    ck=dict(only53=split[0],only54=split[1],both=split[2],frequencies=sums,mass_sha=digest(output))
    res=dict(checked=ck,cpu_s=round(cpu()-t,3),peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    if o.record:(D/'verify.json').write_text(json.dumps(res,indent=2)+'\n')
    else:assert json.loads((D/'verify.json').read_bytes())['checked']==ck
    print(res)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--record',action='store_true');p.add_argument('atlas',type=Path)
    run(p.parse_args())

