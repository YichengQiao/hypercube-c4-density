"""Check all mixed parity patterns containing 39 after the previous cuts."""
from forty import *
def run(d):
    t=cpu();d.mkdir(exist_ok=True,parents=True)
    odd='--odd'in sys.argv
    allowed=[r for r in json.loads((D/'plan.json').read_text()) if r['q'][0]==39 and r['q'][1]>=41 and r['q'][3]<=43 and any(x%2==0 for x in r['q'])!=odd]
    refs={tuple(r['q'])for r in allowed}
    h,l,_=load()
    exe=d/'gen';src=script().replace('if(is){cout.write','{cout.write');compile(src,exe)
    low={tuple(sorted(a-b for a,b in zip(q,u)))for q in refs for u in itertools.permutations([21]*4+[23])}
    low=[p for p in sorted(low)if min(p)>=18 and max(p)<=22]
    z=subprocess.run([exe],input=''.join(' '.join(map(str,r))+'\n'for r in low).encode(),capture_output=True,check=True,timeout=55)
    l128=[g[:6] for g in struct.iter_unpack('<7I',z.stdout)]
    lo=[list(map(int,r.split()))for r in z.stderr.splitlines()]
    print(lo,flush=True)
    u132=[g for g in graph(132) if any(x.bit_count()==25 for x in g[:6])]
    l129=[g[:6] for g in struct.iter_unpack('<8I',gzip.decompress((J/'phase74/near129/atlas.gz').read_bytes()))]
    u131=[g for g in graph(131) if any(x.bit_count()==25 for x in g[:6])]
    h130=[marked(r,25) for r in h if min(v.bit_count()for v in r[:6])==19]
    exe=d/'near'
    compile(code75().split('int main(')[0]+(J/'phase75/near/k45.cpp').read_text(),exe)
    info=[]
    for tag,k,x,y in [(13,6,l128,u132),(14,6,l129,u131),(15,7,h130,l)]:
        x,y=split(x,y,refs)
        ix=tag+3 if odd else tag
        out=d/f'{ix}.out'
        with out.open('wb')as f:
           z=subprocess.run([exe,str(k)],stdout=f,stderr=subprocess.PIPE,input=lines([x,y,sorted(refs)]),check=True,timeout=182 if odd else 68)
        a=list(map(int,z.stderr.split()))
        if tag==15:assert a[1]==sum(r['high']for r in allowed)
        if tag==14:assert a[1]==sum(r['mid']for r in allowed)
        info.append(dict(tag=ix,lo=len(x),hi=len(y),counts=a,sha=sha(out)));print(info[-1],flush=True)
    name=D/('odd39.json'if odd else 'split39.json')
    r=dict(checked=info,low=lo,cpu=cpu()-t,peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    if '--record'in sys.argv:name.write_text(json.dumps(r,indent=1)+'\n')
    assert json.loads(name.read_text())['checked']==info and json.loads(name.read_text())['low']==lo
if __name__=='__main__':run(Path(sys.argv[1]))
