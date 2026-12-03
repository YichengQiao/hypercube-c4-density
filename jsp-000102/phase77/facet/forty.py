from twins import *
from cores import script
def quotas():
    return [r for r in json.loads((D/'plan.json').read_text()) if r['q'][:2]==[39,40]]
def split(x,y,wanted):
  a=collections.Counter(tuple(sorted(k.bit_count()for k in g[:5])) for g in x)
  b={tuple(sorted(k.bit_count()for k in g[:6])[:5])for g in y}
  allowed={(p,s)for p in a for s in b if any(tuple(sorted(v+w for v,w in zip(t,p))) in wanted for t in itertools.permutations(s))}
  return ([g[:6]for g in x if tuple(sorted(k.bit_count()for k in g[:5]))in {i for i,j in allowed}],
          [g[:6]for g in y if tuple(sorted(k.bit_count()for k in g[:6])[:5])in {j for i,j in allowed}])
def run(d):
    t=cpu();d.mkdir(exist_ok=True,parents=True)
    allowed=quotas()
    refs={tuple(r['q'])for r in allowed}
    h,l,_=load()
    exe=d/'gen'
    src=script().replace('if(is){cout.write','{cout.write')
    compile(src,exe)
    z=subprocess.run([exe],input=b'18 19 21 22 22\n',capture_output=True,check=True,timeout=25)
    l128=[g[:6] for g in struct.iter_unpack('<7I',z.stdout)]
    assert len(l128)==65529+262
    u132=[g for g in graph(132) if any(x.bit_count()==25 for x in g[:6])]
    assert len(u132)==4 and all(sorted(v.bit_count()for v in r[:6])==[21,21,21,21,23,25] for r in u132)
    l129=[g[:6] for g in struct.iter_unpack('<8I',gzip.decompress((J/'phase74/near129/atlas.gz').read_bytes()))]
    assert all(g[5].bit_count()==26 for g in l129)
    u131=[g for g in graph(131) if any(x.bit_count()==25 for x in g[:6])]
    assert all(max(v.bit_count()for v in g[:6])==25 for g in u131)
    h130=[marked(r,25) for r in h if sorted(v.bit_count()for v in r[:6])[0]==19]
    exe=d/'near'
    compile(code75().split('int main(')[0]+(J/'phase75/near/k45.cpp').read_text(),exe)
    info=[]
    for tag,k,x,y in [(8,6,l128,u132),(9,6,l129,u131),(10,7,h130,l)]:
        x,y=split(x,y,refs)
        out=d/f'{tag}.out'
        with out.open('wb')as f:
           z=subprocess.run([exe,str(k)],stdout=f,stderr=subprocess.PIPE,input=lines([x,y,sorted(refs)]),check=True,timeout=65)
        a=list(map(int,z.stderr.split()))
        if tag==10:assert a[1]==sum(r['high']for r in allowed)
        if tag==9:assert a[1]==sum(r['mid']for r in allowed)
        info.append(dict(tag=tag,lo=len(x),hi=len(y),counts=a,sha=sha(out)));print(info[-1],flush=True)
    name=D/'forty.json'
    r=dict(checked=info,cpu=cpu()-t,peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    if '--record'in sys.argv:name.write_text(json.dumps(r,indent=1)+'\n')
    assert json.loads(name.read_text())['checked']==info
if __name__=='__main__':run(Path(sys.argv[1]))
