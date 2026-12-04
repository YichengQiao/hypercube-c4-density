"""Nonnegative matching-price increments from the low prism's required link."""
from active import *
def input(k,begin,end):
    d=json.load(gzip.open(HERE/f'active{k}.gz'))['checked']
    book,rows=d['book'],d['groups'];F=physical(k)
    cards=json.loads((ROOT/'phase63/nextfaces/high-five.json').read_text())
    cards=[[w>>(i*16)&65535 for i in range(5)]for n,w,_ in cards if n==55]
    entries=[[len(book)],*book,[len(cards)],*cards]
    order=sorted(range(len(rows)),key=lambda r:rows[r]['cost'])[begin:end]
    for t in order:
        row=rows[t];p=row['p'];_,j,b,*_=row['members'][0];pairs=row['pairs']
        entries.append([t,len(pairs),row['q'][p],row['lim'],row['low'],
             *chamber(F[j],p,b,0),*chamber(F[j],p,b,1),link(F[j],p,b)])
        assert all(11<=book[i][4]<=14 for a,b,*_ in pairs for i in [a,b])
        entries.extend(pairs)
    return order,rows,'\n'.join(' '.join(map(str,r))for r in entries).encode()
def source():
    pre=prep.focus.source().decode().split('int main(int ac,char**av)')[0]
    code=(ROOT/'phase87/q3/fast.inc').read_text()
    vec=code[:code.index('  for(auto N:small)')].replace('for(int i=0;i<4;i++){','{')
    block=code[code.index('         U bits=0;'):code.index('             if(gap==0)')]
    main=(HERE/'bound.inc').read_text().replace('// VECTORS',vec).replace('// PACKED',block)
    return ('#include <immintrin.h>\n'+pre+main).encode()
def run(k,d,begin,end):
    t=local.cpu();s=source();prep.old.compile(d,s)
    order,rows,inp=input(k,begin,end)
    def limit():resource.setrlimit(resource.RLIMIT_CPU,(230,230))
    res=sp.run([d/'scan'],input=inp,capture_output=True,preexec_fn=limit)
    data=[list(map(int,r.split()))for r in res.stdout.splitlines()]
    if res.returncode==-9:
       end=begin+len(data)
       order,rows,inp=input(k,begin,end)
    else:assert not res.returncode,res.stderr
    assert [r[0]for r in data]==order
    check=dict(src=hash(s),inp=hash(inp),rows=data)
    f=HERE/f'bound{k}-{begin}-{end}.gz';elapsed=local.cpu()-t
    print(len(data),sum(x<=rows[i]['lim']for i,x,*_ in data),elapsed)
    if '--record'in sys.argv:f.write_bytes(gzip.compress(json.dumps(dict(checked=check,cpu=elapsed)).encode(),mtime=0))
    else:assert json.load(gzip.open(f))['checked']==check
if __name__=='__main__':
    with tempfile.TemporaryDirectory()as d:run(int(sys.argv[1]),Path(d),int(sys.argv[2]),int(sys.argv[3]))
