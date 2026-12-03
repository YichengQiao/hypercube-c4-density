"""Standalone native verification. The default regenerates every input."""
from speed import *
import argparse, inspect
D=Path(__file__).resolve().parent

def cpu():
    u=resource.getrusage(resource.RUSAGE_CHILDREN)
    return time.process_time()+u.ru_utime+u.ru_stime

def nine(t):
    # Alternative simple derivation using only the copy floor and Q7 cuts.
    assert all(7*s-2*sum(j.bit_count() for j in range(s))>=25 for s in range(5,65))
    broad=[(l,s,[R for R in range([0,7,12,17,20][s],min(12+l,7*s)+1,2)
                 if (l+R)%2==0 and 12<=l+R<=12+6*s])
           for l in range(13) for s in range(5) if l+s>=12]
    broad=[r for r in broad if r[-1]]
    assert len(broad)==9
    empty=((28,11),(28,12),(30,12))
    for d,k in empty:
        assert not sp.check_output([t/'seed',str(k),str(d)])
    simple=[[9,a,46-a,3,l,s,R]for a in (12,14,16,18)
             for l,s,R in broad if (46-a,l) not in empty]
    assert rows()==simple
    return [[p.name,hash(p.read_bytes())]for p in sorted(t.glob('s[0-9]*_*'))]

def summary(data):
    assert rows()==data['geometry']['rows']
    num=sum(n for *_,n in data['geometry']['passes'])
    assert num==1098509
    processed=marked=nodes=retry=0
    for ans in data['checks']:
        assert ans[0]==min(2500,num-processed)
        assert len(ans)==4 if not ans[1] else (
            5<=len(ans)<=6 and ans[-1][-1]==0 and ans[4][0]==20)
        if len(ans)==6:
            assert ans[5][0]==55 and ans[4][-1]>0
            retry+=ans[4][-1]
        processed+=ans[0];marked+=ans[1]
        nodes+=sum(a[2]for a in ans[4:])
    assert processed==num
    print('classes',num,'masks',marked,'field nodes',nodes,'revisited',retry)
    return num,marked,nodes,retry

def verify(t,collect=False,expected=None):
    if collect:
        meta,words=read(t/'small.gz')
    else:
        # The general mid driver has a short machine-specific timeout.
        exec(inspect.getsource(mid.one).replace('timeout=120','timeout=None'),vars(mid))
        prepfiles(t)
        meta,words=expand(t)
    seeds=nine(t)
    if expected:
        assert meta==expected['geometry'] and seeds==expected['seeds']
    checks=[]
    if not collect:
        build_field(t);enhance(t);quick(t);speed(t)
    for j in range(0,len(words),2500):
        part=words[j:j+2500]
        a,live=read(t/f'b{j}.gz')if collect else step(t,part)
        physical=''.join(' '.join(map(str,w))+'\n'for _,w in part).encode()
        assert a[0]==len(part) and hash(physical)==a[2]
        assert not live,(j,live[:120])
        if expected:assert a==expected['checks'][len(checks)],j
        checks.append(a)
    return dict(seeds=seeds,geometry=meta,checks=checks)

if __name__=='__main__':
    if not __debug__:raise SystemExit('Python assertions required.')
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--summary',action='store_true',help='read only the archived counts')
    opts=parser.parse_args()
    st=cpu();wall=time.monotonic()
    frozen=read(D/'checked.json.gz')
    if not opts.summary:
        with TemporaryDirectory() as tmp:
            assert verify(Path(tmp),expected=frozen)==frozen
    summary(frozen)
    print('CPU',round(cpu()-st,3),'elapsed',round(time.monotonic()-wall,3))
