"""The nine minimum-37 quotas on the 104+105 cut."""
from pathlib import Path
import gzip,struct,itertools,collections,json,time,resource,sys,tempfile,subprocess,hashlib
D=Path(__file__).resolve().parent;R=D.parents[1]/'phase73'
def cpu():
    t=resource.getrusage(resource.RUSAGE_CHILDREN)
    return time.process_time()+t.ru_utime+t.ru_stime
def load():
    wanted=[tuple(r[1:])for r in json.loads((R/'near246/screen.json').read_text())['checked']['remaining']if r[0]==37]
    assert len(wanted)==9
    hi=[];lo=[]
    for n in range(18,22):
       raw=gzip.decompress((R/f'atlas/u{n}.gz').read_bytes())
       for row in struct.iter_unpack('<8I',raw):
          q=[x.bit_count()for x in row[:6]]
          n=max(q)
          if n in (25,26):
             assert q.count(n)==1 and sorted(q)[-2]<25
             (lo if n==26 else hi).append(row[:7])
    assert len(hi)==40756 and len(lo)==421
    return hi,lo,wanted
def input_text(arr):
    s=[]
    for a in arr:s+=[str(len(a))]+[' '.join(map(str,r))for r in a]
    return ('\n'.join(s)+'\n').encode()
def key(q):return '-'.join(map(str,q))
def analyse(hi,lo,wanted):
    bank=collections.Counter()
    for row in lo:
        q=sorted(v.bit_count()for v in row[:6])[:-1]
        for p in set(itertools.permutations(q)):bank[p]+=row[-1]//6//len(set(itertools.permutations(q)))
    assert sum(bank.values())==3079680
    high=collections.Counter(tuple(sorted(v.bit_count()for v in row[:6])[:-1])for row in hi)
    summary=collections.Counter()
    for t,c in high.items():
        for p,v in bank.items():
            q=tuple(sorted(a+b for a,b in zip(t,p)))
            if q in wanted:summary[key(q)]+=v*c
    return {key(p):v for p,v in high.items()},summary
def main():
    t=cpu();a,b,v=load()
    high,pre=analyse(a,b,v)
    payload=input_text((a,b,v))
    if '--out'in sys.argv:
        f=Path(sys.argv[sys.argv.index('--out')+1]);f.write_bytes(payload)
    data=dict(input=hashlib.sha256(payload).hexdigest(),high=high,placements=pre)
    assert sum(pre.values())==80077168128
    f=D/'counts.json'
    if '--record'in sys.argv:f.write_text(json.dumps(dict(checked=data,cpu_s=round(cpu()-t,3)),indent=2)+'\n')
    assert data==json.loads(f.read_text())['checked']
    print(data,cpu()-t)
if __name__=='__main__':main()
