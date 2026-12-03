from filter import *
import os,fast
def process(t,ids):
    st=cpu(); words=read('flat')['words'];steps=[]
    for tw,cap in [(-2,2000000),(0,2000000),(0,10000000)]:
        os.environ['TWEAK']=str(tw)
        b=''.join('17 '+' '.join(map(str,words[i]))+' 0\n' for i in ids).encode()
        r=run([t/'app',cap,20,1],b).stdout
        ids=[i for i,x in zip(ids,r.splitlines(),strict=True)if x==b'x'or x.split()[-1]!=b'1']
        steps.append([tw,cap,sha(r),ids])
        print(len(ids),cpu()-st,flush=True)
    return dict(checked=steps,cpu=cpu()-st)
def ids(start,limit):return [i for j in range(start,limit,100)for i,*_ in read(f'field-{j}')['tail']]
if __name__=='__main__':
    if not __debug__:raise ValueError('no -O')
    with tempfile.TemporaryDirectory()as td:
        t=Path(td);fast.make(t)
        for a,b in [(0,500),(500,800)]:record(P/f'rich{a}.gz',process(t,ids(a,b)))

