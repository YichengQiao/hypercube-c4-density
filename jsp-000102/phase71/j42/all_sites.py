"""Rebuild every critical placement and bound the two joins ending in D."""
from coordinates import D,read,PERMS,pull,inverse
from match import data
from sites import bound
import collections,json,gzip,argparse,time

def records():
    near,back=data(12)
    a,b=list(near),list(back)
    for i,j,k,f,v in read('match.json.gz')['checked']['survivors']:
        for ix,h in near[a[i]]:
            p,t=PERMS[k//32],k%32
            bholes=inverse(h>>32,p,t)
            low=inverse(h&0xffffffff,p,t)
            B=pull(a[i][5:],p,t,f)
            for H,_,u,w in back[b[j]]:
                row=(bholes,H,*b[j][:10],*B,*b[j][10:])
                yield row,low,(u,w)

def run(record):
    start=time.process_time()
    tasks=sorted(set(records()))
    print(len(tasks))
    tally=collections.Counter()
    rows=[]
    for room,low,joins in tasks:
        links,cap=bound(room,low,joins)
        target=42+21+sum(v[0] for v in links)
        tally[(target,sum(cap))]+=1
        rows.append([list(room),low,list(joins),target,sum(cap)])
    print(tally,round(time.process_time()-start,3))
    p=D/'sites.json.gz'
    if record:p.write_bytes(gzip.compress(json.dumps(rows,separators=(',',':')).encode(),mtime=0))
    assert rows==read('sites.json.gz')
    return rows

if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('--record',action='store_true')
    run(a.parse_args().record)
