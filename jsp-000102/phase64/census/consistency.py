"""Propagate common physical edge requirements from saturated conditional partitions."""
from conditions import D, charts, forms, rem, ins
from opts302 import boards
import json,gzip,sys,time
from itertools import combinations
from functools import lru_cache
ALL=(1<<40)-1
def scatter(w,mapping):
    value=0
    while w:
        bit=w&-w;value|=1<<mapping[bit.bit_length()-1];w-=bit
    return value
def layout(g):
    rows=charts(g);out=[]
    for tri,(cap,cells) in zip(combinations(range(6),3),rows):
        axes=tri+(6,);a=sum(1<<k for k in tri);row=[]
        for base,(cm,key,j) in zip((v for v in range(64) if not (v&a)),cells,strict=True):
            ed,hm=forms()[j];t=j%16
            vertices=[base+sum((x>>q&1)<<k for q,k in enumerate(axes)) for x in range(16)]
            mapping=[-1]*40
            for s in range(3):
                for b in range(8):
                    u=vertices[ins(b,s)];mapping[ed[8*s+b]]=64*tri[s]+rem(u,tri[s])
            for x in range(16):
                v=(hm[1<<(x%8)].bit_length()-1)|((x^t)&8)
                mapping[24+v]=384+vertices[x]
            assert len(set(mapping))==40 and min(mapping)>=0
            row.append(tuple(mapping))
        out.append(row)
    return out
def readslots():
    slots={};global_covers={}
    for r in gzip.decompress((D/'slot302.txt.gz').read_bytes()).splitlines():
        w,h,*patterns=map(int,r.split());slots[w,h]=patterns
        u=0;a=ALL
        for s in patterns:u|=s;a&=s
        global_covers[w,h]=(a,ALL^u)
    return slots,global_covers
def main():
    st=time.process_time();gs=json.loads((D/'facet302.json').read_bytes())['classes'];ls=[layout(g) for g in gs]
    slots,forces=readslots();keep=set(map(tuple,json.loads(gzip.decompress((D/'optimal302-open.json.gz').read_bytes()))));out=[]
    stats=[0,0,0];num=dropped=0
    @lru_cache(None)
    def fixed(i,l,j,w,h):
        a,b=forces[w,h];mp=ls[i][l][j];return scatter(a,mp),scatter(b,mp)
    for i,h,tight in boards(True):
        if (i,h) not in keep:continue
        cs=[];yes=no=0
        for l,row,goal in tight:
            for j,(w,m,p) in enumerate(row):
                a,b=fixed(i,l,j,w,m);yes|=a;no|=b
                cs.append((ls[i][l][j],slots[w,m]))
        if yes&no:stats[0]+=1;continue
        cs.sort(key=lambda item:len(item[1]))
        ok=True
        for iteration in range(6):
            prev=(yes,no)
            for d,target in enumerate([43,43,43,39,39,39,85]):
                region=(((1<<(128 if d==6 else 64))-1)<<(d*64))
                low=(yes&region).bit_count();high=(region&~no).bit_count()
                if low>target or high<target:ok=False;break
                if low==target:no|=region&~yes
                if high==target:yes|=region&~no
            if not ok:break
            for mp,options in cs:
                lo=sum(((yes>>q)&1)<<k for k,q in enumerate(mp));ban=sum(((no>>q)&1)<<k for k,q in enumerate(mp))
                add=ALL;all_possible=0;any_ok=False
                for z in options:
                    if z&lo!=lo or z&ban:continue
                    any_ok=True;all_possible|=z;add&=z
                    if add==lo and all_possible==(ALL^ban):break
                if not any_ok:ok=False;break
                yes|=scatter(add&~lo,mp);no|=scatter((ALL^all_possible)&~ban,mp)
            if not ok or (yes,no)==prev:break
        if not ok:stats[1]+=1;continue
        stats[2]+=1;out.append([i,h,hex(yes),hex(no)])
    print('resolved/unresolved',stats,flush=True)
    z=json.dumps(out,separators=(',',':')).encode();f=D/'consistent302.json.gz'
    if '--record' in sys.argv:f.write_bytes(gzip.compress(z,mtime=0))
    else:assert gzip.decompress(f.read_bytes())==z
    print('per class',[sum(1 for j,*_ in out if i==j) for i in range(20)],'cpu',round(time.process_time()-st,3),flush=True)
if __name__=='__main__':main()
