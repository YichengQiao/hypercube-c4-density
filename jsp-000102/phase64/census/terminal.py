"""Construct and independently refute a remaining complete fixed-layer extension formula."""
import argparse,gzip,json,sys,time,subprocess,tempfile,hashlib
from itertools import permutations
from pathlib import Path
from sharpen import D, boards, layout, readslots, square_clauses, available, rem, ins
def stabilizer(g):
    out=set();ss=tuple(tuple(x for x in range(64) if w>>x&1) for w in g[:7])
    for a in permutations(range(3)):
        for b in permutations(range(3,6)):
            p=a+b+(6,)
            image=[sum((x>>k&1)<<j for k,j in enumerate(p)) for x in range(128)]
            for t in range(128):
                if not all(g[6]>>(image[x]^(t&63))&1 for x in ss[6]):continue
                if all(all(g[p[k]]>>rem(image[ins(x,k)]^t,p[k])&1 for x in ss[k]) for k in range(6)):
                    out.add(tuple(image[x]^(t&63) for x in range(64)))
    return sorted(out)
def orbit(h,stab):
    holes=[x for x in range(64) if h>>x&1]
    return {sum(1<<p[x] for x in holes) for p in stab}
def load_cases():
    gs=json.loads((D/'facet302.json').read_bytes())['classes']
    front={(i,h):(int(a,16),int(b,16)) for i,h,a,b in json.loads(gzip.decompress((D/'sharp302-open.json.gz').read_bytes()))}
    cases=[];seen=set()
    for i,words in enumerate(gs):
        if not any(j==i for j,h in front):continue
        stab=stabilizer(words)
        for j,h in sorted(front):
            if j!=i or (i,h) in seen:continue
            s=orbit(h,stab);assert all((i,u) in front for u in s);seen.update((i,u) for u in s)
            cases.append((i,h,len(s)))
    assert seen==set(front);return gs,front,cases

def formula(i,h,g,yn,tight,slots,mp,plain=False):
    from pysat.card import CardEnc,EncType
    yes,no=yn if not plain else (0,0);clauses=[];top=512
    def bits(w):
        while w:
            low=w&-w;yield low.bit_length();w-=low
    for bad in square_clauses(g,h):
        if not bad&no:clauses.append([-v for v in bits(bad&~yes)])
    for k,target in enumerate((43,43,43,39,39,39,85)):
        region=((1<<(128 if k==6 else 64))-1)<<(64*k)
        lits=list(bits(region&~(yes|no)));need=target-(region&yes).bit_count()
        enc=CardEnc.equals(lits,need,top_id=top,encoding=EncType.totalizer)
        top=max(top,enc.nv);clauses+=enc.clauses
    if not plain:
        for l,row,goal in tight:
            for j,(w,m,p) in enumerate(row):
                mapping=mp[l][j];opt=available(slots[w,m],mapping,yes,no)
                if len(opt)>96:continue
                sel=[]
                for optword in opt:
                    top+=1;sel.append(top)
                    for z,v in enumerate(mapping):
                        if not ((yes|no)>>v&1):clauses.append([-top,(v+1)*(1 if optword>>z&1 else -1)])
                clauses.append(sel)
    return top,clauses
def main():
    from pysat.solvers import Glucose4
    p=argparse.ArgumentParser();p.add_argument('--budget',type=int,default=4000);p.add_argument('--start',type=int,default=0);p.add_argument('--count',type=int,default=3);p.add_argument('--plain',action='store_true');p.add_argument('--record',action='store_true');o=p.parse_args()
    gs,front,cases=load_cases();print('cases',len(cases),'labelled boards',sum(n for i,h,n in cases),flush=True)
    tight={(i,h):ts for i,h,ts in boards(True) if (i,h) in front};slots,_=readslots();layouts=[layout(g) for g in gs]
    start=time.process_time();reports=[];out=D/'terminal';out.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory() as tmp:
        wd=Path(tmp);drat=wd/'drat'
        subprocess.run(['gcc','-O2',D.parents[2]/'proof/q6_recheck/drat-trim.c','-o',drat],check=True,capture_output=True)
        for idx,(i,h,n) in enumerate(cases):
            if not o.start<=idx<o.start+o.count:continue
            top,cs=formula(i,h,gs[i],front[i,h],tight[i,h],slots,layouts[i],o.plain)
            buf=(f'p cnf {top} {len(cs)}\n'+''.join(' '.join(map(str,r))+' 0\n' for r in cs)).encode();sha=hashlib.sha256(buf).hexdigest()
            key=f'{idx:03}'+('-plain' if o.plain else '')
            proof=out/(key+'.drat.gz')
            if not o.record and proof.is_file():ans=False;raw=gzip.decompress(proof.read_bytes());conf=None
            else:
                with Glucose4(bootstrap_with=cs,with_proof=True) as s:
                    s.conf_budget(o.budget);ans=s.solve_limited();conf=s.accum_stats()['conflicts']
                    if ans:
                        yes,no=front[i,h] if not o.plain else (0,0);free=((1<<512)-1)&~(yes|no)
                        pos=yes|sum(1<<(v-1) for v in s.get_model() if 1<=v<=512 and free>>(v-1)&1)
                        edges=[]
                        for k in range(8):
                            for x in range(256):
                                if x>>k&1:continue
                                if k==7:b=pos>>(384+x)&1
                                elif x<128:b=gs[i][k]>>rem(x,k)&1
                                elif k==6:b=1-(h>>(x%64)&1)
                                else:b=pos>>(64*k+rem(x%128,k))&1
                                if b:edges.append([x,x^(1<<k)])
                        assert len(edges)==683
                        (out/'witness683.json').write_text(json.dumps({'edges':edges}));raise RuntimeError('PHYSICAL 683: independent check required')
                    if ans is False:raw=('\n'.join(s.get_proof())+'\n').encode()
            if ans is False:
                (wd/'f').write_bytes(buf);(wd/'proof').write_bytes(raw)
                chk=subprocess.run([drat,'f','proof','-C','-l','trim'],cwd=wd,stdout=subprocess.PIPE);assert b's VERIFIED' in chk.stdout
                if o.record:proof.write_bytes(gzip.compress((wd/'trim').read_bytes(),mtime=0))
            reports.append([idx,i,hex(h),n,top,len(cs),sha,'UNSAT' if ans is False else 'UNKNOWN',conf])
            print(idx,reports[-1][-2:],round(time.process_time()-start,2),flush=True)
    if o.record:(out/f'run-{o.start}-{o.count}-{o.budget}{"-plain" if o.plain else ""}.json').write_text(json.dumps(reports,indent=1)+'\n')
if __name__=='__main__':main()
