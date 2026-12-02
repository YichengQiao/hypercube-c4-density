"""Exact trim-and-glue search for both horizontal splits and the A horizontal counts."""
from replay import *
from collections import Counter
import sys
from cube import optimum,hist
def write_graph(name,G,record):
    assert hist(G)[4]==0
    raw=''.join(f'{x} {y}\n' for x,y in sorted(G)).encode()
    file=HERE/name
    if record:file.write_bytes(raw)
    else:assert file.read_bytes()==raw
    return dict(file=name,sha256=hashlib.sha256(raw).hexdigest(),edges=len(G),
        spectrum=[sum(x^y==1<<i for x,y in G) for i in range(8)],squares=hist(G))

def main(record,budget):
    os.sched_setaffinity(0,{min(os.sched_getaffinity(0))});start=time.monotonic()
    raw=json.loads((HERE/'scan.json').read_bytes())['checked'];mother=make(raw['bits'])
    labels=[(s,i) for s,n in enumerate((46,87)) for i in range(1,n)]
    all_lo=[local_facet(*tag) for tag in labels]
    broad=next(r for r in raw['rows'] if r['all'][0]==raw['min_all'])
    j=labels.index((broad['side'],broad['index']))
    G,n=optimum(mother,transform(all_lo[j],broad['all']));assert n==53 and len(G)==678
    witnesses=[write_graph('603-horizontal.edges',G,record)]
    payload=('\n'.join([str(len(labels))]+[' '.join(map(str,bank(g))) for g in [mother,*all_lo]])+'\n').encode()
    tested=[]
    with tempfile.TemporaryDirectory() as temp:
        exe=Path(temp)/'trim'
        subprocess.run(['g++','-O3','-mpopcnt','-std=c++20',str(HERE/'trim.cpp'),'-o',exe],check=True)
        for target in range(raw['min_A']-5,raw['min_A']+1):
            fields=subprocess.check_output([exe,str(target),str(budget)],input=payload).decode().split()
            status,*rest=fields
            ns=list(map(int,rest))
            tested.append(dict(target=target,status=status,placements=ns[0],eligible=ns[1],marked=ns[2],nodes=ns[3]))
            print(tested[-1],flush=True)
            if status=='CAPPED':break
            if status=='EXCLUDED':assert ns[0]==raw['admissible'];continue
            assert status=='FOUND'
            j,t,h=ns[4:7];axes=ns[7:14];path=ns[14:]
            low=transform(all_lo[j],[0,t,h,*axes])
            chosen=[]
            for p in path:
                d,q=divmod(p,64);x=q|(q.bit_count()%2<<6);chosen.append(tuple(sorted((x,x^(1<<d)))))
            assert set(chosen)<=mother&low and len(chosen)==len(set(chosen))
            for high_drop in (4,3):
                L=set(mother);U=set(low)
                todo=[sum(x^y==1<<k for x,y in L)+sum(x^y==1<<k for x,y in U)-85-3*(k==h) for k in range(7)]
                for m,e in enumerate(chosen):
                    d=(e[0]^e[1]).bit_length()-1;todo[d]-=1
                    (L if m<high_drop else U).remove(e)
                for d,count in enumerate(todo):
                    assert count>=0
                    for _ in range(count):
                        part=L if len(L)>304-high_drop else U
                        e=next(e for e in sorted(part) if e[0]^e[1]==1<<d)
                        part.remove(e)
                assert (len(L),len(U))==(304-high_drop,294+high_drop)
                G,n=optimum(L,U)
                assert n<=target and len(G)==726-n
                meta=write_graph(f'{len(L)}-{len(U)}.edges',G,record)
                assert sorted(meta['spectrum'][:7])==[85]*6+[88]
                witnesses.append(meta)
            tested[-1].update(partner=labels[j],translation=t,heavy=h,axis_map=axes,common_removed=chosen)
            break
    d=dict(tested=tested,witnesses=witnesses,limit=budget)
    u=resource.getrusage(resource.RUSAGE_CHILDREN)
    usage=dict(cpu=round(time.process_time()+u.ru_utime+u.ru_stime,3),wall=round(time.monotonic()-start,3),
               peak_KiB=max(u.ru_maxrss,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss))
    dest=HERE/'trim.json'
    if record:dest.write_text(json.dumps(dict(checked=d,cost=usage),indent=1)+'\n')
    else:assert json.loads(dest.read_bytes())['checked']==json.loads(json.dumps(d))
    print([r['edges'] for r in witnesses],usage)
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--record',action='store_true');ap.add_argument('--nodes',type=int,default=2000000);a=ap.parse_args();main(a.record,a.nodes)
